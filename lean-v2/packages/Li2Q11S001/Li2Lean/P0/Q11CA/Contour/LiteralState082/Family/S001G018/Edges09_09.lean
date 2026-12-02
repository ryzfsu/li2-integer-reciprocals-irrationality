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
def q11EdgeS001G018082F00U : Rat := ((14535525855896697566421 : Rat) / 5010079633781296645000)
def q11EdgeS001G018082F00LogArgument : Rat := ((211545804945003911027682617155535343706749241 : Rat) / 25100897936830131506501887017488256025000000)
def q11EdgeS001G018082F00AtanArgument : Rat := ((14535525855896697566421 : Rat) / 514094385850000000000)
theorem q11EdgeS001G018082F00U_exact : q11EdgeS001G018082X + frequencyEdge 0 = q11EdgeS001G018082F00U := by
  have hBridge1 : q11EdgeS001G018082X = N3.frac (12030486039006049243921) (5010079633781296645000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030486039006049243921 : Int) * 2 + (1 : Int) * 5010079633781296645000) * (5010079633781296645000 : Int) = (14535525855896697566421 : Int) * 5010079633781296645000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G018082X + frequencyEdge 0) = N3.frac (14535525855896697566421) (5010079633781296645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G018082F00U = N3.frac (14535525855896697566421) (5010079633781296645000) := rfl
  have hInt9 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14535525855896697566421 : Int) * 5010079633781296645000 = (14535525855896697566421 : Int) * 5010079633781296645000 := rfl
  have hBridge12 : (q11EdgeS001G018082X + frequencyEdge 0) = q11EdgeS001G018082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G018082F00LogArgument_exact : q11EdgeS001G018082F00U ^ 2 + q11EdgeS001G018082Y ^ 2 = q11EdgeS001G018082F00LogArgument := by
  have hBridge1 : q11EdgeS001G018082F00U = N3.frac (14535525855896697566421) (5010079633781296645000) := rfl
  have hInt2 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14535525855896697566421 : Int) * (14535525855896697566421 : Int) * (25100897936830131506501887017488256025000000 : Int) = (211281511907441422347460117155535343706749241 : Int) * 5010079633781296645000 * 5010079633781296645000 := rfl
  have hBridge6 : (q11EdgeS001G018082F00U * q11EdgeS001G018082F00U) = N3.frac (211281511907441422347460117155535343706749241) (25100897936830131506501887017488256025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F00U ^ 2) = (q11EdgeS001G018082F00U * q11EdgeS001G018082F00U) := pow_two q11EdgeS001G018082F00U
  have hBridge8 : (q11EdgeS001G018082F00U ^ 2) = N3.frac (211281511907441422347460117155535343706749241) (25100897936830131506501887017488256025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((211281511907441422347460117155535343706749241 : Int) * 1004035917473205260260075480699530241 + (10571721502499547208900000000000000 : Int) * 25100897936830131506501887017488256025000000) * (25100897936830131506501887017488256025000000 : Int) = (211545804945003911027682617155535343706749241 : Int) * 25100897936830131506501887017488256025000000 * 1004035917473205260260075480699530241 := rfl
  have hBridge21 : ((q11EdgeS001G018082F00U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = N3.frac (211545804945003911027682617155535343706749241) (25100897936830131506501887017488256025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G018082F00LogArgument = N3.frac (211545804945003911027682617155535343706749241) (25100897936830131506501887017488256025000000) := rfl
  have hInt23 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211545804945003911027682617155535343706749241 : Int) * 25100897936830131506501887017488256025000000 = (211545804945003911027682617155535343706749241 : Int) * 25100897936830131506501887017488256025000000 := rfl
  have hBridge26 : ((q11EdgeS001G018082F00U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = q11EdgeS001G018082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G018082F00AtanArgument_exact : q11EdgeS001G018082F00U / q11EdgeS001G018082Y = q11EdgeS001G018082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G018082F00U = N3.frac (14535525855896697566421) (5010079633781296645000) := rfl
  have hBridge2 : q11EdgeS001G018082Y = N3.frac (102818877170000000) (1002015926756259329) := rfl
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102818877170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14535525855896697566421 : Int) * 1002015926756259329 * (514094385850000000000 : Int) = (14535525855896697566421 : Int) * 5010079633781296645000 * (102818877170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G018082F00U / q11EdgeS001G018082Y) = N3.frac (14535525855896697566421) (514094385850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G018082F00AtanArgument = N3.frac (14535525855896697566421) (514094385850000000000) := rfl
  have hInt10 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14535525855896697566421 : Int) * 514094385850000000000 = (14535525855896697566421 : Int) * 514094385850000000000 := rfl
  have hBridge13 : (q11EdgeS001G018082F00U / q11EdgeS001G018082Y) = q11EdgeS001G018082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G018082F00LogK : Int := 3
def q11EdgeS001G018082F00LogDown : Rat := ((579155258035 : Rat) / 549755813888)
def q11EdgeS001G018082F00LogUp : Rat := ((1158310516071 : Rat) / 1099511627776)
def q11EdgeS001G018082F00LogY : Rat := ((29399444147 : Rat) / 1128911071923)
theorem q11EdgeS001G018082F00LogK_exact : logRed q11EdgeS001G018082F00LogArgument = q11EdgeS001G018082F00LogK := by
  have hBridge1 : q11EdgeS001G018082F00LogArgument = N3.frac (211545804945003911027682617155535343706749241) (25100897936830131506501887017488256025000000) := rfl
  have hInt2 : (25100897936830131506501887017488256025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2271955727616574008020005734982192843164361 : Int) * 211545804945003911027682617155535343706749241 + (-19147629873943691641259218661540885466683007 : Int) * 25100897936830131506501887017488256025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G018082F00LogArgument.num = (211545804945003911027682617155535343706749241 : Int) ∧ q11EdgeS001G018082F00LogArgument.den = (25100897936830131506501887017488256025000000 : Nat) := N3.canonical hInt2 (2271955727616574008020005734982192843164361) (-19147629873943691641259218661540885466683007) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211545804945003911027682617155535343706749241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211545804945003911027682617155535343706749241 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211545804945003911027682617155535343706749241 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25100897936830131506501887017488256025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25100897936830131506501887017488256025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25100897936830131506501887017488256025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (200807183494641052052015096139906048200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211545804945003911027682617155535343706749241 : Int) * 1 * (200807183494641052052015096139906048200000000 : Int) = (211545804945003911027682617155535343706749241 : Int) * 25100897936830131506501887017488256025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G018082F00LogArgument / pow2z (3 : Int)) = N3.frac (211545804945003911027682617155535343706749241) (200807183494641052052015096139906048200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (200807183494641052052015096139906048200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200807183494641052052015096139906048199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211545804945003911027682617155535343706749241 : Int) * 3 ≤ (4 : Int) * 200807183494641052052015096139906048200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168591319143552475125012533093018161679752277 rfl
  have hBridge42 : (q11EdgeS001G018082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (200807183494641052052015096139906048200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200807183494641052052015096139906048199999999 rfl
  have hInt45 : (2 : Int) * 200807183494641052052015096139906048200000000 ≤ (211545804945003911027682617155535343706749241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233023047845729628979017659186793934720247723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G018082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G018082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G018082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211545804945003911027682617155535343706749241 : Int) - (Nat.log2 25100897936830131506501887017488256025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G018082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G018082F00LogDown_exact : rdn (q11EdgeS001G018082F00LogArgument / pow2z q11EdgeS001G018082F00LogK) = q11EdgeS001G018082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G018082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G018082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F00LogArgument = N3.frac (211545804945003911027682617155535343706749241) (25100897936830131506501887017488256025000000) := rfl
  have hInt10 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200807183494641052052015096139906048200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211545804945003911027682617155535343706749241 : Int) * 1 * (200807183494641052052015096139906048200000000 : Int) = (211545804945003911027682617155535343706749241 : Int) * 25100897936830131506501887017488256025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F00LogArgument / pow2z q11EdgeS001G018082F00LogK) = N3.frac (211545804945003911027682617155535343706749241) (200807183494641052052015096139906048200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200807183494641052052015096139906048200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1158310516070 : Int) * 200807183494641052052015096139906048200000000 ≤ (211545804945003911027682617155535343706749241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24577290956252892537249115851200995362518016 rfl
  have hInt18 : (211545804945003911027682617155535343706749241 : Int) * 1099511627776 < ((1158310516070 : Int)+1) * 200807183494641052052015096139906048200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176229892538388159514765980288705052837481983 rfl
  have hBridge19 : (rdn (q11EdgeS001G018082F00LogArgument / pow2z q11EdgeS001G018082F00LogK)) = N3.frac (1158310516070) 1099511627776 := root129_rdn_cert (1158310516070 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082F00LogDown = N3.frac (579155258035) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1158310516070 : Int) * 549755813888 = (579155258035 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G018082F00LogArgument / pow2z q11EdgeS001G018082F00LogK)) = q11EdgeS001G018082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082F00LogUp_exact : rup (q11EdgeS001G018082F00LogArgument / pow2z q11EdgeS001G018082F00LogK) = q11EdgeS001G018082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G018082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G018082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F00LogArgument = N3.frac (211545804945003911027682617155535343706749241) (25100897936830131506501887017488256025000000) := rfl
  have hInt10 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200807183494641052052015096139906048200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211545804945003911027682617155535343706749241 : Int) * 1 * (200807183494641052052015096139906048200000000 : Int) = (211545804945003911027682617155535343706749241 : Int) * 25100897936830131506501887017488256025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F00LogArgument / pow2z q11EdgeS001G018082F00LogK) = N3.frac (211545804945003911027682617155535343706749241) (200807183494641052052015096139906048200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200807183494641052052015096139906048200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1158310516071 : Int)-1) * 200807183494641052052015096139906048200000000 < (211545804945003911027682617155535343706749241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24577290956252892537249115851200995362518015 rfl
  have hInt18 : (211545804945003911027682617155535343706749241 : Int) * 1099511627776 ≤ (1158310516071 : Int) * 200807183494641052052015096139906048200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176229892538388159514765980288705052837481984 rfl
  have hBridge19 : (rup (q11EdgeS001G018082F00LogArgument / pow2z q11EdgeS001G018082F00LogK)) = N3.frac (1158310516071) 1099511627776 := root129_rup_cert (1158310516071 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082F00LogUp = N3.frac (1158310516071) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1158310516071 : Int) * 1099511627776 = (1158310516071 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G018082F00LogArgument / pow2z q11EdgeS001G018082F00LogK)) = q11EdgeS001G018082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082F00LogY_exact : logCoordinate q11EdgeS001G018082F00LogDown = q11EdgeS001G018082F00LogY := by
  have hBridge1 : q11EdgeS001G018082F00LogDown = N3.frac (579155258035) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((579155258035 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (29399444147 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G018082F00LogDown - (1 : Rat)) = N3.frac (29399444147) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((579155258035 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1128911071923 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G018082F00LogDown + (1 : Rat)) = N3.frac (1128911071923) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29399444147 : Int) * 549755813888 * (1128911071923 : Int) = (29399444147 : Int) * 549755813888 * (1128911071923 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G018082F00LogDown - (1 : Rat)) / (q11EdgeS001G018082F00LogDown + (1 : Rat))) = N3.frac (29399444147) (1128911071923) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G018082F00LogDown = ((q11EdgeS001G018082F00LogDown - (1 : Rat)) / (q11EdgeS001G018082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G018082F00LogDown = N3.frac (29399444147) (1128911071923) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G018082F00LogY = N3.frac (29399444147) (1128911071923) := rfl
  have hInt23 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29399444147 : Int) * 1128911071923 = (29399444147 : Int) * 1128911071923 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G018082F00LogDown = q11EdgeS001G018082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G018082F00LogH0 : Rat := ((1294661587255401122940555850341274268743453476874166441358640993618861743377425941186838755521967961855583614514101304499308 : Rat) / 1294368853808704609022644654253938849818772507332826003291625453621761349337641581726774862778404007304528197451578200849865)
def q11EdgeS001G018082F00LogH1 : Rat := ((338683553355196866132239060506473243996936937722905766251719287094792351626652562894868303053666027 : Rat) / 1015637175732857086530880707207319770918131605427431725593389948902615789658457973827858952564577185)
def q11EdgeS001G018082F00LogH2 : Rat := ((159462865902112672152484776889615018529141277130274156431241232062390327648 : Rat) / 796928070151990148538866338495548756816999882438723394353795858350854094265)
def q11EdgeS001G018082F00LogH3 : Rat := ((17875605750496912507782383030785958467220575309351 : Rat) / 125063234030973303999224173790213870026071658976157)
def q11EdgeS001G018082F00LogH4 : Rat := ((1558513470806564313457300 : Rat) / 14018842291413705668097219)
def q11EdgeS001G018082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082F00LogP1 : Rat := ((864327316152572557609 : Rat) / 1274440208310336878917929)
def q11EdgeS001G018082F00LogP2 : Rat := ((747061709447509114450163080223351623796881 : Rat) / 1624197844558094857132781477794985325013917649041)
def q11EdgeS001G018082F00LogP3 : Rat := ((645705842327118511480404374817742270437422088110209321687017529 : Rat) / 2069943039355818567633419061027399368355843850490190634685184047664556089)
def q11EdgeS001G018082F00LogP4 : Rat := ((558101197722634528868695259596691490138418790807040774379564438559663459010745328161 : Rat) / 2638018638267161263716573265473557846540601572538783702839973893253547505606384347604828448219681)
def q11EdgeS001G018082F00LogP5 : Rat := ((482382110369140941927192446408203179242861404427158982766625844581158889924505518732505497606871782527049 : Rat) / 3361997022879752231227648452607633376152655863202145463095131048368211296980887225264350292930919499492281032341761560649)
def q11EdgeS001G018082F00LogP6 : Rat := ((416936034815373631885488867237503187310894534543725265708933332165429067372894442842243306619445534642273616244368703153265841 : Rat) / 4284664186177603855566099831359861036214080995429248979366195286841730635257179923837404637092732000970445360433632416364925522480659161426975921)
theorem q11EdgeS001G018082F00LogH6_exact : hsum (q11EdgeS001G018082F00LogY ^ 2) 6 0 = q11EdgeS001G018082F00LogH6 := by
  have hBridge1 : q11EdgeS001G018082F00LogY = N3.frac (29399444147) (1128911071923) := rfl
  have hInt2 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29399444147 : Int) * (29399444147 : Int) * (1274440208310336878917929 : Int) = (864327316152572557609 : Int) * 1128911071923 * 1128911071923 := rfl
  have hBridge6 : (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogY) = N3.frac (864327316152572557609) (1274440208310336878917929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F00LogY ^ 2) = (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogY) := pow_two q11EdgeS001G018082F00LogY
  have hBridge8 : (q11EdgeS001G018082F00LogY ^ 2) = N3.frac (864327316152572557609) (1274440208310336878917929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G018082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G018082F00LogH5_exact : hsum (q11EdgeS001G018082F00LogY ^ 2) 5 1 = q11EdgeS001G018082F00LogH5 := by
  have hBridge1 : q11EdgeS001G018082F00LogY = N3.frac (29399444147) (1128911071923) := rfl
  have hInt2 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29399444147 : Int) * (29399444147 : Int) * (1274440208310336878917929 : Int) = (864327316152572557609 : Int) * 1128911071923 * 1128911071923 := rfl
  have hBridge6 : (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogY) = N3.frac (864327316152572557609) (1274440208310336878917929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F00LogY ^ 2) = (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogY) := pow_two q11EdgeS001G018082F00LogY
  have hBridge8 : (q11EdgeS001G018082F00LogY ^ 2) = N3.frac (864327316152572557609) (1274440208310336878917929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (864327316152572557609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1274440208310336878917929 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G018082F00LogY ^ 2) * q11EdgeS001G018082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082F00LogY ^ 2) * q11EdgeS001G018082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082F00LogY ^ 2) * q11EdgeS001G018082F00LogH6)) = q11EdgeS001G018082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F00LogY ^ 2) 5 0 q11EdgeS001G018082F00LogH6 q11EdgeS001G018082F00LogH5 q11EdgeS001G018082F00LogH6_exact hBridge32
theorem q11EdgeS001G018082F00LogH4_exact : hsum (q11EdgeS001G018082F00LogY ^ 2) 4 2 = q11EdgeS001G018082F00LogH4 := by
  have hBridge1 : q11EdgeS001G018082F00LogY = N3.frac (29399444147) (1128911071923) := rfl
  have hInt2 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29399444147 : Int) * (29399444147 : Int) * (1274440208310336878917929 : Int) = (864327316152572557609 : Int) * 1128911071923 * 1128911071923 := rfl
  have hBridge6 : (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogY) = N3.frac (864327316152572557609) (1274440208310336878917929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F00LogY ^ 2) = (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogY) := pow_two q11EdgeS001G018082F00LogY
  have hBridge8 : (q11EdgeS001G018082F00LogY ^ 2) = N3.frac (864327316152572557609) (1274440208310336878917929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F00LogH4 = N3.frac (1558513470806564313457300) (14018842291413705668097219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14018842291413705668097219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (864327316152572557609 : Int) * (1 : Int) * (14018842291413705668097219 : Int) = (864327316152572557609 : Int) * 1274440208310336878917929 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G018082F00LogY ^ 2) * q11EdgeS001G018082F00LogH5) = N3.frac (864327316152572557609) (14018842291413705668097219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14018842291413705668097219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14018842291413705668097219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14018842291413705668097219 + (864327316152572557609 : Int) * 9) * (14018842291413705668097219 : Int) = (1558513470806564313457300 : Int) * 9 * 14018842291413705668097219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082F00LogY ^ 2) * q11EdgeS001G018082F00LogH5)) = N3.frac (1558513470806564313457300) (14018842291413705668097219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14018842291413705668097219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14018842291413705668097219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1558513470806564313457300 : Int) * 14018842291413705668097219 = (1558513470806564313457300 : Int) * 14018842291413705668097219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082F00LogY ^ 2) * q11EdgeS001G018082F00LogH5)) = q11EdgeS001G018082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F00LogY ^ 2) 4 1 q11EdgeS001G018082F00LogH5 q11EdgeS001G018082F00LogH4 q11EdgeS001G018082F00LogH5_exact hBridge32
theorem q11EdgeS001G018082F00LogH3_exact : hsum (q11EdgeS001G018082F00LogY ^ 2) 3 3 = q11EdgeS001G018082F00LogH3 := by
  have hBridge1 : q11EdgeS001G018082F00LogY = N3.frac (29399444147) (1128911071923) := rfl
  have hInt2 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29399444147 : Int) * (29399444147 : Int) * (1274440208310336878917929 : Int) = (864327316152572557609 : Int) * 1128911071923 * 1128911071923 := rfl
  have hBridge6 : (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogY) = N3.frac (864327316152572557609) (1274440208310336878917929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F00LogY ^ 2) = (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogY) := pow_two q11EdgeS001G018082F00LogY
  have hBridge8 : (q11EdgeS001G018082F00LogY ^ 2) = N3.frac (864327316152572557609) (1274440208310336878917929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F00LogH3 = N3.frac (17875605750496912507782383030785958467220575309351) (125063234030973303999224173790213870026071658976157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F00LogH4 = N3.frac (1558513470806564313457300) (14018842291413705668097219) := rfl
  have hInt19 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14018842291413705668097219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17866176290139043428460596255744838575153094139451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (864327316152572557609 : Int) * (1558513470806564313457300 : Int) * (17866176290139043428460596255744838575153094139451 : Int) = (1347065765409868474540967863017127438211595700 : Int) * 1274440208310336878917929 * 14018842291413705668097219 := rfl
  have hBridge23 : ((q11EdgeS001G018082F00LogY ^ 2) * q11EdgeS001G018082F00LogH4) = N3.frac (1347065765409868474540967863017127438211595700) (17866176290139043428460596255744838575153094139451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17866176290139043428460596255744838575153094139451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125063234030973303999224173790213870026071658976157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17866176290139043428460596255744838575153094139451 + (1347065765409868474540967863017127438211595700 : Int) * 7) * (125063234030973303999224173790213870026071658976157 : Int) = (17875605750496912507782383030785958467220575309351 : Int) * 7 * 17866176290139043428460596255744838575153094139451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082F00LogY ^ 2) * q11EdgeS001G018082F00LogH4)) = N3.frac (17875605750496912507782383030785958467220575309351) (125063234030973303999224173790213870026071658976157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125063234030973303999224173790213870026071658976157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125063234030973303999224173790213870026071658976157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17875605750496912507782383030785958467220575309351 : Int) * 125063234030973303999224173790213870026071658976157 = (17875605750496912507782383030785958467220575309351 : Int) * 125063234030973303999224173790213870026071658976157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082F00LogY ^ 2) * q11EdgeS001G018082F00LogH4)) = q11EdgeS001G018082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F00LogY ^ 2) 3 2 q11EdgeS001G018082F00LogH4 q11EdgeS001G018082F00LogH3 q11EdgeS001G018082F00LogH4_exact hBridge32
theorem q11EdgeS001G018082F00LogH2_exact : hsum (q11EdgeS001G018082F00LogY ^ 2) 2 4 = q11EdgeS001G018082F00LogH2 := by
  have hBridge1 : q11EdgeS001G018082F00LogY = N3.frac (29399444147) (1128911071923) := rfl
  have hInt2 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29399444147 : Int) * (29399444147 : Int) * (1274440208310336878917929 : Int) = (864327316152572557609 : Int) * 1128911071923 * 1128911071923 := rfl
  have hBridge6 : (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogY) = N3.frac (864327316152572557609) (1274440208310336878917929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F00LogY ^ 2) = (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogY) := pow_two q11EdgeS001G018082F00LogY
  have hBridge8 : (q11EdgeS001G018082F00LogY ^ 2) = N3.frac (864327316152572557609) (1274440208310336878917929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F00LogH2 = N3.frac (159462865902112672152484776889615018529141277130274156431241232062390327648) (796928070151990148538866338495548756816999882438723394353795858350854094265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F00LogH3 = N3.frac (17875605750496912507782383030785958467220575309351) (125063234030973303999224173790213870026071658976157) := rfl
  have hInt19 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125063234030973303999224173790213870026071658976157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (159385614030398029707773267699109751363399976487744678870759171670170818853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (864327316152572557609 : Int) * (17875605750496912507782383030785958467220575309351 : Int) * (159385614030398029707773267699109751363399976487744678870759171670170818853 : Int) = (15450374342928488942301838101053433148260128505895512096412078443901759 : Int) * 1274440208310336878917929 * 125063234030973303999224173790213870026071658976157 := rfl
  have hBridge23 : ((q11EdgeS001G018082F00LogY ^ 2) * q11EdgeS001G018082F00LogH3) = N3.frac (15450374342928488942301838101053433148260128505895512096412078443901759) (159385614030398029707773267699109751363399976487744678870759171670170818853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (159385614030398029707773267699109751363399976487744678870759171670170818853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (796928070151990148538866338495548756816999882438723394353795858350854094265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 159385614030398029707773267699109751363399976487744678870759171670170818853 + (15450374342928488942301838101053433148260128505895512096412078443901759 : Int) * 5) * (796928070151990148538866338495548756816999882438723394353795858350854094265 : Int) = (159462865902112672152484776889615018529141277130274156431241232062390327648 : Int) * 5 * 159385614030398029707773267699109751363399976487744678870759171670170818853 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082F00LogY ^ 2) * q11EdgeS001G018082F00LogH3)) = N3.frac (159462865902112672152484776889615018529141277130274156431241232062390327648) (796928070151990148538866338495548756816999882438723394353795858350854094265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (796928070151990148538866338495548756816999882438723394353795858350854094265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (796928070151990148538866338495548756816999882438723394353795858350854094265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (159462865902112672152484776889615018529141277130274156431241232062390327648 : Int) * 796928070151990148538866338495548756816999882438723394353795858350854094265 = (159462865902112672152484776889615018529141277130274156431241232062390327648 : Int) * 796928070151990148538866338495548756816999882438723394353795858350854094265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082F00LogY ^ 2) * q11EdgeS001G018082F00LogH3)) = q11EdgeS001G018082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F00LogY ^ 2) 2 3 q11EdgeS001G018082F00LogH3 q11EdgeS001G018082F00LogH2 q11EdgeS001G018082F00LogH3_exact hBridge32
theorem q11EdgeS001G018082F00LogH1_exact : hsum (q11EdgeS001G018082F00LogY ^ 2) 1 5 = q11EdgeS001G018082F00LogH1 := by
  have hBridge1 : q11EdgeS001G018082F00LogY = N3.frac (29399444147) (1128911071923) := rfl
  have hInt2 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29399444147 : Int) * (29399444147 : Int) * (1274440208310336878917929 : Int) = (864327316152572557609 : Int) * 1128911071923 * 1128911071923 := rfl
  have hBridge6 : (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogY) = N3.frac (864327316152572557609) (1274440208310336878917929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F00LogY ^ 2) = (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogY) := pow_two q11EdgeS001G018082F00LogY
  have hBridge8 : (q11EdgeS001G018082F00LogY ^ 2) = N3.frac (864327316152572557609) (1274440208310336878917929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F00LogH1 = N3.frac (338683553355196866132239060506473243996936937722905766251719287094792351626652562894868303053666027) (1015637175732857086530880707207319770918131605427431725593389948902615789658457973827858952564577185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F00LogH2 = N3.frac (159462865902112672152484776889615018529141277130274156431241232062390327648) (796928070151990148538866338495548756816999882438723394353795858350854094265) := rfl
  have hInt19 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (796928070151990148538866338495548756816999882438723394353795858350854094265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1015637175732857086530880707207319770918131605427431725593389948902615789658457973827858952564577185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (864327316152572557609 : Int) * (159462865902112672152484776889615018529141277130274156431241232062390327648 : Int) * (1015637175732857086530880707207319770918131605427431725593389948902615789658457973827858952564577185 : Int) = (137828110911170621945491437366653690893069247095191053922637460587088407166571618915318865473632 : Int) * 1274440208310336878917929 * 796928070151990148538866338495548756816999882438723394353795858350854094265 := rfl
  have hBridge23 : ((q11EdgeS001G018082F00LogY ^ 2) * q11EdgeS001G018082F00LogH2) = N3.frac (137828110911170621945491437366653690893069247095191053922637460587088407166571618915318865473632) (1015637175732857086530880707207319770918131605427431725593389948902615789658457973827858952564577185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1015637175732857086530880707207319770918131605427431725593389948902615789658457973827858952564577185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1015637175732857086530880707207319770918131605427431725593389948902615789658457973827858952564577185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1015637175732857086530880707207319770918131605427431725593389948902615789658457973827858952564577185 + (137828110911170621945491437366653690893069247095191053922637460587088407166571618915318865473632 : Int) * 3) * (1015637175732857086530880707207319770918131605427431725593389948902615789658457973827858952564577185 : Int) = (338683553355196866132239060506473243996936937722905766251719287094792351626652562894868303053666027 : Int) * 3 * 1015637175732857086530880707207319770918131605427431725593389948902615789658457973827858952564577185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082F00LogY ^ 2) * q11EdgeS001G018082F00LogH2)) = N3.frac (338683553355196866132239060506473243996936937722905766251719287094792351626652562894868303053666027) (1015637175732857086530880707207319770918131605427431725593389948902615789658457973827858952564577185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1015637175732857086530880707207319770918131605427431725593389948902615789658457973827858952564577185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1015637175732857086530880707207319770918131605427431725593389948902615789658457973827858952564577185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (338683553355196866132239060506473243996936937722905766251719287094792351626652562894868303053666027 : Int) * 1015637175732857086530880707207319770918131605427431725593389948902615789658457973827858952564577185 = (338683553355196866132239060506473243996936937722905766251719287094792351626652562894868303053666027 : Int) * 1015637175732857086530880707207319770918131605427431725593389948902615789658457973827858952564577185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082F00LogY ^ 2) * q11EdgeS001G018082F00LogH2)) = q11EdgeS001G018082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F00LogY ^ 2) 1 4 q11EdgeS001G018082F00LogH2 q11EdgeS001G018082F00LogH1 q11EdgeS001G018082F00LogH2_exact hBridge32
theorem q11EdgeS001G018082F00LogH0_exact : hsum (q11EdgeS001G018082F00LogY ^ 2) 0 6 = q11EdgeS001G018082F00LogH0 := by
  have hBridge1 : q11EdgeS001G018082F00LogY = N3.frac (29399444147) (1128911071923) := rfl
  have hInt2 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29399444147 : Int) * (29399444147 : Int) * (1274440208310336878917929 : Int) = (864327316152572557609 : Int) * 1128911071923 * 1128911071923 := rfl
  have hBridge6 : (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogY) = N3.frac (864327316152572557609) (1274440208310336878917929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F00LogY ^ 2) = (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogY) := pow_two q11EdgeS001G018082F00LogY
  have hBridge8 : (q11EdgeS001G018082F00LogY ^ 2) = N3.frac (864327316152572557609) (1274440208310336878917929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F00LogH0 = N3.frac (1294661587255401122940555850341274268743453476874166441358640993618861743377425941186838755521967961855583614514101304499308) (1294368853808704609022644654253938849818772507332826003291625453621761349337641581726774862778404007304528197451578200849865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F00LogH1 = N3.frac (338683553355196866132239060506473243996936937722905766251719287094792351626652562894868303053666027) (1015637175732857086530880707207319770918131605427431725593389948902615789658457973827858952564577185) := rfl
  have hInt19 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1015637175732857086530880707207319770918131605427431725593389948902615789658457973827858952564577185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1294368853808704609022644654253938849818772507332826003291625453621761349337641581726774862778404007304528197451578200849865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (864327316152572557609 : Int) * (338683553355196866132239060506473243996936937722905766251719287094792351626652562894868303053666027 : Int) * (1294368853808704609022644654253938849818772507332826003291625453621761349337641581726774862778404007304528197451578200849865 : Int) = (292733446696513917911196087335418924680969541340438067015539997100394039784359460063892743563954551055417062523103649443 : Int) * 1274440208310336878917929 * 1015637175732857086530880707207319770918131605427431725593389948902615789658457973827858952564577185 := rfl
  have hBridge23 : ((q11EdgeS001G018082F00LogY ^ 2) * q11EdgeS001G018082F00LogH1) = N3.frac (292733446696513917911196087335418924680969541340438067015539997100394039784359460063892743563954551055417062523103649443) (1294368853808704609022644654253938849818772507332826003291625453621761349337641581726774862778404007304528197451578200849865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1294368853808704609022644654253938849818772507332826003291625453621761349337641581726774862778404007304528197451578200849865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1294368853808704609022644654253938849818772507332826003291625453621761349337641581726774862778404007304528197451578200849865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1294368853808704609022644654253938849818772507332826003291625453621761349337641581726774862778404007304528197451578200849865 + (292733446696513917911196087335418924680969541340438067015539997100394039784359460063892743563954551055417062523103649443 : Int) * 1) * (1294368853808704609022644654253938849818772507332826003291625453621761349337641581726774862778404007304528197451578200849865 : Int) = (1294661587255401122940555850341274268743453476874166441358640993618861743377425941186838755521967961855583614514101304499308 : Int) * 1 * 1294368853808704609022644654253938849818772507332826003291625453621761349337641581726774862778404007304528197451578200849865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082F00LogY ^ 2) * q11EdgeS001G018082F00LogH1)) = N3.frac (1294661587255401122940555850341274268743453476874166441358640993618861743377425941186838755521967961855583614514101304499308) (1294368853808704609022644654253938849818772507332826003291625453621761349337641581726774862778404007304528197451578200849865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1294368853808704609022644654253938849818772507332826003291625453621761349337641581726774862778404007304528197451578200849865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1294368853808704609022644654253938849818772507332826003291625453621761349337641581726774862778404007304528197451578200849865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1294661587255401122940555850341274268743453476874166441358640993618861743377425941186838755521967961855583614514101304499308 : Int) * 1294368853808704609022644654253938849818772507332826003291625453621761349337641581726774862778404007304528197451578200849865 = (1294661587255401122940555850341274268743453476874166441358640993618861743377425941186838755521967961855583614514101304499308 : Int) * 1294368853808704609022644654253938849818772507332826003291625453621761349337641581726774862778404007304528197451578200849865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082F00LogY ^ 2) * q11EdgeS001G018082F00LogH1)) = q11EdgeS001G018082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F00LogY ^ 2) 0 5 q11EdgeS001G018082F00LogH1 q11EdgeS001G018082F00LogH0 q11EdgeS001G018082F00LogH1_exact hBridge32
theorem q11EdgeS001G018082F00LogP0_exact : (q11EdgeS001G018082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G018082F00LogP0 := by
  have hBridge1 : q11EdgeS001G018082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G018082F00LogP1_exact : (q11EdgeS001G018082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G018082F00LogP1 := by
  have hBridge1 : q11EdgeS001G018082F00LogP1 = N3.frac (864327316152572557609) (1274440208310336878917929) := rfl
  have hBridge2 : q11EdgeS001G018082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082F00LogY = N3.frac (29399444147) (1128911071923) := rfl
  have hInt4 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29399444147 : Int) * (29399444147 : Int) * (1274440208310336878917929 : Int) = (864327316152572557609 : Int) * 1128911071923 * 1128911071923 := rfl
  have hBridge8 : (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogY) = N3.frac (864327316152572557609) (1274440208310336878917929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F00LogY ^ 2) = (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogY) := pow_two q11EdgeS001G018082F00LogY
  have hBridge10 : (q11EdgeS001G018082F00LogY ^ 2) = N3.frac (864327316152572557609) (1274440208310336878917929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (864327316152572557609 : Int) * (1274440208310336878917929 : Int) = (864327316152572557609 : Int) * 1 * 1274440208310336878917929 := rfl
  have hBridge15 : (q11EdgeS001G018082F00LogP0 * (q11EdgeS001G018082F00LogY ^ 2)) = N3.frac (864327316152572557609) (1274440208310336878917929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (864327316152572557609 : Int) * 1274440208310336878917929 = (864327316152572557609 : Int) * 1274440208310336878917929 := rfl
  have hBridge19 : (q11EdgeS001G018082F00LogP0 * (q11EdgeS001G018082F00LogY ^ 2)) = q11EdgeS001G018082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F00LogY ^ 2) 0 q11EdgeS001G018082F00LogP0 q11EdgeS001G018082F00LogP1 q11EdgeS001G018082F00LogP0_exact hBridge19
theorem q11EdgeS001G018082F00LogP2_exact : (q11EdgeS001G018082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G018082F00LogP2 := by
  have hBridge1 : q11EdgeS001G018082F00LogP2 = N3.frac (747061709447509114450163080223351623796881) (1624197844558094857132781477794985325013917649041) := rfl
  have hBridge2 : q11EdgeS001G018082F00LogP1 = N3.frac (864327316152572557609) (1274440208310336878917929) := rfl
  have hBridge3 : q11EdgeS001G018082F00LogY = N3.frac (29399444147) (1128911071923) := rfl
  have hInt4 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29399444147 : Int) * (29399444147 : Int) * (1274440208310336878917929 : Int) = (864327316152572557609 : Int) * 1128911071923 * 1128911071923 := rfl
  have hBridge8 : (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogY) = N3.frac (864327316152572557609) (1274440208310336878917929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F00LogY ^ 2) = (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogY) := pow_two q11EdgeS001G018082F00LogY
  have hBridge10 : (q11EdgeS001G018082F00LogY ^ 2) = N3.frac (864327316152572557609) (1274440208310336878917929) := hBridge9.trans hBridge8
  have hInt11 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1624197844558094857132781477794985325013917649041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (864327316152572557609 : Int) * (864327316152572557609 : Int) * (1624197844558094857132781477794985325013917649041 : Int) = (747061709447509114450163080223351623796881 : Int) * 1274440208310336878917929 * 1274440208310336878917929 := rfl
  have hBridge15 : (q11EdgeS001G018082F00LogP1 * (q11EdgeS001G018082F00LogY ^ 2)) = N3.frac (747061709447509114450163080223351623796881) (1624197844558094857132781477794985325013917649041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1624197844558094857132781477794985325013917649041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1624197844558094857132781477794985325013917649041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (747061709447509114450163080223351623796881 : Int) * 1624197844558094857132781477794985325013917649041 = (747061709447509114450163080223351623796881 : Int) * 1624197844558094857132781477794985325013917649041 := rfl
  have hBridge19 : (q11EdgeS001G018082F00LogP1 * (q11EdgeS001G018082F00LogY ^ 2)) = q11EdgeS001G018082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F00LogY ^ 2) 1 q11EdgeS001G018082F00LogP1 q11EdgeS001G018082F00LogP2 q11EdgeS001G018082F00LogP1_exact hBridge19
theorem q11EdgeS001G018082F00LogP3_exact : (q11EdgeS001G018082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G018082F00LogP3 := by
  have hBridge1 : q11EdgeS001G018082F00LogP3 = N3.frac (645705842327118511480404374817742270437422088110209321687017529) (2069943039355818567633419061027399368355843850490190634685184047664556089) := rfl
  have hBridge2 : q11EdgeS001G018082F00LogP2 = N3.frac (747061709447509114450163080223351623796881) (1624197844558094857132781477794985325013917649041) := rfl
  have hBridge3 : q11EdgeS001G018082F00LogY = N3.frac (29399444147) (1128911071923) := rfl
  have hInt4 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29399444147 : Int) * (29399444147 : Int) * (1274440208310336878917929 : Int) = (864327316152572557609 : Int) * 1128911071923 * 1128911071923 := rfl
  have hBridge8 : (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogY) = N3.frac (864327316152572557609) (1274440208310336878917929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F00LogY ^ 2) = (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogY) := pow_two q11EdgeS001G018082F00LogY
  have hBridge10 : (q11EdgeS001G018082F00LogY ^ 2) = N3.frac (864327316152572557609) (1274440208310336878917929) := hBridge9.trans hBridge8
  have hInt11 : (1624197844558094857132781477794985325013917649041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2069943039355818567633419061027399368355843850490190634685184047664556089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (747061709447509114450163080223351623796881 : Int) * (864327316152572557609 : Int) * (2069943039355818567633419061027399368355843850490190634685184047664556089 : Int) = (645705842327118511480404374817742270437422088110209321687017529 : Int) * 1624197844558094857132781477794985325013917649041 * 1274440208310336878917929 := rfl
  have hBridge15 : (q11EdgeS001G018082F00LogP2 * (q11EdgeS001G018082F00LogY ^ 2)) = N3.frac (645705842327118511480404374817742270437422088110209321687017529) (2069943039355818567633419061027399368355843850490190634685184047664556089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2069943039355818567633419061027399368355843850490190634685184047664556089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2069943039355818567633419061027399368355843850490190634685184047664556089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (645705842327118511480404374817742270437422088110209321687017529 : Int) * 2069943039355818567633419061027399368355843850490190634685184047664556089 = (645705842327118511480404374817742270437422088110209321687017529 : Int) * 2069943039355818567633419061027399368355843850490190634685184047664556089 := rfl
  have hBridge19 : (q11EdgeS001G018082F00LogP2 * (q11EdgeS001G018082F00LogY ^ 2)) = q11EdgeS001G018082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F00LogY ^ 2) 2 q11EdgeS001G018082F00LogP2 q11EdgeS001G018082F00LogP3 q11EdgeS001G018082F00LogP2_exact hBridge19
theorem q11EdgeS001G018082F00LogP4_exact : (q11EdgeS001G018082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G018082F00LogP4 := by
  have hBridge1 : q11EdgeS001G018082F00LogP4 = N3.frac (558101197722634528868695259596691490138418790807040774379564438559663459010745328161) (2638018638267161263716573265473557846540601572538783702839973893253547505606384347604828448219681) := rfl
  have hBridge2 : q11EdgeS001G018082F00LogP3 = N3.frac (645705842327118511480404374817742270437422088110209321687017529) (2069943039355818567633419061027399368355843850490190634685184047664556089) := rfl
  have hBridge3 : q11EdgeS001G018082F00LogY = N3.frac (29399444147) (1128911071923) := rfl
  have hInt4 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29399444147 : Int) * (29399444147 : Int) * (1274440208310336878917929 : Int) = (864327316152572557609 : Int) * 1128911071923 * 1128911071923 := rfl
  have hBridge8 : (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogY) = N3.frac (864327316152572557609) (1274440208310336878917929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F00LogY ^ 2) = (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogY) := pow_two q11EdgeS001G018082F00LogY
  have hBridge10 : (q11EdgeS001G018082F00LogY ^ 2) = N3.frac (864327316152572557609) (1274440208310336878917929) := hBridge9.trans hBridge8
  have hInt11 : (2069943039355818567633419061027399368355843850490190634685184047664556089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2638018638267161263716573265473557846540601572538783702839973893253547505606384347604828448219681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (645705842327118511480404374817742270437422088110209321687017529 : Int) * (864327316152572557609 : Int) * (2638018638267161263716573265473557846540601572538783702839973893253547505606384347604828448219681 : Int) = (558101197722634528868695259596691490138418790807040774379564438559663459010745328161 : Int) * 2069943039355818567633419061027399368355843850490190634685184047664556089 * 1274440208310336878917929 := rfl
  have hBridge15 : (q11EdgeS001G018082F00LogP3 * (q11EdgeS001G018082F00LogY ^ 2)) = N3.frac (558101197722634528868695259596691490138418790807040774379564438559663459010745328161) (2638018638267161263716573265473557846540601572538783702839973893253547505606384347604828448219681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2638018638267161263716573265473557846540601572538783702839973893253547505606384347604828448219681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2638018638267161263716573265473557846540601572538783702839973893253547505606384347604828448219681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (558101197722634528868695259596691490138418790807040774379564438559663459010745328161 : Int) * 2638018638267161263716573265473557846540601572538783702839973893253547505606384347604828448219681 = (558101197722634528868695259596691490138418790807040774379564438559663459010745328161 : Int) * 2638018638267161263716573265473557846540601572538783702839973893253547505606384347604828448219681 := rfl
  have hBridge19 : (q11EdgeS001G018082F00LogP3 * (q11EdgeS001G018082F00LogY ^ 2)) = q11EdgeS001G018082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F00LogY ^ 2) 3 q11EdgeS001G018082F00LogP3 q11EdgeS001G018082F00LogP4 q11EdgeS001G018082F00LogP3_exact hBridge19
theorem q11EdgeS001G018082F00LogP5_exact : (q11EdgeS001G018082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G018082F00LogP5 := by
  have hBridge1 : q11EdgeS001G018082F00LogP5 = N3.frac (482382110369140941927192446408203179242861404427158982766625844581158889924505518732505497606871782527049) (3361997022879752231227648452607633376152655863202145463095131048368211296980887225264350292930919499492281032341761560649) := rfl
  have hBridge2 : q11EdgeS001G018082F00LogP4 = N3.frac (558101197722634528868695259596691490138418790807040774379564438559663459010745328161) (2638018638267161263716573265473557846540601572538783702839973893253547505606384347604828448219681) := rfl
  have hBridge3 : q11EdgeS001G018082F00LogY = N3.frac (29399444147) (1128911071923) := rfl
  have hInt4 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29399444147 : Int) * (29399444147 : Int) * (1274440208310336878917929 : Int) = (864327316152572557609 : Int) * 1128911071923 * 1128911071923 := rfl
  have hBridge8 : (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogY) = N3.frac (864327316152572557609) (1274440208310336878917929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F00LogY ^ 2) = (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogY) := pow_two q11EdgeS001G018082F00LogY
  have hBridge10 : (q11EdgeS001G018082F00LogY ^ 2) = N3.frac (864327316152572557609) (1274440208310336878917929) := hBridge9.trans hBridge8
  have hInt11 : (2638018638267161263716573265473557846540601572538783702839973893253547505606384347604828448219681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3361997022879752231227648452607633376152655863202145463095131048368211296980887225264350292930919499492281032341761560649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (558101197722634528868695259596691490138418790807040774379564438559663459010745328161 : Int) * (864327316152572557609 : Int) * (3361997022879752231227648452607633376152655863202145463095131048368211296980887225264350292930919499492281032341761560649 : Int) = (482382110369140941927192446408203179242861404427158982766625844581158889924505518732505497606871782527049 : Int) * 2638018638267161263716573265473557846540601572538783702839973893253547505606384347604828448219681 * 1274440208310336878917929 := rfl
  have hBridge15 : (q11EdgeS001G018082F00LogP4 * (q11EdgeS001G018082F00LogY ^ 2)) = N3.frac (482382110369140941927192446408203179242861404427158982766625844581158889924505518732505497606871782527049) (3361997022879752231227648452607633376152655863202145463095131048368211296980887225264350292930919499492281032341761560649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3361997022879752231227648452607633376152655863202145463095131048368211296980887225264350292930919499492281032341761560649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3361997022879752231227648452607633376152655863202145463095131048368211296980887225264350292930919499492281032341761560649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (482382110369140941927192446408203179242861404427158982766625844581158889924505518732505497606871782527049 : Int) * 3361997022879752231227648452607633376152655863202145463095131048368211296980887225264350292930919499492281032341761560649 = (482382110369140941927192446408203179242861404427158982766625844581158889924505518732505497606871782527049 : Int) * 3361997022879752231227648452607633376152655863202145463095131048368211296980887225264350292930919499492281032341761560649 := rfl
  have hBridge19 : (q11EdgeS001G018082F00LogP4 * (q11EdgeS001G018082F00LogY ^ 2)) = q11EdgeS001G018082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F00LogY ^ 2) 4 q11EdgeS001G018082F00LogP4 q11EdgeS001G018082F00LogP5 q11EdgeS001G018082F00LogP4_exact hBridge19
theorem q11EdgeS001G018082F00LogP6_exact : (q11EdgeS001G018082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G018082F00LogP6 := by
  have hBridge1 : q11EdgeS001G018082F00LogP6 = N3.frac (416936034815373631885488867237503187310894534543725265708933332165429067372894442842243306619445534642273616244368703153265841) (4284664186177603855566099831359861036214080995429248979366195286841730635257179923837404637092732000970445360433632416364925522480659161426975921) := rfl
  have hBridge2 : q11EdgeS001G018082F00LogP5 = N3.frac (482382110369140941927192446408203179242861404427158982766625844581158889924505518732505497606871782527049) (3361997022879752231227648452607633376152655863202145463095131048368211296980887225264350292930919499492281032341761560649) := rfl
  have hBridge3 : q11EdgeS001G018082F00LogY = N3.frac (29399444147) (1128911071923) := rfl
  have hInt4 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29399444147 : Int) * (29399444147 : Int) * (1274440208310336878917929 : Int) = (864327316152572557609 : Int) * 1128911071923 * 1128911071923 := rfl
  have hBridge8 : (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogY) = N3.frac (864327316152572557609) (1274440208310336878917929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F00LogY ^ 2) = (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogY) := pow_two q11EdgeS001G018082F00LogY
  have hBridge10 : (q11EdgeS001G018082F00LogY ^ 2) = N3.frac (864327316152572557609) (1274440208310336878917929) := hBridge9.trans hBridge8
  have hInt11 : (3361997022879752231227648452607633376152655863202145463095131048368211296980887225264350292930919499492281032341761560649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4284664186177603855566099831359861036214080995429248979366195286841730635257179923837404637092732000970445360433632416364925522480659161426975921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (482382110369140941927192446408203179242861404427158982766625844581158889924505518732505497606871782527049 : Int) * (864327316152572557609 : Int) * (4284664186177603855566099831359861036214080995429248979366195286841730635257179923837404637092732000970445360433632416364925522480659161426975921 : Int) = (416936034815373631885488867237503187310894534543725265708933332165429067372894442842243306619445534642273616244368703153265841 : Int) * 3361997022879752231227648452607633376152655863202145463095131048368211296980887225264350292930919499492281032341761560649 * 1274440208310336878917929 := rfl
  have hBridge15 : (q11EdgeS001G018082F00LogP5 * (q11EdgeS001G018082F00LogY ^ 2)) = N3.frac (416936034815373631885488867237503187310894534543725265708933332165429067372894442842243306619445534642273616244368703153265841) (4284664186177603855566099831359861036214080995429248979366195286841730635257179923837404637092732000970445360433632416364925522480659161426975921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4284664186177603855566099831359861036214080995429248979366195286841730635257179923837404637092732000970445360433632416364925522480659161426975921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4284664186177603855566099831359861036214080995429248979366195286841730635257179923837404637092732000970445360433632416364925522480659161426975921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (416936034815373631885488867237503187310894534543725265708933332165429067372894442842243306619445534642273616244368703153265841 : Int) * 4284664186177603855566099831359861036214080995429248979366195286841730635257179923837404637092732000970445360433632416364925522480659161426975921 = (416936034815373631885488867237503187310894534543725265708933332165429067372894442842243306619445534642273616244368703153265841 : Int) * 4284664186177603855566099831359861036214080995429248979366195286841730635257179923837404637092732000970445360433632416364925522480659161426975921 := rfl
  have hBridge19 : (q11EdgeS001G018082F00LogP5 * (q11EdgeS001G018082F00LogY ^ 2)) = q11EdgeS001G018082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F00LogY ^ 2) 5 q11EdgeS001G018082F00LogP5 q11EdgeS001G018082F00LogP6 q11EdgeS001G018082F00LogP5_exact hBridge19
def q11EdgeS001G018082F00LogPositive : QI := ⟨((2343650735791 : Rat) / 1099511627776), ((2343650735793 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G018082F00LogPositive_exact : logPos q11EdgeS001G018082F00LogArgument q11EdgeS001G018082F00LogK = q11EdgeS001G018082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G018082F00LogArgument q11EdgeS001G018082F00LogK q11EdgeS001G018082F00LogDown q11EdgeS001G018082F00LogUp q11EdgeS001G018082F00LogY q11EdgeS001G018082F00LogH0 q11EdgeS001G018082F00LogP6 q11EdgeS001G018082F00LogPositive
    q11EdgeS001G018082F00LogDown_exact q11EdgeS001G018082F00LogUp_exact q11EdgeS001G018082F00LogY_exact q11EdgeS001G018082F00LogH0_exact q11EdgeS001G018082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F00LogDown = N3.frac (579155258035) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G018082F00LogUp = N3.frac (1158310516071) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G018082F00LogY = N3.frac (29399444147) (1128911071923) := rfl
  have hBridge7 : q11EdgeS001G018082F00LogH0 = N3.frac (1294661587255401122940555850341274268743453476874166441358640993618861743377425941186838755521967961855583614514101304499308) (1294368853808704609022644654253938849818772507332826003291625453621761349337641581726774862778404007304528197451578200849865) := rfl
  have hBridge8 : q11EdgeS001G018082F00LogP6 = N3.frac (416936034815373631885488867237503187310894534543725265708933332165429067372894442842243306619445534642273616244368703153265841) (4284664186177603855566099831359861036214080995429248979366195286841730635257179923837404637092732000970445360433632416364925522480659161426975921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (579155258035 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 579155258034 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G018082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1128911071923 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1128911071922 rfl
  have hInt15 : (0 : Int) * 1128911071923 ≤ (29399444147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29399444147 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G018082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1294368853808704609022644654253938849818772507332826003291625453621761349337641581726774862778404007304528197451578200849865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1461227330216929601359824394014139828793804185541182981100796817217173727480047824079950619648859301901313649276840143609480886739840395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29399444147 : Int) * (1294661587255401122940555850341274268743453476874166441358640993618861743377425941186838755521967961855583614514101304499308 : Int) * (1461227330216929601359824394014139828793804185541182981100796817217173727480047824079950619648859301901313649276840143609480886739840395 : Int) = (38062331023781532337971952123242383752731428365255012439905116687722309230139681098551372884463084926096656954995699845527245346150276 : Int) * 1128911071923 * 1294368853808704609022644654253938849818772507332826003291625453621761349337641581726774862778404007304528197451578200849865 := rfl
  have hBridge21 : (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogH0) = N3.frac (38062331023781532337971952123242383752731428365255012439905116687722309230139681098551372884463084926096656954995699845527245346150276) (1461227330216929601359824394014139828793804185541182981100796817217173727480047824079950619648859301901313649276840143609480886739840395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1461227330216929601359824394014139828793804185541182981100796817217173727480047824079950619648859301901313649276840143609480886739840395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1461227330216929601359824394014139828793804185541182981100796817217173727480047824079950619648859301901313649276840143609480886739840395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (38062331023781532337971952123242383752731428365255012439905116687722309230139681098551372884463084926096656954995699845527245346150276 : Int) * (1461227330216929601359824394014139828793804185541182981100796817217173727480047824079950619648859301901313649276840143609480886739840395 : Int) = (76124662047563064675943904246484767505462856730510024879810233375444618460279362197102745768926169852193313909991399691054490692300552 : Int) * 1 * 1461227330216929601359824394014139828793804185541182981100796817217173727480047824079950619648859301901313649276840143609480886739840395 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogH0)) = N3.frac (76124662047563064675943904246484767505462856730510024879810233375444618460279362197102745768926169852193313909991399691054490692300552) (1461227330216929601359824394014139828793804185541182981100796817217173727480047824079950619648859301901313649276840143609480886739840395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4284664186177603855566099831359861036214080995429248979366195286841730635257179923837404637092732000970445360433632416364925522480659161426975921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4837004839247847208642783430600890253148759698256376328803145230418648588696610724601359968422646889568110148089834063259088718723701767962137681264420166083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29399444147 : Int) * (416936034815373631885488867237503187310894534543725265708933332165429067372894442842243306619445534642273616244368703153265841 : Int) * (4837004839247847208642783430600890253148759698256376328803145230418648588696610724601359968422646889568110148089834063259088718723701767962137681264420166083 : Int) = (12257687668426224547553968252139273139081122992925813078522519857944130430519710194067216025142984379824076805868029591629261873122482627 : Int) * 1128911071923 * 4284664186177603855566099831359861036214080995429248979366195286841730635257179923837404637092732000970445360433632416364925522480659161426975921 := rfl
  have hBridge31 : (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogP6) = N3.frac (12257687668426224547553968252139273139081122992925813078522519857944130430519710194067216025142984379824076805868029591629261873122482627) (4837004839247847208642783430600890253148759698256376328803145230418648588696610724601359968422646889568110148089834063259088718723701767962137681264420166083) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1128911071923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (29399444147 : Int) * (29399444147 : Int) * (1274440208310336878917929 : Int) = (864327316152572557609 : Int) * 1128911071923 * 1128911071923 := rfl
  have hBridge36 : (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogY) = N3.frac (864327316152572557609) (1274440208310336878917929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G018082F00LogY ^ 2) = (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogY) := pow_two q11EdgeS001G018082F00LogY
  have hBridge38 : (q11EdgeS001G018082F00LogY ^ 2) = N3.frac (864327316152572557609) (1274440208310336878917929) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1274440208310336878917929 - (864327316152572557609 : Int) * 1) * (1274440208310336878917929 : Int) = (1273575880994184306360320 : Int) * 1 * 1274440208310336878917929 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G018082F00LogY ^ 2)) = N3.frac (1273575880994184306360320) (1274440208310336878917929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4837004839247847208642783430600890253148759698256376328803145230418648588696610724601359968422646889568110148089834063259088718723701767962137681264420166083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1274440208310336878917929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4833724375100794773185319392349513273521840492664408534570416716383031253533989383663856657379708840772753662488420841746688443708144657326632672114130288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1273575880994184306360320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12257687668426224547553968252139273139081122992925813078522519857944130430519710194067216025142984379824076805868029591629261873122482627 : Int) * 1274440208310336878917929 * (4833724375100794773185319392349513273521840492664408534570416716383031253533989383663856657379708840772753662488420841746688443708144657326632672114130288640 : Int) = (12257687668426224547553968252139273139081122992925813078522519857944130430519710194067216025142984379824076805868029591629261873122482627 : Int) * 4837004839247847208642783430600890253148759698256376328803145230418648588696610724601359968422646889568110148089834063259088718723701767962137681264420166083 * (1273575880994184306360320 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogP6) / ((1 : Rat) - (q11EdgeS001G018082F00LogY ^ 2))) = N3.frac (12257687668426224547553968252139273139081122992925813078522519857944130430519710194067216025142984379824076805868029591629261873122482627) (4833724375100794773185319392349513273521840492664408534570416716383031253533989383663856657379708840772753662488420841746688443708144657326632672114130288640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4833724375100794773185319392349513273521840492664408534570416716383031253533989383663856657379708840772753662488420841746688443708144657326632672114130288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2416862187550397386592659696174756636760920246332204267285208358191515626766994691831928328689854420386376831244210420873344221854072328663316336057065144320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (12257687668426224547553968252139273139081122992925813078522519857944130430519710194067216025142984379824076805868029591629261873122482627 : Int) * (2416862187550397386592659696174756636760920246332204267285208358191515626766994691831928328689854420386376831244210420873344221854072328663316336057065144320 : Int) = (12257687668426224547553968252139273139081122992925813078522519857944130430519710194067216025142984379824076805868029591629261873122482627 : Int) * 1 * 4833724375100794773185319392349513273521840492664408534570416716383031253533989383663856657379708840772753662488420841746688443708144657326632672114130288640 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogP6) / ((1 : Rat) - (q11EdgeS001G018082F00LogY ^ 2)))) = N3.frac (12257687668426224547553968252139273139081122992925813078522519857944130430519710194067216025142984379824076805868029591629261873122482627) (2416862187550397386592659696174756636760920246332204267285208358191515626766994691831928328689854420386376831244210420873344221854072328663316336057065144320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G018082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G018082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G018082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G018082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1158310516071 : Int) * 549755813888 - (579155258035 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G018082F00LogUp - q11EdgeS001G018082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1158310516070 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (579155258035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1158310516070 : Int) = (1 : Int) * 1099511627776 * (579155258035 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G018082F00LogUp - q11EdgeS001G018082F00LogDown) / q11EdgeS001G018082F00LogDown) = N3.frac (1) (1158310516070) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1461227330216929601359824394014139828793804185541182981100796817217173727480047824079950619648859301901313649276840143609480886739840395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2416862187550397386592659696174756636760920246332204267285208358191515626766994691831928328689854420386376831244210420873344221854072328663316336057065144320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12406559229425373251175653107030417402039390597838648572064069572049780217403906084737232087274586024650067733720280160483167005517571287138357191759601074176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((76124662047563064675943904246484767505462856730510024879810233375444618460279362197102745768926169852193313909991399691054490692300552 : Int) * 2416862187550397386592659696174756636760920246332204267285208358191515626766994691831928328689854420386376831244210420873344221854072328663316336057065144320 - (12257687668426224547553968252139273139081122992925813078522519857944130430519710194067216025142984379824076805868029591629261873122482627 : Int) * 1461227330216929601359824394014139828793804185541182981100796817217173727480047824079950619648859301901313649276840143609480886739840395) * (12406559229425373251175653107030417402039390597838648572064069572049780217403906084737232087274586024650067733720280160483167005517571287138357191759601074176 : Int) = (646336890217397841835960105678191403886711507425395468820011080985990778140732414670698091048222232499594501659158997133927686711652175507468441849882235159 : Int) * 1461227330216929601359824394014139828793804185541182981100796817217173727480047824079950619648859301901313649276840143609480886739840395 * 2416862187550397386592659696174756636760920246332204267285208358191515626766994691831928328689854420386376831244210420873344221854072328663316336057065144320 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogP6) / ((1 : Rat) - (q11EdgeS001G018082F00LogY ^ 2))))) = N3.frac (646336890217397841835960105678191403886711507425395468820011080985990778140732414670698091048222232499594501659158997133927686711652175507468441849882235159) (12406559229425373251175653107030417402039390597838648572064069572049780217403906084737232087274586024650067733720280160483167005517571287138357191759601074176) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G018082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (12406559229425373251175653107030417402039390597838648572064069572049780217403906084737232087274586024650067733720280160483167005517571287138357191759601074176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5915908446037947297656847527995308590907759951514553342849764619851007565214112322205177348744671833348306528911724167100509169348512309617212863807488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((646336890217397841835960105678191403886711507425395468820011080985990778140732414670698091048222232499594501659158997133927686711652175507468441849882235159 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 12406559229425373251175653107030417402039390597838648572064069572049780217403906084737232087274586024650067733720280160483167005517571287138357191759601074176) * (5915908446037947297656847527995308590907759951514553342849764619851007565214112322205177348744671833348306528911724167100509169348512309617212863807488000000000000000000000 : Int) = (12609983225439020752858281212705662921584088565589589639863190149752115577072874337108271427724693834880702862935336495496998951774272539743471868311724430711692213783215363 : Int) * 12406559229425373251175653107030417402039390597838648572064069572049780217403906084737232087274586024650067733720280160483167005517571287138357191759601074176 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogP6) / ((1 : Rat) - (q11EdgeS001G018082F00LogY ^ 2))))) + ((q11EdgeS001G018082F00LogK : Rat) * L2.lo)) = N3.frac (12609983225439020752858281212705662921584088565589589639863190149752115577072874337108271427724693834880702862935336495496998951774272539743471868311724430711692213783215363) (5915908446037947297656847527995308590907759951514553342849764619851007565214112322205177348744671833348306528911724167100509169348512309617212863807488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1461227330216929601359824394014139828793804185541182981100796817217173727480047824079950619648859301901313649276840143609480886739840395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2416862187550397386592659696174756636760920246332204267285208358191515626766994691831928328689854420386376831244210420873344221854072328663316336057065144320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (186098388441380598767634796605456261030590858967579728580961043580746703261058591271058481309118790369751016005804202407247505082763569307075357876394016112640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((76124662047563064675943904246484767505462856730510024879810233375444618460279362197102745768926169852193313909991399691054490692300552 : Int) * 2416862187550397386592659696174756636760920246332204267285208358191515626766994691831928328689854420386376831244210420873344221854072328663316336057065144320 + (12257687668426224547553968252139273139081122992925813078522519857944130430519710194067216025142984379824076805868029591629261873122482627 : Int) * 1461227330216929601359824394014139828793804185541182981100796817217173727480047824079950619648859301901313649276840143609480886739840395) * (186098388441380598767634796605456261030590858967579728580961043580746703261058591271058481309118790369751016005804202407247505082763569307075357876394016112640 : Int) = (9695053353260967629427085486110509638623983722210380095718659155700436886203454278183867452023368857380268792759404551501823128778459189722932956209095851943 : Int) * 1461227330216929601359824394014139828793804185541182981100796817217173727480047824079950619648859301901313649276840143609480886739840395 * 2416862187550397386592659696174756636760920246332204267285208358191515626766994691831928328689854420386376831244210420873344221854072328663316336057065144320 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogP6) / ((1 : Rat) - (q11EdgeS001G018082F00LogY ^ 2))))) = N3.frac (9695053353260967629427085486110509638623983722210380095718659155700436886203454278183867452023368857380268792759404551501823128778459189722932956209095851943) (186098388441380598767634796605456261030590858967579728580961043580746703261058591271058481309118790369751016005804202407247505082763569307075357876394016112640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (186098388441380598767634796605456261030590858967579728580961043580746703261058591271058481309118790369751016005804202407247505082763569307075357876394016112640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1158310516070 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (37219677688276119753526959321091252206118171793515945716192208716149340652211718254211696261823758073950203201160840481449501016552713861415071575278803222528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((9695053353260967629427085486110509638623983722210380095718659155700436886203454278183867452023368857380268792759404551501823128778459189722932956209095851943 : Int) * 1158310516070 + (1 : Int) * 186098388441380598767634796605456261030590858967579728580961043580746703261058591271058481309118790369751016005804202407247505082763569307075357876394016112640) * (37219677688276119753526959321091252206118171793515945716192208716149340652211718254211696261823758073950203201160840481449501016552713861415071575278803222528 : Int) = (1939010670684326254693368995965780713775836737920427011037887591600783484297272748188848866517003239383570101363383157944946731186847876621500227372556946619 : Int) * 186098388441380598767634796605456261030590858967579728580961043580746703261058591271058481309118790369751016005804202407247505082763569307075357876394016112640 * 1158310516070 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogP6) / ((1 : Rat) - (q11EdgeS001G018082F00LogY ^ 2))))) + ((q11EdgeS001G018082F00LogUp - q11EdgeS001G018082F00LogDown) / q11EdgeS001G018082F00LogDown)) = N3.frac (1939010670684326254693368995965780713775836737920427011037887591600783484297272748188848866517003239383570101363383157944946731186847876621500227372556946619) (37219677688276119753526959321091252206118171793515945716192208716149340652211718254211696261823758073950203201160840481449501016552713861415071575278803222528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G018082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (37219677688276119753526959321091252206118171793515945716192208716149340652211718254211696261823758073950203201160840481449501016552713861415071575278803222528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (17747725338113841892970542583985925772723279854543660028549293859553022695642336966615532046234015500044919586735172501301527508045536928851638591422464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1939010670684326254693368995965780713775836737920427011037887591600783484297272748188848866517003239383570101363383157944946731186847876621500227372556946619 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 37219677688276119753526959321091252206118171793515945716192208716149340652211718254211696261823758073950203201160840481449501016552713861415071575278803222528) * (17747725338113841892970542583985925772723279854543660028549293859553022695642336966615532046234015500044919586735172501301527508045536928851638591422464000000000000000000000 : Int) = (37829949676332384337898205851249863664319051076945081538415582518969633601709484966168908853014022384772600649072207378091135653395333999322771049305714093529656154291882231 : Int) * 37219677688276119753526959321091252206118171793515945716192208716149340652211718254211696261823758073950203201160840481449501016552713861415071575278803222528 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogP6) / ((1 : Rat) - (q11EdgeS001G018082F00LogY ^ 2))))) + ((q11EdgeS001G018082F00LogUp - q11EdgeS001G018082F00LogDown) / q11EdgeS001G018082F00LogDown)) + ((q11EdgeS001G018082F00LogK : Rat) * L2.hi)) = N3.frac (37829949676332384337898205851249863664319051076945081538415582518969633601709484966168908853014022384772600649072207378091135653395333999322771049305714093529656154291882231) (17747725338113841892970542583985925772723279854543660028549293859553022695642336966615532046234015500044919586735172501301527508045536928851638591422464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5915908446037947297656847527995308590907759951514553342849764619851007565214112322205177348744671833348306528911724167100509169348512309617212863807488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2343650735791 : Int) * 5915908446037947297656847527995308590907759951514553342849764619851007565214112322205177348744671833348306528911724167100509169348512309617212863807488000000000000000000000 ≤ (12609983225439020752858281212705662921584088565589589639863190149752115577072874337108271427724693834880702862935336495496998951774272539743471868311724430711692213783215363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1485877341902981607858281807014040234073219271272279413184516040319887375928917196112901963321843929243688882659661793913024946000673575998516821956624132288106959300722688 rfl
  have hInt114 : (12609983225439020752858281212705662921584088565589589639863190149752115577072874337108271427724693834880702862935336495496998951774272539743471868311724430711692213783215363 : Int) * 1099511627776 < ((2343650735791 : Int)+1) * 5915908446037947297656847527995308590907759951514553342849764619851007565214112322205177348744671833348306528911724167100509169348512309617212863807488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4430031104134965689798565720981268356834540680242273929665248579531120189285195126092275385422827904104617646252062373187484223347838733618696041850863867711893040699277311 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogP6) / ((1 : Rat) - (q11EdgeS001G018082F00LogY ^ 2))))) + ((q11EdgeS001G018082F00LogK : Rat) * L2.lo))) = N3.frac (2343650735791) 1099511627776 := root129_rdn_cert (2343650735791 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (17747725338113841892970542583985925772723279854543660028549293859553022695642336966615532046234015500044919586735172501301527508045536928851638591422464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2343650735793 : Int)-1) * 17747725338113841892970542583985925772723279854543660028549293859553022695642336966615532046234015500044919586735172501301527508045536928851638591422464000000000000000000000 < (37829949676332384337898205851249863664319051076945081538415582518969633601709484966168908853014022384772600649072207378091135653395333999322771049305714093529656154291882231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3556711065338082557581428238304905510792867362111131112083090850063167536084243407319086735614936762817282725051620056682203693725339652973044117225059535043640429700448255 rfl
  have hInt118 : (37829949676332384337898205851249863664319051076945081538415582518969633601709484966168908853014022384772600649072207378091135653395333999322771049305714093529656154291882231 : Int) * 1099511627776 ≤ (2343650735793 : Int) * 17747725338113841892970542583985925772723279854543660028549293859553022695642336966615532046234015500044919586735172501301527508045536928851638591422464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14191014272775759335389114345681020261930412492432528916466203009489855159558093559296445310619078737227636861683552444619323814320197275878594474197404464956359570299551744 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogP6) / ((1 : Rat) - (q11EdgeS001G018082F00LogY ^ 2))))) + ((q11EdgeS001G018082F00LogUp - q11EdgeS001G018082F00LogDown) / q11EdgeS001G018082F00LogDown)) + ((q11EdgeS001G018082F00LogK : Rat) * L2.hi))) = N3.frac (2343650735793) 1099511627776 := root129_rup_cert (2343650735793 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G018082F00LogPositive.lo = N3.frac (2343650735791) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G018082F00LogPositive.hi = N3.frac (2343650735793) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2343650735791 : Int) * 1099511627776 = (2343650735791 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogP6) / ((1 : Rat) - (q11EdgeS001G018082F00LogY ^ 2))))) + ((q11EdgeS001G018082F00LogK : Rat) * L2.lo))) = q11EdgeS001G018082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2343650735793 : Int) * 1099511627776 = (2343650735793 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G018082F00LogY * q11EdgeS001G018082F00LogP6) / ((1 : Rat) - (q11EdgeS001G018082F00LogY ^ 2))))) + ((q11EdgeS001G018082F00LogUp - q11EdgeS001G018082F00LogDown) / q11EdgeS001G018082F00LogDown)) + ((q11EdgeS001G018082F00LogK : Rat) * L2.hi))) = q11EdgeS001G018082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G018082F00LogValue : QI := ⟨((2343650735791 : Rat) / 1099511627776), ((2343650735793 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G018082F00LogValue_exact : logI q11EdgeS001G018082F00LogArgument = q11EdgeS001G018082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G018082F00LogArgument q11EdgeS001G018082F00LogK q11EdgeS001G018082F00LogPositive q11EdgeS001G018082F00LogValue q11EdgeS001G018082F00LogK_exact q11EdgeS001G018082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F00LogArgument = N3.frac (211545804945003911027682617155535343706749241) (25100897936830131506501887017488256025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25100897936830131506501887017488256025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25100897936830131506501887017488256024999999 rfl
  have hInt7 : (0 : Int) * 25100897936830131506501887017488256025000000 < (211545804945003911027682617155535343706749241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211545804945003911027682617155535343706749240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G018082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082F00LogPositive.lo = N3.frac (2343650735791) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G018082F00LogPositive.hi = N3.frac (2343650735793) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G018082F00LogValue.lo = N3.frac (2343650735791) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G018082F00LogValue.hi = N3.frac (2343650735793) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2343650735791 : Int) * 1099511627776 = (2343650735791 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G018082F00LogPositive.lo = q11EdgeS001G018082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2343650735793 : Int) * 1099511627776 = (2343650735793 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G018082F00LogPositive.hi = q11EdgeS001G018082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G018082F00AtanMagnitude : Rat := ((14535525855896697566421 : Rat) / 514094385850000000000)
def q11EdgeS001G018082F00AtanReduced : Rat := ((514094385850000000000 : Rat) / 14535525855896697566421)
def q11EdgeS001G018082F00AtanRatio : Rat := ((514094385850000000000 : Rat) / 14535525855896697566421)
def q11EdgeS001G018082F00AtanDown : Rat := ((38887671531 : Rat) / 1099511627776)
def q11EdgeS001G018082F00AtanUp : Rat := ((9721917883 : Rat) / 274877906944)
def q11EdgeS001G018082F00AtanIndex : Nat := 0
theorem q11EdgeS001G018082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G018082F00AtanArgument = q11EdgeS001G018082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G018082F00AtanArgument = N3.frac (14535525855896697566421) (514094385850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt5 : (0 : Int) * 514094385850000000000 ≤ (14535525855896697566421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14535525855896697566421 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G018082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G018082F00AtanMagnitude = N3.frac (14535525855896697566421) (514094385850000000000) := rfl
  have hInt8 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14535525855896697566421 : Int) * 514094385850000000000 = (14535525855896697566421 : Int) * 514094385850000000000 := rfl
  have hBridge11 : q11EdgeS001G018082F00AtanArgument = q11EdgeS001G018082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G018082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G018082F00AtanMagnitude = q11EdgeS001G018082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G018082F00AtanMagnitude = N3.frac (14535525855896697566421) (514094385850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt5 : (1 : Int) * 514094385850000000000 < (14535525855896697566421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14021431470046697566420 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G018082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14535525855896697566421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14535525855896697566421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 514094385850000000000 * (14535525855896697566421 : Int) = (514094385850000000000 : Int) * 1 * (14535525855896697566421 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G018082F00AtanMagnitude) = N3.frac (514094385850000000000) (14535525855896697566421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G018082F00AtanReduced = N3.frac (514094385850000000000) (14535525855896697566421) := rfl
  have hInt14 : (14535525855896697566421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14535525855896697566421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (514094385850000000000 : Int) * 14535525855896697566421 = (514094385850000000000 : Int) * 14535525855896697566421 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G018082F00AtanMagnitude) = q11EdgeS001G018082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G018082F00AtanIndex_exact : atIdx q11EdgeS001G018082F00AtanReduced = q11EdgeS001G018082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G018082F00AtanReduced = N3.frac (514094385850000000000) (14535525855896697566421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14535525855896697566421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14535525855896697566420 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (514094385850000000000 : Int) * 8 < (1 : Int) * 14535525855896697566421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10422770769096697566420 rfl
  have hBridge13 : q11EdgeS001G018082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G018082F00AtanIndex]
theorem q11EdgeS001G018082F00AtanRatio_exact : (q11EdgeS001G018082F00AtanReduced - (q11EdgeS001G018082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G018082F00AtanReduced * ((q11EdgeS001G018082F00AtanIndex : Rat) / 4)) = q11EdgeS001G018082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G018082F00AtanReduced = N3.frac (514094385850000000000) (14535525855896697566421) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G018082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G018082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G018082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G018082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14535525855896697566421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14535525855896697566421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((514094385850000000000 : Int) * 1 - (0 : Int) * 14535525855896697566421) * (14535525855896697566421 : Int) = (514094385850000000000 : Int) * 14535525855896697566421 * 1 := rfl
  have hBridge16 : (q11EdgeS001G018082F00AtanReduced - ((q11EdgeS001G018082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (514094385850000000000) (14535525855896697566421) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14535525855896697566421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (514094385850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14535525855896697566421 * 1 := rfl
  have hBridge22 : (q11EdgeS001G018082F00AtanReduced * ((q11EdgeS001G018082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G018082F00AtanReduced * ((q11EdgeS001G018082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14535525855896697566421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14535525855896697566421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (514094385850000000000 : Int) * 1 * (14535525855896697566421 : Int) = (514094385850000000000 : Int) * 14535525855896697566421 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082F00AtanReduced - ((q11EdgeS001G018082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082F00AtanReduced * ((q11EdgeS001G018082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (514094385850000000000) (14535525855896697566421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G018082F00AtanRatio = N3.frac (514094385850000000000) (14535525855896697566421) := rfl
  have hInt35 : (14535525855896697566421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14535525855896697566421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (514094385850000000000 : Int) * 14535525855896697566421 = (514094385850000000000 : Int) * 14535525855896697566421 := rfl
  have hBridge38 : ((q11EdgeS001G018082F00AtanReduced - ((q11EdgeS001G018082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082F00AtanReduced * ((q11EdgeS001G018082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G018082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G018082F00AtanDown_exact : rdn q11EdgeS001G018082F00AtanRatio = q11EdgeS001G018082F00AtanDown := by
  have hBridge1 : q11EdgeS001G018082F00AtanRatio = N3.frac (514094385850000000000) (14535525855896697566421) := rfl
  have hInt2 : 0 < (14535525855896697566421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (38887671531 : Int) * 14535525855896697566421 ≤ (514094385850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1968106938973096739449 rfl
  have hInt4 : (514094385850000000000 : Int) * 1099511627776 < ((38887671531 : Int)+1) * 14535525855896697566421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12567418916923600826971 rfl
  have hBridge5 : (rdn q11EdgeS001G018082F00AtanRatio) = N3.frac (38887671531) 1099511627776 := root129_rdn_cert (38887671531 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082F00AtanDown = N3.frac (38887671531) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38887671531 : Int) * 1099511627776 = (38887671531 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G018082F00AtanRatio) = q11EdgeS001G018082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G018082F00AtanUp_exact : rup q11EdgeS001G018082F00AtanRatio = q11EdgeS001G018082F00AtanUp := by
  have hBridge1 : q11EdgeS001G018082F00AtanRatio = N3.frac (514094385850000000000) (14535525855896697566421) := rfl
  have hInt2 : 0 < (14535525855896697566421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((38887671532 : Int)-1) * 14535525855896697566421 < (514094385850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1968106938973096739448 rfl
  have hInt4 : (514094385850000000000 : Int) * 1099511627776 ≤ (38887671532 : Int) * 14535525855896697566421 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12567418916923600826972 rfl
  have hBridge5 : (rup q11EdgeS001G018082F00AtanRatio) = N3.frac (38887671532) 1099511627776 := root129_rup_cert (38887671532 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082F00AtanUp = N3.frac (9721917883) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38887671532 : Int) * 274877906944 = (9721917883 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G018082F00AtanRatio) = q11EdgeS001G018082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G018082F00AtanH0 : Rat := ((993751978185194101469134152824023405652175512177890730284538685223920173806874956929843414123043716163360174068913413425557 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G018082F00AtanH1 : Rat := ((821738347124740180401470418950732628414157432408721536451598958495182375835880184448677328806631369 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G018082F00AtanH2 : Rat := ((135925783482493659363776153487223180027846476662835691626358505984603203877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G018082F00AtanH3 : Rat := ((16060892758487874155152525338331071429387895394775 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G018082F00AtanH4 : Rat := ((13284573756786994390812287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G018082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082F00AtanP1 : Rat := ((1512250997102947883961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G018082F00AtanP2 : Rat := ((2286903078238860089328723385046047521049521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G018082F00AtanP3 : Rat := ((3458371460344517006959458872490227764044504241461134792842632681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G018082F00AtanP4 : Rat := ((5229925689258373831051479068418896210369858154479643937917372965691976079577334329441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G018082F00AtanP5 : Rat := ((7908960338355297799588732792847753693524348639665280363499953367445852421318991165808593819149993813995801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G018082F00AtanP6 : Rat := ((11960333157725467168825119851412269489323754672089867776871696374115622766755235255548916699280863064989417998880704539089247761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G018082F00AtanH6_exact : hsum (-q11EdgeS001G018082F00AtanDown ^ 2) 6 0 = q11EdgeS001G018082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G018082F00AtanDown = N3.frac (38887671531) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38887671531 : Int) * (38887671531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1512250997102947883961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanDown) = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F00AtanDown ^ 2) = (q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanDown) := pow_two q11EdgeS001G018082F00AtanDown
  have hBridge8 : (q11EdgeS001G018082F00AtanDown ^ 2) = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F00AtanDown ^ 2)) = N3.frac (-1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G018082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G018082F00AtanH5_exact : hsum (-q11EdgeS001G018082F00AtanDown ^ 2) 5 1 = q11EdgeS001G018082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G018082F00AtanDown = N3.frac (38887671531) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38887671531 : Int) * (38887671531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1512250997102947883961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanDown) = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F00AtanDown ^ 2) = (q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanDown) := pow_two q11EdgeS001G018082F00AtanDown
  have hBridge8 : (q11EdgeS001G018082F00AtanDown ^ 2) = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F00AtanDown ^ 2)) = N3.frac (-1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1512250997102947883961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F00AtanDown ^ 2)) * q11EdgeS001G018082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082F00AtanDown ^ 2)) * q11EdgeS001G018082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082F00AtanDown ^ 2)) * q11EdgeS001G018082F00AtanH6)) = q11EdgeS001G018082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F00AtanDown ^ 2) 5 0 q11EdgeS001G018082F00AtanH6 q11EdgeS001G018082F00AtanH5 q11EdgeS001G018082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8d1952f8a6318d61 : q11EdgeS001G018082F00AtanH4 = N3.frac (13284573756786994390812287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G018082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F00AtanH4_exact : hsum (-q11EdgeS001G018082F00AtanDown ^ 2) 4 2 = q11EdgeS001G018082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G018082F00AtanDown = N3.frac (38887671531) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38887671531 : Int) * (38887671531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1512250997102947883961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanDown) = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F00AtanDown ^ 2) = (q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanDown) := pow_two q11EdgeS001G018082F00AtanDown
  have hBridge8 : (q11EdgeS001G018082F00AtanDown ^ 2) = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F00AtanDown ^ 2)) = N3.frac (-1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F00AtanH4 = N3.frac (13284573756786994390812287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8d1952f8a6318d61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1512250997102947883961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1512250997102947883961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F00AtanDown ^ 2)) * q11EdgeS001G018082F00AtanH5) = N3.frac (-1512250997102947883961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1512250997102947883961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13284573756786994390812287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082F00AtanDown ^ 2)) * q11EdgeS001G018082F00AtanH5)) = N3.frac (13284573756786994390812287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13284573756786994390812287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13284573756786994390812287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082F00AtanDown ^ 2)) * q11EdgeS001G018082F00AtanH5)) = q11EdgeS001G018082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F00AtanDown ^ 2) 4 1 q11EdgeS001G018082F00AtanH5 q11EdgeS001G018082F00AtanH4 q11EdgeS001G018082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f1e55da170719288 : q11EdgeS001G018082F00AtanH3 = N3.frac (16060892758487874155152525338331071429387895394775) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G018082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F00AtanH3_exact : hsum (-q11EdgeS001G018082F00AtanDown ^ 2) 3 3 = q11EdgeS001G018082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G018082F00AtanDown = N3.frac (38887671531) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38887671531 : Int) * (38887671531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1512250997102947883961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanDown) = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F00AtanDown ^ 2) = (q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanDown) := pow_two q11EdgeS001G018082F00AtanDown
  have hBridge8 : (q11EdgeS001G018082F00AtanDown ^ 2) = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F00AtanDown ^ 2)) = N3.frac (-1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F00AtanH3 = N3.frac (16060892758487874155152525338331071429387895394775) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f1e55da170719288
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F00AtanH4 = N3.frac (13284573756786994390812287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8d1952f8a6318d61
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1512250997102947883961 : Int) * (13284573756786994390812287 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2232178878865420726858260221148826689623225423 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F00AtanDown ^ 2)) * q11EdgeS001G018082F00AtanH4) = N3.frac (-2232178878865420726858260221148826689623225423) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2232178878865420726858260221148826689623225423 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16060892758487874155152525338331071429387895394775 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082F00AtanDown ^ 2)) * q11EdgeS001G018082F00AtanH4)) = N3.frac (16060892758487874155152525338331071429387895394775) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16060892758487874155152525338331071429387895394775 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16060892758487874155152525338331071429387895394775 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082F00AtanDown ^ 2)) * q11EdgeS001G018082F00AtanH4)) = q11EdgeS001G018082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F00AtanDown ^ 2) 3 2 q11EdgeS001G018082F00AtanH4 q11EdgeS001G018082F00AtanH3 q11EdgeS001G018082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b36963cf210b2309 : q11EdgeS001G018082F00AtanH2 = N3.frac (135925783482493659363776153487223180027846476662835691626358505984603203877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G018082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F00AtanH2_exact : hsum (-q11EdgeS001G018082F00AtanDown ^ 2) 2 4 = q11EdgeS001G018082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G018082F00AtanDown = N3.frac (38887671531) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38887671531 : Int) * (38887671531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1512250997102947883961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanDown) = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F00AtanDown ^ 2) = (q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanDown) := pow_two q11EdgeS001G018082F00AtanDown
  have hBridge8 : (q11EdgeS001G018082F00AtanDown ^ 2) = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F00AtanDown ^ 2)) = N3.frac (-1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F00AtanH2 = N3.frac (135925783482493659363776153487223180027846476662835691626358505984603203877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b36963cf210b2309
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F00AtanH3 = N3.frac (16060892758487874155152525338331071429387895394775) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f1e55da170719288
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1512250997102947883961 : Int) * (16060892758487874155152525338331071429387895394775 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-24288101088386802827550813996309138173956679317393629801034302985703775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F00AtanDown ^ 2)) * q11EdgeS001G018082F00AtanH3) = N3.frac (-24288101088386802827550813996309138173956679317393629801034302985703775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-24288101088386802827550813996309138173956679317393629801034302985703775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135925783482493659363776153487223180027846476662835691626358505984603203877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082F00AtanDown ^ 2)) * q11EdgeS001G018082F00AtanH3)) = N3.frac (135925783482493659363776153487223180027846476662835691626358505984603203877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135925783482493659363776153487223180027846476662835691626358505984603203877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135925783482493659363776153487223180027846476662835691626358505984603203877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082F00AtanDown ^ 2)) * q11EdgeS001G018082F00AtanH3)) = q11EdgeS001G018082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F00AtanDown ^ 2) 2 3 q11EdgeS001G018082F00AtanH3 q11EdgeS001G018082F00AtanH2 q11EdgeS001G018082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7ebb6b7ae7c3cd1b : q11EdgeS001G018082F00AtanH1 = N3.frac (821738347124740180401470418950732628414157432408721536451598958495182375835880184448677328806631369) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G018082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F00AtanH1_exact : hsum (-q11EdgeS001G018082F00AtanDown ^ 2) 1 5 = q11EdgeS001G018082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G018082F00AtanDown = N3.frac (38887671531) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38887671531 : Int) * (38887671531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1512250997102947883961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanDown) = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F00AtanDown ^ 2) = (q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanDown) := pow_two q11EdgeS001G018082F00AtanDown
  have hBridge8 : (q11EdgeS001G018082F00AtanDown ^ 2) = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F00AtanDown ^ 2)) = N3.frac (-1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F00AtanH1 = N3.frac (821738347124740180401470418950732628414157432408721536451598958495182375835880184448677328806631369) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7ebb6b7ae7c3cd1b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F00AtanH2 = N3.frac (135925783482493659363776153487223180027846476662835691626358505984603203877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b36963cf210b2309
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1512250997102947883961 : Int) * (135925783482493659363776153487223180027846476662835691626358505984603203877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-205553901603400440204312641514978569294602899529926659337353505457406196555475770054358221316797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F00AtanDown ^ 2)) * q11EdgeS001G018082F00AtanH2) = N3.frac (-205553901603400440204312641514978569294602899529926659337353505457406196555475770054358221316797) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-205553901603400440204312641514978569294602899529926659337353505457406196555475770054358221316797 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821738347124740180401470418950732628414157432408721536451598958495182375835880184448677328806631369 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082F00AtanDown ^ 2)) * q11EdgeS001G018082F00AtanH2)) = N3.frac (821738347124740180401470418950732628414157432408721536451598958495182375835880184448677328806631369) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821738347124740180401470418950732628414157432408721536451598958495182375835880184448677328806631369 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821738347124740180401470418950732628414157432408721536451598958495182375835880184448677328806631369 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082F00AtanDown ^ 2)) * q11EdgeS001G018082F00AtanH2)) = q11EdgeS001G018082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F00AtanDown ^ 2) 1 4 q11EdgeS001G018082F00AtanH2 q11EdgeS001G018082F00AtanH1 q11EdgeS001G018082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cf5a2c82681f42ed : q11EdgeS001G018082F00AtanH0 = N3.frac (993751978185194101469134152824023405652175512177890730284538685223920173806874956929843414123043716163360174068913413425557) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G018082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F00AtanH0_exact : hsum (-q11EdgeS001G018082F00AtanDown ^ 2) 0 6 = q11EdgeS001G018082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G018082F00AtanDown = N3.frac (38887671531) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38887671531 : Int) * (38887671531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1512250997102947883961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanDown) = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F00AtanDown ^ 2) = (q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanDown) := pow_two q11EdgeS001G018082F00AtanDown
  have hBridge8 : (q11EdgeS001G018082F00AtanDown ^ 2) = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F00AtanDown ^ 2)) = N3.frac (-1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F00AtanH0 = N3.frac (993751978185194101469134152824023405652175512177890730284538685223920173806874956929843414123043716163360174068913413425557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cf5a2c82681f42ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F00AtanH1 = N3.frac (821738347124740180401470418950732628414157432408721536451598958495182375835880184448677328806631369) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7ebb6b7ae7c3cd1b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1512250997102947883961 : Int) * (821738347124740180401470418950732628414157432408721536451598958495182375835880184448677328806631369 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-414224878265705548394728397136165964761218061360322155265167044229160669608903002570046889809348939462547140594371524203 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F00AtanDown ^ 2)) * q11EdgeS001G018082F00AtanH1) = N3.frac (-414224878265705548394728397136165964761218061360322155265167044229160669608903002570046889809348939462547140594371524203) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-414224878265705548394728397136165964761218061360322155265167044229160669608903002570046889809348939462547140594371524203 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993751978185194101469134152824023405652175512177890730284538685223920173806874956929843414123043716163360174068913413425557 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082F00AtanDown ^ 2)) * q11EdgeS001G018082F00AtanH1)) = N3.frac (993751978185194101469134152824023405652175512177890730284538685223920173806874956929843414123043716163360174068913413425557) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993751978185194101469134152824023405652175512177890730284538685223920173806874956929843414123043716163360174068913413425557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993751978185194101469134152824023405652175512177890730284538685223920173806874956929843414123043716163360174068913413425557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082F00AtanDown ^ 2)) * q11EdgeS001G018082F00AtanH1)) = q11EdgeS001G018082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F00AtanDown ^ 2) 0 5 q11EdgeS001G018082F00AtanH1 q11EdgeS001G018082F00AtanH0 q11EdgeS001G018082F00AtanH1_exact hBridge33
theorem q11EdgeS001G018082F00AtanP0_exact : (q11EdgeS001G018082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G018082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G018082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cdb171617a3990fb : q11EdgeS001G018082F00AtanP1 = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G018082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F00AtanP1_exact : (q11EdgeS001G018082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G018082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G018082F00AtanP1 = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cdb171617a3990fb
  have hBridge2 : q11EdgeS001G018082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082F00AtanDown = N3.frac (38887671531) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38887671531 : Int) * (38887671531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1512250997102947883961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanDown) = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F00AtanDown ^ 2) = (q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanDown) := pow_two q11EdgeS001G018082F00AtanDown
  have hBridge10 : (q11EdgeS001G018082F00AtanDown ^ 2) = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1512250997102947883961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1512250997102947883961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F00AtanP0 * (q11EdgeS001G018082F00AtanDown ^ 2)) = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1512250997102947883961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1512250997102947883961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F00AtanP0 * (q11EdgeS001G018082F00AtanDown ^ 2)) = q11EdgeS001G018082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F00AtanDown ^ 2) 0 q11EdgeS001G018082F00AtanP0 q11EdgeS001G018082F00AtanP1 q11EdgeS001G018082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f48a84d24ef49367 : q11EdgeS001G018082F00AtanP2 = N3.frac (2286903078238860089328723385046047521049521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G018082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F00AtanP2_exact : (q11EdgeS001G018082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G018082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G018082F00AtanP2 = N3.frac (2286903078238860089328723385046047521049521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f48a84d24ef49367
  have hBridge2 : q11EdgeS001G018082F00AtanP1 = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cdb171617a3990fb
  have hBridge3 : q11EdgeS001G018082F00AtanDown = N3.frac (38887671531) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38887671531 : Int) * (38887671531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1512250997102947883961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanDown) = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F00AtanDown ^ 2) = (q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanDown) := pow_two q11EdgeS001G018082F00AtanDown
  have hBridge10 : (q11EdgeS001G018082F00AtanDown ^ 2) = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1512250997102947883961 : Int) * (1512250997102947883961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2286903078238860089328723385046047521049521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F00AtanP1 * (q11EdgeS001G018082F00AtanDown ^ 2)) = N3.frac (2286903078238860089328723385046047521049521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2286903078238860089328723385046047521049521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2286903078238860089328723385046047521049521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F00AtanP1 * (q11EdgeS001G018082F00AtanDown ^ 2)) = q11EdgeS001G018082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F00AtanDown ^ 2) 1 q11EdgeS001G018082F00AtanP1 q11EdgeS001G018082F00AtanP2 q11EdgeS001G018082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_80fe276049e6c934 : q11EdgeS001G018082F00AtanP3 = N3.frac (3458371460344517006959458872490227764044504241461134792842632681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G018082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F00AtanP3_exact : (q11EdgeS001G018082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G018082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G018082F00AtanP3 = N3.frac (3458371460344517006959458872490227764044504241461134792842632681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_80fe276049e6c934
  have hBridge2 : q11EdgeS001G018082F00AtanP2 = N3.frac (2286903078238860089328723385046047521049521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f48a84d24ef49367
  have hBridge3 : q11EdgeS001G018082F00AtanDown = N3.frac (38887671531) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38887671531 : Int) * (38887671531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1512250997102947883961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanDown) = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F00AtanDown ^ 2) = (q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanDown) := pow_two q11EdgeS001G018082F00AtanDown
  have hBridge10 : (q11EdgeS001G018082F00AtanDown ^ 2) = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2286903078238860089328723385046047521049521 : Int) * (1512250997102947883961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3458371460344517006959458872490227764044504241461134792842632681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F00AtanP2 * (q11EdgeS001G018082F00AtanDown ^ 2)) = N3.frac (3458371460344517006959458872490227764044504241461134792842632681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3458371460344517006959458872490227764044504241461134792842632681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3458371460344517006959458872490227764044504241461134792842632681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F00AtanP2 * (q11EdgeS001G018082F00AtanDown ^ 2)) = q11EdgeS001G018082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F00AtanDown ^ 2) 2 q11EdgeS001G018082F00AtanP2 q11EdgeS001G018082F00AtanP3 q11EdgeS001G018082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_68cbb7c757dd3e35 : q11EdgeS001G018082F00AtanP4 = N3.frac (5229925689258373831051479068418896210369858154479643937917372965691976079577334329441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G018082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F00AtanP4_exact : (q11EdgeS001G018082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G018082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G018082F00AtanP4 = N3.frac (5229925689258373831051479068418896210369858154479643937917372965691976079577334329441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_68cbb7c757dd3e35
  have hBridge2 : q11EdgeS001G018082F00AtanP3 = N3.frac (3458371460344517006959458872490227764044504241461134792842632681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_80fe276049e6c934
  have hBridge3 : q11EdgeS001G018082F00AtanDown = N3.frac (38887671531) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38887671531 : Int) * (38887671531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1512250997102947883961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanDown) = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F00AtanDown ^ 2) = (q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanDown) := pow_two q11EdgeS001G018082F00AtanDown
  have hBridge10 : (q11EdgeS001G018082F00AtanDown ^ 2) = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3458371460344517006959458872490227764044504241461134792842632681 : Int) * (1512250997102947883961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5229925689258373831051479068418896210369858154479643937917372965691976079577334329441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F00AtanP3 * (q11EdgeS001G018082F00AtanDown ^ 2)) = N3.frac (5229925689258373831051479068418896210369858154479643937917372965691976079577334329441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5229925689258373831051479068418896210369858154479643937917372965691976079577334329441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5229925689258373831051479068418896210369858154479643937917372965691976079577334329441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F00AtanP3 * (q11EdgeS001G018082F00AtanDown ^ 2)) = q11EdgeS001G018082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F00AtanDown ^ 2) 3 q11EdgeS001G018082F00AtanP3 q11EdgeS001G018082F00AtanP4 q11EdgeS001G018082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e370023ce7710576 : q11EdgeS001G018082F00AtanP5 = N3.frac (7908960338355297799588732792847753693524348639665280363499953367445852421318991165808593819149993813995801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G018082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F00AtanP5_exact : (q11EdgeS001G018082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G018082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G018082F00AtanP5 = N3.frac (7908960338355297799588732792847753693524348639665280363499953367445852421318991165808593819149993813995801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e370023ce7710576
  have hBridge2 : q11EdgeS001G018082F00AtanP4 = N3.frac (5229925689258373831051479068418896210369858154479643937917372965691976079577334329441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_68cbb7c757dd3e35
  have hBridge3 : q11EdgeS001G018082F00AtanDown = N3.frac (38887671531) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38887671531 : Int) * (38887671531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1512250997102947883961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanDown) = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F00AtanDown ^ 2) = (q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanDown) := pow_two q11EdgeS001G018082F00AtanDown
  have hBridge10 : (q11EdgeS001G018082F00AtanDown ^ 2) = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5229925689258373831051479068418896210369858154479643937917372965691976079577334329441 : Int) * (1512250997102947883961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7908960338355297799588732792847753693524348639665280363499953367445852421318991165808593819149993813995801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F00AtanP4 * (q11EdgeS001G018082F00AtanDown ^ 2)) = N3.frac (7908960338355297799588732792847753693524348639665280363499953367445852421318991165808593819149993813995801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7908960338355297799588732792847753693524348639665280363499953367445852421318991165808593819149993813995801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7908960338355297799588732792847753693524348639665280363499953367445852421318991165808593819149993813995801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F00AtanP4 * (q11EdgeS001G018082F00AtanDown ^ 2)) = q11EdgeS001G018082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F00AtanDown ^ 2) 4 q11EdgeS001G018082F00AtanP4 q11EdgeS001G018082F00AtanP5 q11EdgeS001G018082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7158379a7c52b54a : q11EdgeS001G018082F00AtanP6 = N3.frac (11960333157725467168825119851412269489323754672089867776871696374115622766755235255548916699280863064989417998880704539089247761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G018082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F00AtanP6_exact : (q11EdgeS001G018082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G018082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G018082F00AtanP6 = N3.frac (11960333157725467168825119851412269489323754672089867776871696374115622766755235255548916699280863064989417998880704539089247761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7158379a7c52b54a
  have hBridge2 : q11EdgeS001G018082F00AtanP5 = N3.frac (7908960338355297799588732792847753693524348639665280363499953367445852421318991165808593819149993813995801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e370023ce7710576
  have hBridge3 : q11EdgeS001G018082F00AtanDown = N3.frac (38887671531) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38887671531 : Int) * (38887671531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1512250997102947883961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanDown) = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F00AtanDown ^ 2) = (q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanDown) := pow_two q11EdgeS001G018082F00AtanDown
  have hBridge10 : (q11EdgeS001G018082F00AtanDown ^ 2) = N3.frac (1512250997102947883961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7908960338355297799588732792847753693524348639665280363499953367445852421318991165808593819149993813995801 : Int) * (1512250997102947883961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11960333157725467168825119851412269489323754672089867776871696374115622766755235255548916699280863064989417998880704539089247761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F00AtanP5 * (q11EdgeS001G018082F00AtanDown ^ 2)) = N3.frac (11960333157725467168825119851412269489323754672089867776871696374115622766755235255548916699280863064989417998880704539089247761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11960333157725467168825119851412269489323754672089867776871696374115622766755235255548916699280863064989417998880704539089247761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11960333157725467168825119851412269489323754672089867776871696374115622766755235255548916699280863064989417998880704539089247761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F00AtanP5 * (q11EdgeS001G018082F00AtanDown ^ 2)) = q11EdgeS001G018082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F00AtanDown ^ 2) 5 q11EdgeS001G018082F00AtanP5 q11EdgeS001G018082F00AtanP6 q11EdgeS001G018082F00AtanP5_exact hBridge19
def q11EdgeS001G018082F00AtanSeries : QI := ⟨((607341491106465054989310196317407489893355078332299020844736825292464090519118299089821481396544815600963185916032621284788260805170524264316698731361030821861 : Rat) / (5005 * 2 ^ 520)), ((607341491122089406841776058009468490426262629344410208569112973815484362495603234684690870477440869421957143864164033299884663663888007485463367553525811062811 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G018082F00AtanShifted : QI := ⟨((607341491106465054989310196317407489893355078332299020844736825292464090519118299089821481396544815600963185916032621284788260805170524264316698731361030821861 : Rat) / (5005 * 2 ^ 520)), ((607341491122089406841776058009468490426262629344410208569112973815484362495603234684690870477440869421957143864164033299884663663888007485463367553525811062811 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G018082F00AtanPositive : QI := ⟨((503113057671701930632818796363916744888932982039801589852471617900829956877397639144674932835592911974435005400335040121171830760794848016880506176589858027853837398805718673 : Rat) / (95462799072265625 * 2 ^ 520)), ((503113057671999941495900950493220586567392503996447881973509291044523182373909730964970810257222993631333074504566070816786642142230306914611069487156020799968683295125920111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G018082F00AtanValue : QI := ⟨((1688237357411 : Rat) / 1099511627776), ((1688237357413 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_cc2f31551a872f70 : q11EdgeS001G018082F00AtanSeries.lo = N3.frac (607341491106465054989310196317407489893355078332299020844736825292464090519118299089821481396544815600963185916032621284788260805170524264316698731361030821861) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_feda8f6d10d9e002 : q11EdgeS001G018082F00AtanSeries.hi = N3.frac (607341491122089406841776058009468490426262629344410208569112973815484362495603234684690870477440869421957143864164033299884663663888007485463367553525811062811) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F00AtanSeries_exact : atser q11EdgeS001G018082F00AtanRatio = q11EdgeS001G018082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G018082F00AtanRatio q11EdgeS001G018082F00AtanDown q11EdgeS001G018082F00AtanUp q11EdgeS001G018082F00AtanH0 q11EdgeS001G018082F00AtanP6 q11EdgeS001G018082F00AtanSeries
    q11EdgeS001G018082F00AtanDown_exact q11EdgeS001G018082F00AtanUp_exact q11EdgeS001G018082F00AtanH0_exact q11EdgeS001G018082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F00AtanDown = N3.frac (38887671531) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G018082F00AtanUp = N3.frac (9721917883) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G018082F00AtanH0 = N3.frac (993751978185194101469134152824023405652175512177890730284538685223920173806874956929843414123043716163360174068913413425557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cf5a2c82681f42ed
  have hBridge7 : q11EdgeS001G018082F00AtanP6 = N3.frac (11960333157725467168825119851412269489323754672089867776871696374115622766755235255548916699280863064989417998880704539089247761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7158379a7c52b54a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (38887671531 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38887671531 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G018082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (38887671531 : Int) * (993751978185194101469134152824023405652175512177890730284538685223920173806874956929843414123043716163360174068913413425557 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (38644700510947305705410373469994578244857770153135505159714854558850410903166183154677522899680530452114345986438888579373066136717767 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanH0) = N3.frac (38644700510947305705410373469994578244857770153135505159714854558850410903166183154677522899680530452114345986438888579373066136717767) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (38887671531 : Int) * (11960333157725467168825119851412269489323754672089867776871696374115622766755235255548916699280863064989417998880704539089247761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (465109507238955982334795783963427862364075283003857391420207727327372028769083015292417117704514906785498393131332163769963416823645192091 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanP6) = N3.frac (465109507238955982334795783963427862364075283003857391420207727327372028769083015292417117704514906785498393131332163769963416823645192091) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (465109507238955982334795783963427862364075283003857391420207727327372028769083015292417117704514906785498393131332163769963416823645192091 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (465109507238955982334795783963427862364075283003857391420207727327372028769083015292417117704514906785498393131332163769963416823645192091 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanP6) / (13 : Rat)) = N3.frac (465109507238955982334795783963427862364075283003857391420207727327372028769083015292417117704514906785498393131332163769963416823645192091) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((38644700510947305705410373469994578244857770153135505159714854558850410903166183154677522899680530452114345986438888579373066136717767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (465109507238955982334795783963427862364075283003857391420207727327372028769083015292417117704514906785498393131332163769963416823645192091 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (607341491106465054989310196317407489893355078332299020844736825292464090519118299089821481396544815600963185916032621284788260805170524264316698731361030821861 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanH0) - ((q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanP6) / (13 : Rat))) = N3.frac (607341491106465054989310196317407489893355078332299020844736825292464090519118299089821481396544815600963185916032621284788260805170524264316698731361030821861) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((38644700510947305705410373469994578244857770153135505159714854558850410903166183154677522899680530452114345986438888579373066136717767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (465109507238955982334795783963427862364075283003857391420207727327372028769083015292417117704514906785498393131332163769963416823645192091 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (607341491106465055347444516891403596291147831984138474865074793205434281912678249131897943548738737376124366548509099509622023516296290367188529685567828731931 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanH0) + ((q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanP6) / (13 : Rat))) = N3.frac (607341491106465055347444516891403596291147831984138474865074793205434281912678249131897943548738737376124366548509099509622023516296290367188529685567828731931) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9721917883 : Int) * 1099511627776 - (38887671531 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G018082F00AtanUp - q11EdgeS001G018082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((607341491106465055347444516891403596291147831984138474865074793205434281912678249131897943548738737376124366548509099509622023516296290367188529685567828731931 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (607341491122089406841776058009468490426262629344410208569112973815484362495603234684690870477440869421957143864164033299884663663888007485463367553525811062811 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanH0) + ((q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G018082F00AtanUp - q11EdgeS001G018082F00AtanDown)) = N3.frac (607341491122089406841776058009468490426262629344410208569112973815484362495603234684690870477440869421957143864164033299884663663888007485463367553525811062811) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G018082F00AtanSeries.lo = N3.frac (607341491106465054989310196317407489893355078332299020844736825292464090519118299089821481396544815600963185916032621284788260805170524264316698731361030821861) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc2f31551a872f70
  have hBridge52 : q11EdgeS001G018082F00AtanSeries.hi = N3.frac (607341491122089406841776058009468490426262629344410208569112973815484362495603234684690870477440869421957143864164033299884663663888007485463367553525811062811) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_feda8f6d10d9e002
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (607341491106465054989310196317407489893355078332299020844736825292464090519118299089821481396544815600963185916032621284788260805170524264316698731361030821861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (607341491106465054989310196317407489893355078332299020844736825292464090519118299089821481396544815600963185916032621284788260805170524264316698731361030821861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanH0) - ((q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanP6) / (13 : Rat))) = q11EdgeS001G018082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (607341491122089406841776058009468490426262629344410208569112973815484362495603234684690870477440869421957143864164033299884663663888007485463367553525811062811 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (607341491122089406841776058009468490426262629344410208569112973815484362495603234684690870477440869421957143864164033299884663663888007485463367553525811062811 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanH0) + ((q11EdgeS001G018082F00AtanDown * q11EdgeS001G018082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G018082F00AtanUp - q11EdgeS001G018082F00AtanDown)) = q11EdgeS001G018082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5d6999ad93525c6b : q11EdgeS001G018082F00AtanShifted.lo = N3.frac (607341491106465054989310196317407489893355078332299020844736825292464090519118299089821481396544815600963185916032621284788260805170524264316698731361030821861) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_60e649c2d3faa9eb : q11EdgeS001G018082F00AtanShifted.hi = N3.frac (607341491122089406841776058009468490426262629344410208569112973815484362495603234684690870477440869421957143864164033299884663663888007485463367553525811062811) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F00AtanShifted_exact : atanS q11EdgeS001G018082F00AtanReduced = q11EdgeS001G018082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G018082F00AtanReduced q11EdgeS001G018082F00AtanRatio q11EdgeS001G018082F00AtanIndex q11EdgeS001G018082F00AtanSeries q11EdgeS001G018082F00AtanShifted
    q11EdgeS001G018082F00AtanIndex_exact q11EdgeS001G018082F00AtanRatio_exact q11EdgeS001G018082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F00AtanSeries.lo = N3.frac (607341491106465054989310196317407489893355078332299020844736825292464090519118299089821481396544815600963185916032621284788260805170524264316698731361030821861) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc2f31551a872f70
  have hBridge5 : q11EdgeS001G018082F00AtanSeries.hi = N3.frac (607341491122089406841776058009468490426262629344410208569112973815484362495603234684690870477440869421957143864164033299884663663888007485463367553525811062811) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_feda8f6d10d9e002
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (607341491106465054989310196317407489893355078332299020844736825292464090519118299089821481396544815600963185916032621284788260805170524264316698731361030821861 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (607341491106465054989310196317407489893355078332299020844736825292464090519118299089821481396544815600963185916032621284788260805170524264316698731361030821861 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G018082F00AtanSeries.lo) = N3.frac (607341491106465054989310196317407489893355078332299020844736825292464090519118299089821481396544815600963185916032621284788260805170524264316698731361030821861) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (607341491122089406841776058009468490426262629344410208569112973815484362495603234684690870477440869421957143864164033299884663663888007485463367553525811062811 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (607341491122089406841776058009468490426262629344410208569112973815484362495603234684690870477440869421957143864164033299884663663888007485463367553525811062811 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G018082F00AtanSeries.hi) = N3.frac (607341491122089406841776058009468490426262629344410208569112973815484362495603234684690870477440869421957143864164033299884663663888007485463367553525811062811) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G018082F00AtanShifted.lo = N3.frac (607341491106465054989310196317407489893355078332299020844736825292464090519118299089821481396544815600963185916032621284788260805170524264316698731361030821861) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d6999ad93525c6b
  have hBridge17 : q11EdgeS001G018082F00AtanShifted.hi = N3.frac (607341491122089406841776058009468490426262629344410208569112973815484362495603234684690870477440869421957143864164033299884663663888007485463367553525811062811) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60e649c2d3faa9eb
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (607341491106465054989310196317407489893355078332299020844736825292464090519118299089821481396544815600963185916032621284788260805170524264316698731361030821861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (607341491106465054989310196317407489893355078332299020844736825292464090519118299089821481396544815600963185916032621284788260805170524264316698731361030821861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G018082F00AtanSeries.lo) = q11EdgeS001G018082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (607341491122089406841776058009468490426262629344410208569112973815484362495603234684690870477440869421957143864164033299884663663888007485463367553525811062811 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (607341491122089406841776058009468490426262629344410208569112973815484362495603234684690870477440869421957143864164033299884663663888007485463367553525811062811 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G018082F00AtanSeries.hi) = q11EdgeS001G018082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G018082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e412249ae64203b6 : q11EdgeS001G018082F00AtanPositive.lo = N3.frac (503113057671701930632818796363916744888932982039801589852471617900829956877397639144674932835592911974435005400335040121171830760794848016880506176589858027853837398805718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_381f4d82b1221821 : q11EdgeS001G018082F00AtanPositive.hi = N3.frac (503113057671999941495900950493220586567392503996447881973509291044523182373909730964970810257222993631333074504566070816786642142230306914611069487156020799968683295125920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F00AtanPositive_exact : atanP q11EdgeS001G018082F00AtanMagnitude = q11EdgeS001G018082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G018082F00AtanMagnitude q11EdgeS001G018082F00AtanReduced q11EdgeS001G018082F00AtanShifted q11EdgeS001G018082F00AtanPositive
    q11EdgeS001G018082F00AtanReduced_exact q11EdgeS001G018082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F00AtanMagnitude = N3.frac (14535525855896697566421) (514094385850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt7 : (1 : Int) * 514094385850000000000 < (14535525855896697566421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14021431470046697566420 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G018082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G018082F00AtanShifted.lo = N3.frac (607341491106465054989310196317407489893355078332299020844736825292464090519118299089821481396544815600963185916032621284788260805170524264316698731361030821861) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d6999ad93525c6b
  have hBridge24 : q11EdgeS001G018082F00AtanShifted.hi = N3.frac (607341491122089406841776058009468490426262629344410208569112973815484362495603234684690870477440869421957143864164033299884663663888007485463367553525811062811) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60e649c2d3faa9eb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (607341491122089406841776058009468490426262629344410208569112973815484362495603234684690870477440869421957143864164033299884663663888007485463367553525811062811 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (503113057671701930632818796363916744888932982039801589852471617900829956877397639144674932835592911974435005400335040121171830760794848016880506176589858027853837398805718673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082F00AtanShifted.hi) = N3.frac (503113057671701930632818796363916744888932982039801589852471617900829956877397639144674932835592911974435005400335040121171830760794848016880506176589858027853837398805718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (607341491106465054989310196317407489893355078332299020844736825292464090519118299089821481396544815600963185916032621284788260805170524264316698731361030821861 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (503113057671999941495900950493220586567392503996447881973509291044523182373909730964970810257222993631333074504566070816786642142230306914611069487156020799968683295125920111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082F00AtanShifted.lo) = N3.frac (503113057671999941495900950493220586567392503996447881973509291044523182373909730964970810257222993631333074504566070816786642142230306914611069487156020799968683295125920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G018082F00AtanPositive.lo = N3.frac (503113057671701930632818796363916744888932982039801589852471617900829956877397639144674932835592911974435005400335040121171830760794848016880506176589858027853837398805718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e412249ae64203b6
  have hBridge46 : q11EdgeS001G018082F00AtanPositive.hi = N3.frac (503113057671999941495900950493220586567392503996447881973509291044523182373909730964970810257222993631333074504566070816786642142230306914611069487156020799968683295125920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_381f4d82b1221821
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (503113057671701930632818796363916744888932982039801589852471617900829956877397639144674932835592911974435005400335040121171830760794848016880506176589858027853837398805718673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (503113057671701930632818796363916744888932982039801589852471617900829956877397639144674932835592911974435005400335040121171830760794848016880506176589858027853837398805718673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082F00AtanShifted.hi) = q11EdgeS001G018082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (503113057671999941495900950493220586567392503996447881973509291044523182373909730964970810257222993631333074504566070816786642142230306914611069487156020799968683295125920111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (503113057671999941495900950493220586567392503996447881973509291044523182373909730964970810257222993631333074504566070816786642142230306914611069487156020799968683295125920111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082F00AtanShifted.lo) = q11EdgeS001G018082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G018082F00AtanValue_exact : atanI q11EdgeS001G018082F00AtanArgument = q11EdgeS001G018082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G018082F00AtanArgument q11EdgeS001G018082F00AtanMagnitude q11EdgeS001G018082F00AtanPositive q11EdgeS001G018082F00AtanValue
    q11EdgeS001G018082F00AtanMagnitude_exact q11EdgeS001G018082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F00AtanArgument = N3.frac (14535525855896697566421) (514094385850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt7 : (0 : Int) * 514094385850000000000 ≤ (14535525855896697566421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14535525855896697566421 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G018082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082F00AtanPositive.lo = N3.frac (503113057671701930632818796363916744888932982039801589852471617900829956877397639144674932835592911974435005400335040121171830760794848016880506176589858027853837398805718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e412249ae64203b6
  have hBridge10 : q11EdgeS001G018082F00AtanPositive.hi = N3.frac (503113057671999941495900950493220586567392503996447881973509291044523182373909730964970810257222993631333074504566070816786642142230306914611069487156020799968683295125920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_381f4d82b1221821
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1688237357411 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (503113057671701930632818796363916744888932982039801589852471617900829956877397639144674932835592911974435005400335040121171830760794848016880506176589858027853837398805718673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 151755322933166884862618140514279560491644359760434669324150183375066462090172681576546107646728225494999238592286573637591583509808229392851694655913752568901416527748661248 rfl
  have hInt13 : (503113057671701930632818796363916744888932982039801589852471617900829956877397639144674932835592911974435005400335040121171830760794848016880506176589858027853837398805718673 : Int) * 1099511627776 < ((1688237357411 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 175911076917236916325702148138163114645241509048476116103127282571356530929935241367269228595094780635804518488882189470431063870434898451786490955782785031098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G018082F00AtanPositive.lo) = N3.frac (1688237357411) 1099511627776 := root129_rdn_cert (1688237357411 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1688237357413 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (503113057671999941495900950493220586567392503996447881973509291044523182373909730964970810257222993631333074504566070816786642142230306914611069487156020799968683295125920111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151755332245153034801684797435057868033735642828459496338450231482479356870359816431387725308700319068590250416780657626881576258839479414238558758383968447319828135344603135 rfl
  have hInt17 : (503113057671999941495900950493220586567392503996447881973509291044523182373909730964970810257222993631333074504566070816786642142230306914611069487156020799968683295125920111 : Int) * 1099511627776 ≤ (1688237357413 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 175911067605250766386635491217384807103150225980451289088827234463943636149748106512427610933122687062213506664388105481141071121403648430399626853312569152680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G018082F00AtanPositive.hi) = N3.frac (1688237357413) 1099511627776 := root129_rup_cert (1688237357413 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G018082F00AtanValue.lo = N3.frac (1688237357411) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G018082F00AtanValue.hi = N3.frac (1688237357413) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1688237357411 : Int) * 1099511627776 = (1688237357411 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G018082F00AtanPositive.lo) = q11EdgeS001G018082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1688237357413 : Int) * 1099511627776 = (1688237357413 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G018082F00AtanPositive.hi) = q11EdgeS001G018082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G018082F00 : EV := ⟨⟨((383034148545 : Rat) / 1099511627776), ((383034148549 : Rat) / 1099511627776)⟩, ⟨((2343650735791 : Rat) / 2199023255552), ((2343650735793 : Rat) / 2199023255552)⟩, ⟨((1688237357411 : Rat) / 1099511627776), ((1688237357413 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G018082F00AtU_exact : edge q11EdgeS001G018082F00U q11EdgeS001G018082Y = q11EdgeS001G018082F00 := by
  refine q11Edge082_exact q11EdgeS001G018082F00U q11EdgeS001G018082Y q11EdgeS001G018082F00LogArgument q11EdgeS001G018082F00AtanArgument q11EdgeS001G018082F00LogValue q11EdgeS001G018082F00AtanValue q11EdgeS001G018082F00
    q11EdgeS001G018082F00LogArgument_exact q11EdgeS001G018082F00AtanArgument_exact q11EdgeS001G018082F00LogValue_exact q11EdgeS001G018082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F00U = N3.frac (14535525855896697566421) (5010079633781296645000) := rfl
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
  have hInt18 : (0 : Int) * 5010079633781296645000 ≤ (14535525855896697566421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14535525855896697566421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G018082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002015926756259329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002015926756259328 rfl
  have hInt22 : (0 : Int) * 1002015926756259329 ≤ (102818877170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102818877170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G018082F00LogValue.lo = N3.frac (2343650735791) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G018082F00LogValue.hi = N3.frac (2343650735793) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2343650735791 : Int) * (2199023255552 : Int) = (2343650735791 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F00LogValue.lo) = N3.frac (2343650735791) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2343650735793 : Int) * (2199023255552 : Int) = (2343650735793 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F00LogValue.hi) = N3.frac (2343650735793) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G018082F00AtanValue.lo = N3.frac (1688237357411) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G018082F00AtanValue.hi = N3.frac (1688237357413) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2343650735791 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (144627480239 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F00LogValue.lo) - (1 : Rat)) = N3.frac (144627480239) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14535525855896697566421 : Int) * (144627480239 : Int) * (11017281626852518864255755223040000 : Int) = (2102236478487173188912912567454619 : Int) * 5010079633781296645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F00LogValue.lo) - (1 : Rat))) = N3.frac (2102236478487173188912912567454619) (11017281626852518864255755223040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8607251270978530362699808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (102818877170000000 : Int) * (1688237357411 : Int) * (8607251270978530362699808768 : Int) = (1356114605355054673491171875 : Int) * 1002015926756259329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G018082Y * q11EdgeS001G018082F00AtanValue.lo) = N3.frac (1356114605355054673491171875) (8607251270978530362699808768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8607251270978530362699808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2102236478487173188912912567454619 : Int) * 8607251270978530362699808768 + (1356114605355054673491171875 : Int) * 11017281626852518864255755223040000) * (11017281626852518864255755223040000 : Int) = (3838063173341643170981612567454619 : Int) * 11017281626852518864255755223040000 * 8607251270978530362699808768 := rfl
  have hBridge57 : ((q11EdgeS001G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F00AtanValue.lo)) = N3.frac (3838063173341643170981612567454619) (11017281626852518864255755223040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2343650735793 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (144627480241 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F00LogValue.hi) - (1 : Rat)) = N3.frac (144627480241) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14535525855896697566421 : Int) * (144627480241 : Int) * (11017281626852518864255755223040000 : Int) = (2102236478516244240624705962587461 : Int) * 5010079633781296645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F00LogValue.hi) - (1 : Rat))) = N3.frac (2102236478516244240624705962587461) (11017281626852518864255755223040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8607251270978530362699808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (102818877170000000 : Int) * (1688237357413 : Int) * (8607251270978530362699808768 : Int) = (1356114605356661218446953125 : Int) * 1002015926756259329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G018082Y * q11EdgeS001G018082F00AtanValue.hi) = N3.frac (1356114605356661218446953125) (8607251270978530362699808768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8607251270978530362699808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2102236478516244240624705962587461 : Int) * 8607251270978530362699808768 + (1356114605356661218446953125 : Int) * 11017281626852518864255755223040000) * (11017281626852518864255755223040000 : Int) = (3838063173372770600236805962587461 : Int) * 11017281626852518864255755223040000 * 8607251270978530362699808768 := rfl
  have hBridge77 : ((q11EdgeS001G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F00AtanValue.hi)) = N3.frac (3838063173372770600236805962587461) (11017281626852518864255755223040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11017281626852518864255755223040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (383034148545 : Int) * 11017281626852518864255755223040000 ≤ (3838063173341643170981612567454619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6063160833793484834343771223097344 rfl
  have hInt80 : (3838063173341643170981612567454619 : Int) * 1099511627776 < ((383034148545 : Int)+1) * 11017281626852518864255755223040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4954120793059034029911983999942655 rfl
  have hBridge81 : (rdn ((q11EdgeS001G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F00AtanValue.lo))) = N3.frac (383034148545) 1099511627776 := root129_rdn_cert (383034148545 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11017281626852518864255755223040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((383034148549 : Int)-1) * 11017281626852518864255755223040000 < (3838063173372770600236805962587461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7236286362095901425771568730996735 rfl
  have hInt84 : (3838063173372770600236805962587461 : Int) * 1099511627776 ≤ (383034148549 : Int) * 11017281626852518864255755223040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3780995264756617438484186492043264 rfl
  have hBridge85 : (rup ((q11EdgeS001G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F00AtanValue.hi))) = N3.frac (383034148549) 1099511627776 := root129_rup_cert (383034148549 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G018082F00.g.lo = N3.frac (383034148545) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (383034148545 : Int) * 1099511627776 = (383034148545 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F00AtanValue.lo))) = q11EdgeS001G018082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G018082F00.g.hi = N3.frac (383034148549) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (383034148549 : Int) * 1099511627776 = (383034148549 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F00AtanValue.hi))) = q11EdgeS001G018082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G018082F00.l.lo = N3.frac (2343650735791) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2343650735791 : Int) * 2199023255552 = (2343650735791 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F00LogValue.lo) = q11EdgeS001G018082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G018082F00.l.hi = N3.frac (2343650735793) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2343650735793 : Int) * 2199023255552 = (2343650735793 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F00LogValue.hi) = q11EdgeS001G018082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G018082F00.a.lo = N3.frac (1688237357411) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1688237357411 : Int) * 1099511627776 = (1688237357411 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G018082F00AtanValue.lo = q11EdgeS001G018082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G018082F00.a.hi = N3.frac (1688237357413) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1688237357413 : Int) * 1099511627776 = (1688237357413 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G018082F00AtanValue.hi = q11EdgeS001G018082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G018082F00_exact : edge (q11EdgeS001G018082X + frequencyEdge 0) q11EdgeS001G018082Y = q11EdgeS001G018082F00 := by
  rw [q11EdgeS001G018082F00U_exact]
  exact q11EdgeS001G018082F00AtU_exact

end Li2Lean.P0.Q11Data
end
