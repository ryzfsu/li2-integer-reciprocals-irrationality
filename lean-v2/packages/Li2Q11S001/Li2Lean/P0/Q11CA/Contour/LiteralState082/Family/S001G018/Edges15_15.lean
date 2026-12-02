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
def q11EdgeS001G018082E2U : Rat := ((2010326771443455953921 : Rat) / 5010079633781296645000)
def q11EdgeS001G018082E2LogArgument : Rat := ((4305706765544757873272610621249984075274241 : Rat) / 25100897936830131506501887017488256025000000)
def q11EdgeS001G018082E2AtanArgument : Rat := ((2010326771443455953921 : Rat) / 514094385850000000000)
theorem q11EdgeS001G018082E2U_exact : q11EdgeS001G018082X - 2 = q11EdgeS001G018082E2U := by
  have hBridge1 : q11EdgeS001G018082X = N3.frac (12030486039006049243921) (5010079633781296645000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030486039006049243921 : Int) * 1 - (2 : Int) * 5010079633781296645000) * (5010079633781296645000 : Int) = (2010326771443455953921 : Int) * 5010079633781296645000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G018082X - (2 : Rat)) = N3.frac (2010326771443455953921) (5010079633781296645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G018082E2U = N3.frac (2010326771443455953921) (5010079633781296645000) := rfl
  have hInt9 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2010326771443455953921 : Int) * 5010079633781296645000 = (2010326771443455953921 : Int) * 5010079633781296645000 := rfl
  have hBridge12 : (q11EdgeS001G018082X - (2 : Rat)) = q11EdgeS001G018082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G018082E2LogArgument_exact : q11EdgeS001G018082E2U ^ 2 + q11EdgeS001G018082Y ^ 2 = q11EdgeS001G018082E2LogArgument := by
  have hBridge1 : q11EdgeS001G018082E2U = N3.frac (2010326771443455953921) (5010079633781296645000) := rfl
  have hInt2 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2010326771443455953921 : Int) * (2010326771443455953921 : Int) * (25100897936830131506501887017488256025000000 : Int) = (4041413727982269193050110621249984075274241 : Int) * 5010079633781296645000 * 5010079633781296645000 := rfl
  have hBridge6 : (q11EdgeS001G018082E2U * q11EdgeS001G018082E2U) = N3.frac (4041413727982269193050110621249984075274241) (25100897936830131506501887017488256025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E2U ^ 2) = (q11EdgeS001G018082E2U * q11EdgeS001G018082E2U) := pow_two q11EdgeS001G018082E2U
  have hBridge8 : (q11EdgeS001G018082E2U ^ 2) = N3.frac (4041413727982269193050110621249984075274241) (25100897936830131506501887017488256025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4041413727982269193050110621249984075274241 : Int) * 1004035917473205260260075480699530241 + (10571721502499547208900000000000000 : Int) * 25100897936830131506501887017488256025000000) * (25100897936830131506501887017488256025000000 : Int) = (4305706765544757873272610621249984075274241 : Int) * 25100897936830131506501887017488256025000000 * 1004035917473205260260075480699530241 := rfl
  have hBridge21 : ((q11EdgeS001G018082E2U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = N3.frac (4305706765544757873272610621249984075274241) (25100897936830131506501887017488256025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G018082E2LogArgument = N3.frac (4305706765544757873272610621249984075274241) (25100897936830131506501887017488256025000000) := rfl
  have hInt23 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4305706765544757873272610621249984075274241 : Int) * 25100897936830131506501887017488256025000000 = (4305706765544757873272610621249984075274241 : Int) * 25100897936830131506501887017488256025000000 := rfl
  have hBridge26 : ((q11EdgeS001G018082E2U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = q11EdgeS001G018082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G018082E2AtanArgument_exact : q11EdgeS001G018082E2U / q11EdgeS001G018082Y = q11EdgeS001G018082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G018082E2U = N3.frac (2010326771443455953921) (5010079633781296645000) := rfl
  have hBridge2 : q11EdgeS001G018082Y = N3.frac (102818877170000000) (1002015926756259329) := rfl
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102818877170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2010326771443455953921 : Int) * 1002015926756259329 * (514094385850000000000 : Int) = (2010326771443455953921 : Int) * 5010079633781296645000 * (102818877170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G018082E2U / q11EdgeS001G018082Y) = N3.frac (2010326771443455953921) (514094385850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G018082E2AtanArgument = N3.frac (2010326771443455953921) (514094385850000000000) := rfl
  have hInt10 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2010326771443455953921 : Int) * 514094385850000000000 = (2010326771443455953921 : Int) * 514094385850000000000 := rfl
  have hBridge13 : (q11EdgeS001G018082E2U / q11EdgeS001G018082Y) = q11EdgeS001G018082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G018082E2LogK : Int := -2
def q11EdgeS001G018082E2LogDown : Rat := ((754423155127 : Rat) / 1099511627776)
def q11EdgeS001G018082E2LogUp : Rat := ((94302894391 : Rat) / 137438953472)
def q11EdgeS001G018082E2LogY : Rat := ((-345088472649 : Rat) / 1853934782903)
theorem q11EdgeS001G018082E2LogK_exact : logRed q11EdgeS001G018082E2LogArgument = q11EdgeS001G018082E2LogK := by
  have hBridge1 : q11EdgeS001G018082E2LogArgument = N3.frac (4305706765544757873272610621249984075274241) (25100897936830131506501887017488256025000000) := rfl
  have hInt2 : (25100897936830131506501887017488256025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9603271479838769653866476833697335128360639 : Int) * 4305706765544757873272610621249984075274241 + (1647306446413388913184363202493749735845147 : Int) * 25100897936830131506501887017488256025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G018082E2LogArgument.num = (4305706765544757873272610621249984075274241 : Int) ∧ q11EdgeS001G018082E2LogArgument.den = (25100897936830131506501887017488256025000000 : Nat) := N3.canonical hInt2 (-9603271479838769653866476833697335128360639) (1647306446413388913184363202493749735845147) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4305706765544757873272610621249984075274241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4305706765544757873272610621249984075274241 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4305706765544757873272610621249984075274241 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25100897936830131506501887017488256025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25100897936830131506501887017488256025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25100897936830131506501887017488256025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3137612242103766438312735877186032003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4305706765544757873272610621249984075274241 : Int) * 8 * (3137612242103766438312735877186032003125000 : Int) = (4305706765544757873272610621249984075274241 : Int) * 25100897936830131506501887017488256025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G018082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4305706765544757873272610621249984075274241) (3137612242103766438312735877186032003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (3137612242103766438312735877186032003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3137612242103766438312735877186032003124999 rfl
  have hInt42 : (4 : Int) * 3137612242103766438312735877186032003125000 < (4305706765544757873272610621249984075274241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366671328219207866566888355005824213322722 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G018082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G018082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G018082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4305706765544757873272610621249984075274241 : Int) - (Nat.log2 25100897936830131506501887017488256025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G018082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G018082E2LogDown_exact : rdn (q11EdgeS001G018082E2LogArgument / pow2z q11EdgeS001G018082E2LogK) = q11EdgeS001G018082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G018082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G018082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G018082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G018082E2LogArgument = N3.frac (4305706765544757873272610621249984075274241) (25100897936830131506501887017488256025000000) := rfl
  have hInt11 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6275224484207532876625471754372064006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4305706765544757873272610621249984075274241 : Int) * 4 * (6275224484207532876625471754372064006250000 : Int) = (4305706765544757873272610621249984075274241 : Int) * 25100897936830131506501887017488256025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G018082E2LogArgument / pow2z q11EdgeS001G018082E2LogK) = N3.frac (4305706765544757873272610621249984075274241) (6275224484207532876625471754372064006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6275224484207532876625471754372064006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (754423155127 : Int) * 6275224484207532876625471754372064006250000 ≤ (4305706765544757873272610621249984075274241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4204583581389198739404122156541987969168016 rfl
  have hInt19 : (4305706765544757873272610621249984075274241 : Int) * 1099511627776 < ((754423155127 : Int)+1) * 6275224484207532876625471754372064006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2070640902818334137221349597830076037081983 rfl
  have hBridge20 : (rdn (q11EdgeS001G018082E2LogArgument / pow2z q11EdgeS001G018082E2LogK)) = N3.frac (754423155127) 1099511627776 := root129_rdn_cert (754423155127 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G018082E2LogDown = N3.frac (754423155127) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (754423155127 : Int) * 1099511627776 = (754423155127 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G018082E2LogArgument / pow2z q11EdgeS001G018082E2LogK)) = q11EdgeS001G018082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G018082E2LogUp_exact : rup (q11EdgeS001G018082E2LogArgument / pow2z q11EdgeS001G018082E2LogK) = q11EdgeS001G018082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS001G018082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G018082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G018082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G018082E2LogArgument = N3.frac (4305706765544757873272610621249984075274241) (25100897936830131506501887017488256025000000) := rfl
  have hInt18 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6275224484207532876625471754372064006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4305706765544757873272610621249984075274241 : Int) * 4 * (6275224484207532876625471754372064006250000 : Int) = (4305706765544757873272610621249984075274241 : Int) * 25100897936830131506501887017488256025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G018082E2LogArgument / pow2z q11EdgeS001G018082E2LogK) = N3.frac (4305706765544757873272610621249984075274241) (6275224484207532876625471754372064006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6275224484207532876625471754372064006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((754423155128 : Int)-1) * 6275224484207532876625471754372064006250000 < (4305706765544757873272610621249984075274241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4204583581389198739404122156541987969168015 rfl
  have hInt26 : (4305706765544757873272610621249984075274241 : Int) * 1099511627776 ≤ (754423155128 : Int) * 6275224484207532876625471754372064006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2070640902818334137221349597830076037081984 rfl
  have hBridge27 : (rup (q11EdgeS001G018082E2LogArgument / pow2z q11EdgeS001G018082E2LogK)) = N3.frac (754423155128) 1099511627776 := root129_rup_cert (754423155128 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G018082E2LogUp = N3.frac (94302894391) (137438953472) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (754423155128 : Int) * 137438953472 = (94302894391 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G018082E2LogArgument / pow2z q11EdgeS001G018082E2LogK)) = q11EdgeS001G018082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G018082E2LogY_exact : logCoordinate q11EdgeS001G018082E2LogDown = q11EdgeS001G018082E2LogY := by
  have hBridge1 : q11EdgeS001G018082E2LogDown = N3.frac (754423155127) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((754423155127 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-345088472649 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G018082E2LogDown - (1 : Rat)) = N3.frac (-345088472649) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((754423155127 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1853934782903 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G018082E2LogDown + (1 : Rat)) = N3.frac (1853934782903) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-345088472649 : Int) * 1099511627776 * (1853934782903 : Int) = (-345088472649 : Int) * 1099511627776 * (1853934782903 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G018082E2LogDown - (1 : Rat)) / (q11EdgeS001G018082E2LogDown + (1 : Rat))) = N3.frac (-345088472649) (1853934782903) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G018082E2LogDown = ((q11EdgeS001G018082E2LogDown - (1 : Rat)) / (q11EdgeS001G018082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G018082E2LogDown = N3.frac (-345088472649) (1853934782903) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G018082E2LogY = N3.frac (-345088472649) (1853934782903) := rfl
  have hInt23 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-345088472649 : Int) * 1853934782903 = (-345088472649 : Int) * 1853934782903 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G018082E2LogDown = q11EdgeS001G018082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G018082E2LogH0 : Rat := ((26693154580220413246139718119041776940323480738425853027003880161861066502917070273368790282371865940286266868094632435571924 : Rat) / 26381969602570293272354850563103432174814787475828883928953371873676642112189485173037874449416046584344255306165447779382695)
def q11EdgeS001G018082E2LogH1 : Rat := ((7839330483663587601232527835951429994861382064851033593287616790240273337305146900555857479430211287 : Rat) / 23027116867406788265384049639861968965432089887486587715768377386909885024047241594065932315379918565)
def q11EdgeS001G018082E2LogH2 : Rat := ((458001744005464189701135612415885776235416196933264241267646284794975389344 : Rat) / 2233209183785168668443811992119856901004540534838667678253668126404339041095)
def q11EdgeS001G018082E2LogH3 : Rat := ((19078484627095234622089022969537375209000647946225 : Rat) / 129948268050911877968840199358863461385922421626091)
def q11EdgeS001G018082E2LogH4 : Rat := ((38879590457430507741876308 : Rat) / 340270343746501780369633491)
def q11EdgeS001G018082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082E2LogP1 : Rat := ((119086053955219621077201 : Rat) / 3437074179257593741107409)
def q11EdgeS001G018082E2LogP2 : Rat := ((14181488246625478756923475246177460927601994401 : Rat) / 11813478913719261633530927214442132853265674693281)
def q11EdgeS001G018082E2LogP3 : Rat := ((1688817474502954663649732511370203895599605406629620944639143590751601 : Rat) / 40603803341548521244432945311270125472809827906157594150066693207351618929)
def q11EdgeS001G018082E2LogP4 : Rat := ((201114608889176595795257134325637772983028431690651346397689662631933555590262936712835348801 : Rat) / 139558284044889625850812422059769508881406605378706592216778044769150818327559039964035953426544961)
def q11EdgeS001G018082E2LogP5 : Rat := ((23949945165359375709442316005400054912330342036025805505467776545829368301641971478281652249894829147261626183786001 : Rat) / 479672174592187150406451828420062403178450681378706980526424943157757129312536094055234080898473574260804641930280868716049)
def q11EdgeS001G018082E2LogP6 : Rat := ((2852104462186537925455885154942823605677812109878564169531580444204664233173291939365567924190616301749900643839661911861538023340084063201 : Rat) / 1648668845799146859755932680516034678190360944518667767437765377401891241248363618711428925424486439461363733120615217604386176737157466477231107041)
theorem q11EdgeS001G018082E2LogH6_exact : hsum (q11EdgeS001G018082E2LogY ^ 2) 6 0 = q11EdgeS001G018082E2LogH6 := by
  have hBridge1 : q11EdgeS001G018082E2LogY = N3.frac (-345088472649) (1853934782903) := rfl
  have hInt2 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345088472649 : Int) * (-345088472649 : Int) * (3437074179257593741107409 : Int) = (119086053955219621077201 : Int) * 1853934782903 * 1853934782903 := rfl
  have hBridge6 : (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogY) = N3.frac (119086053955219621077201) (3437074179257593741107409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E2LogY ^ 2) = (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogY) := pow_two q11EdgeS001G018082E2LogY
  have hBridge8 : (q11EdgeS001G018082E2LogY ^ 2) = N3.frac (119086053955219621077201) (3437074179257593741107409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G018082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G018082E2LogH5_exact : hsum (q11EdgeS001G018082E2LogY ^ 2) 5 1 = q11EdgeS001G018082E2LogH5 := by
  have hBridge1 : q11EdgeS001G018082E2LogY = N3.frac (-345088472649) (1853934782903) := rfl
  have hInt2 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345088472649 : Int) * (-345088472649 : Int) * (3437074179257593741107409 : Int) = (119086053955219621077201 : Int) * 1853934782903 * 1853934782903 := rfl
  have hBridge6 : (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogY) = N3.frac (119086053955219621077201) (3437074179257593741107409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E2LogY ^ 2) = (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogY) := pow_two q11EdgeS001G018082E2LogY
  have hBridge8 : (q11EdgeS001G018082E2LogY ^ 2) = N3.frac (119086053955219621077201) (3437074179257593741107409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119086053955219621077201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3437074179257593741107409 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G018082E2LogY ^ 2) * q11EdgeS001G018082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082E2LogY ^ 2) * q11EdgeS001G018082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082E2LogY ^ 2) * q11EdgeS001G018082E2LogH6)) = q11EdgeS001G018082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082E2LogY ^ 2) 5 0 q11EdgeS001G018082E2LogH6 q11EdgeS001G018082E2LogH5 q11EdgeS001G018082E2LogH6_exact hBridge32
theorem q11EdgeS001G018082E2LogH4_exact : hsum (q11EdgeS001G018082E2LogY ^ 2) 4 2 = q11EdgeS001G018082E2LogH4 := by
  have hBridge1 : q11EdgeS001G018082E2LogY = N3.frac (-345088472649) (1853934782903) := rfl
  have hInt2 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345088472649 : Int) * (-345088472649 : Int) * (3437074179257593741107409 : Int) = (119086053955219621077201 : Int) * 1853934782903 * 1853934782903 := rfl
  have hBridge6 : (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogY) = N3.frac (119086053955219621077201) (3437074179257593741107409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E2LogY ^ 2) = (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogY) := pow_two q11EdgeS001G018082E2LogY
  have hBridge8 : (q11EdgeS001G018082E2LogY ^ 2) = N3.frac (119086053955219621077201) (3437074179257593741107409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082E2LogH4 = N3.frac (38879590457430507741876308) (340270343746501780369633491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37807815971833531152181499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119086053955219621077201 : Int) * (1 : Int) * (37807815971833531152181499 : Int) = (119086053955219621077201 : Int) * 3437074179257593741107409 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G018082E2LogY ^ 2) * q11EdgeS001G018082E2LogH5) = N3.frac (119086053955219621077201) (37807815971833531152181499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37807815971833531152181499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (340270343746501780369633491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37807815971833531152181499 + (119086053955219621077201 : Int) * 9) * (340270343746501780369633491 : Int) = (38879590457430507741876308 : Int) * 9 * 37807815971833531152181499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082E2LogY ^ 2) * q11EdgeS001G018082E2LogH5)) = N3.frac (38879590457430507741876308) (340270343746501780369633491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (340270343746501780369633491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (340270343746501780369633491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38879590457430507741876308 : Int) * 340270343746501780369633491 = (38879590457430507741876308 : Int) * 340270343746501780369633491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082E2LogY ^ 2) * q11EdgeS001G018082E2LogH5)) = q11EdgeS001G018082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082E2LogY ^ 2) 4 1 q11EdgeS001G018082E2LogH5 q11EdgeS001G018082E2LogH4 q11EdgeS001G018082E2LogH5_exact hBridge32
theorem q11EdgeS001G018082E2LogH3_exact : hsum (q11EdgeS001G018082E2LogY ^ 2) 3 3 = q11EdgeS001G018082E2LogH3 := by
  have hBridge1 : q11EdgeS001G018082E2LogY = N3.frac (-345088472649) (1853934782903) := rfl
  have hInt2 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345088472649 : Int) * (-345088472649 : Int) * (3437074179257593741107409 : Int) = (119086053955219621077201 : Int) * 1853934782903 * 1853934782903 := rfl
  have hBridge6 : (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogY) = N3.frac (119086053955219621077201) (3437074179257593741107409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E2LogY ^ 2) = (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogY) := pow_two q11EdgeS001G018082E2LogY
  have hBridge8 : (q11EdgeS001G018082E2LogY ^ 2) = N3.frac (119086053955219621077201) (3437074179257593741107409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082E2LogH3 = N3.frac (19078484627095234622089022969537375209000647946225) (129948268050911877968840199358863461385922421626091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082E2LogH4 = N3.frac (38879590457430507741876308) (340270343746501780369633491) := rfl
  have hInt19 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (340270343746501780369633491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129948268050911877968840199358863461385922421626091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119086053955219621077201 : Int) * (38879590457430507741876308 : Int) * (129948268050911877968840199358863461385922421626091 : Int) = (514446334107823483683280203985452153868873428212 : Int) * 3437074179257593741107409 * 340270343746501780369633491 := rfl
  have hBridge23 : ((q11EdgeS001G018082E2LogY ^ 2) * q11EdgeS001G018082E2LogH4) = N3.frac (514446334107823483683280203985452153868873428212) (129948268050911877968840199358863461385922421626091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129948268050911877968840199358863461385922421626091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (129948268050911877968840199358863461385922421626091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129948268050911877968840199358863461385922421626091 + (514446334107823483683280203985452153868873428212 : Int) * 7) * (129948268050911877968840199358863461385922421626091 : Int) = (19078484627095234622089022969537375209000647946225 : Int) * 7 * 129948268050911877968840199358863461385922421626091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082E2LogY ^ 2) * q11EdgeS001G018082E2LogH4)) = N3.frac (19078484627095234622089022969537375209000647946225) (129948268050911877968840199358863461385922421626091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (129948268050911877968840199358863461385922421626091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129948268050911877968840199358863461385922421626091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19078484627095234622089022969537375209000647946225 : Int) * 129948268050911877968840199358863461385922421626091 = (19078484627095234622089022969537375209000647946225 : Int) * 129948268050911877968840199358863461385922421626091 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082E2LogY ^ 2) * q11EdgeS001G018082E2LogH4)) = q11EdgeS001G018082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082E2LogY ^ 2) 3 2 q11EdgeS001G018082E2LogH4 q11EdgeS001G018082E2LogH3 q11EdgeS001G018082E2LogH4_exact hBridge32
theorem q11EdgeS001G018082E2LogH2_exact : hsum (q11EdgeS001G018082E2LogY ^ 2) 2 4 = q11EdgeS001G018082E2LogH2 := by
  have hBridge1 : q11EdgeS001G018082E2LogY = N3.frac (-345088472649) (1853934782903) := rfl
  have hInt2 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345088472649 : Int) * (-345088472649 : Int) * (3437074179257593741107409 : Int) = (119086053955219621077201 : Int) * 1853934782903 * 1853934782903 := rfl
  have hBridge6 : (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogY) = N3.frac (119086053955219621077201) (3437074179257593741107409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E2LogY ^ 2) = (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogY) := pow_two q11EdgeS001G018082E2LogY
  have hBridge8 : (q11EdgeS001G018082E2LogY ^ 2) = N3.frac (119086053955219621077201) (3437074179257593741107409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082E2LogH2 = N3.frac (458001744005464189701135612415885776235416196933264241267646284794975389344) (2233209183785168668443811992119856901004540534838667678253668126404339041095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082E2LogH3 = N3.frac (19078484627095234622089022969537375209000647946225) (129948268050911877968840199358863461385922421626091) := rfl
  have hInt19 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (129948268050911877968840199358863461385922421626091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (446641836757033733688762398423971380200908106967733535650733625280867808219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119086053955219621077201 : Int) * (19078484627095234622089022969537375209000647946225 : Int) * (446641836757033733688762398423971380200908106967733535650733625280867808219 : Int) = (2271981449686091202474642798382879206901617993106141123382531902821516225 : Int) * 3437074179257593741107409 * 129948268050911877968840199358863461385922421626091 := rfl
  have hBridge23 : ((q11EdgeS001G018082E2LogY ^ 2) * q11EdgeS001G018082E2LogH3) = N3.frac (2271981449686091202474642798382879206901617993106141123382531902821516225) (446641836757033733688762398423971380200908106967733535650733625280867808219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (446641836757033733688762398423971380200908106967733535650733625280867808219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2233209183785168668443811992119856901004540534838667678253668126404339041095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 446641836757033733688762398423971380200908106967733535650733625280867808219 + (2271981449686091202474642798382879206901617993106141123382531902821516225 : Int) * 5) * (2233209183785168668443811992119856901004540534838667678253668126404339041095 : Int) = (458001744005464189701135612415885776235416196933264241267646284794975389344 : Int) * 5 * 446641836757033733688762398423971380200908106967733535650733625280867808219 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082E2LogY ^ 2) * q11EdgeS001G018082E2LogH3)) = N3.frac (458001744005464189701135612415885776235416196933264241267646284794975389344) (2233209183785168668443811992119856901004540534838667678253668126404339041095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2233209183785168668443811992119856901004540534838667678253668126404339041095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2233209183785168668443811992119856901004540534838667678253668126404339041095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (458001744005464189701135612415885776235416196933264241267646284794975389344 : Int) * 2233209183785168668443811992119856901004540534838667678253668126404339041095 = (458001744005464189701135612415885776235416196933264241267646284794975389344 : Int) * 2233209183785168668443811992119856901004540534838667678253668126404339041095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082E2LogY ^ 2) * q11EdgeS001G018082E2LogH3)) = q11EdgeS001G018082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082E2LogY ^ 2) 2 3 q11EdgeS001G018082E2LogH3 q11EdgeS001G018082E2LogH2 q11EdgeS001G018082E2LogH3_exact hBridge32
theorem q11EdgeS001G018082E2LogH1_exact : hsum (q11EdgeS001G018082E2LogY ^ 2) 1 5 = q11EdgeS001G018082E2LogH1 := by
  have hBridge1 : q11EdgeS001G018082E2LogY = N3.frac (-345088472649) (1853934782903) := rfl
  have hInt2 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345088472649 : Int) * (-345088472649 : Int) * (3437074179257593741107409 : Int) = (119086053955219621077201 : Int) * 1853934782903 * 1853934782903 := rfl
  have hBridge6 : (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogY) = N3.frac (119086053955219621077201) (3437074179257593741107409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E2LogY ^ 2) = (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogY) := pow_two q11EdgeS001G018082E2LogY
  have hBridge8 : (q11EdgeS001G018082E2LogY ^ 2) = N3.frac (119086053955219621077201) (3437074179257593741107409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082E2LogH1 = N3.frac (7839330483663587601232527835951429994861382064851033593287616790240273337305146900555857479430211287) (23027116867406788265384049639861968965432089887486587715768377386909885024047241594065932315379918565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082E2LogH2 = N3.frac (458001744005464189701135612415885776235416196933264241267646284794975389344) (2233209183785168668443811992119856901004540534838667678253668126404339041095) := rfl
  have hInt19 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2233209183785168668443811992119856901004540534838667678253668126404339041095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7675705622468929421794683213287322988477363295828862571922792462303295008015747198021977438459972855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119086053955219621077201 : Int) * (458001744005464189701135612415885776235416196933264241267646284794975389344 : Int) * (7675705622468929421794683213287322988477363295828862571922792462303295008015747198021977438459972855 : Int) = (54541620398219393145948207554702335461339589674057007121608109312326109763133234177960013656746144 : Int) * 3437074179257593741107409 * 2233209183785168668443811992119856901004540534838667678253668126404339041095 := rfl
  have hBridge23 : ((q11EdgeS001G018082E2LogY ^ 2) * q11EdgeS001G018082E2LogH2) = N3.frac (54541620398219393145948207554702335461339589674057007121608109312326109763133234177960013656746144) (7675705622468929421794683213287322988477363295828862571922792462303295008015747198021977438459972855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7675705622468929421794683213287322988477363295828862571922792462303295008015747198021977438459972855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23027116867406788265384049639861968965432089887486587715768377386909885024047241594065932315379918565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7675705622468929421794683213287322988477363295828862571922792462303295008015747198021977438459972855 + (54541620398219393145948207554702335461339589674057007121608109312326109763133234177960013656746144 : Int) * 3) * (23027116867406788265384049639861968965432089887486587715768377386909885024047241594065932315379918565 : Int) = (7839330483663587601232527835951429994861382064851033593287616790240273337305146900555857479430211287 : Int) * 3 * 7675705622468929421794683213287322988477363295828862571922792462303295008015747198021977438459972855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082E2LogY ^ 2) * q11EdgeS001G018082E2LogH2)) = N3.frac (7839330483663587601232527835951429994861382064851033593287616790240273337305146900555857479430211287) (23027116867406788265384049639861968965432089887486587715768377386909885024047241594065932315379918565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23027116867406788265384049639861968965432089887486587715768377386909885024047241594065932315379918565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23027116867406788265384049639861968965432089887486587715768377386909885024047241594065932315379918565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7839330483663587601232527835951429994861382064851033593287616790240273337305146900555857479430211287 : Int) * 23027116867406788265384049639861968965432089887486587715768377386909885024047241594065932315379918565 = (7839330483663587601232527835951429994861382064851033593287616790240273337305146900555857479430211287 : Int) * 23027116867406788265384049639861968965432089887486587715768377386909885024047241594065932315379918565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082E2LogY ^ 2) * q11EdgeS001G018082E2LogH2)) = q11EdgeS001G018082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082E2LogY ^ 2) 1 4 q11EdgeS001G018082E2LogH2 q11EdgeS001G018082E2LogH1 q11EdgeS001G018082E2LogH2_exact hBridge32
theorem q11EdgeS001G018082E2LogH0_exact : hsum (q11EdgeS001G018082E2LogY ^ 2) 0 6 = q11EdgeS001G018082E2LogH0 := by
  have hBridge1 : q11EdgeS001G018082E2LogY = N3.frac (-345088472649) (1853934782903) := rfl
  have hInt2 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345088472649 : Int) * (-345088472649 : Int) * (3437074179257593741107409 : Int) = (119086053955219621077201 : Int) * 1853934782903 * 1853934782903 := rfl
  have hBridge6 : (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogY) = N3.frac (119086053955219621077201) (3437074179257593741107409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E2LogY ^ 2) = (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogY) := pow_two q11EdgeS001G018082E2LogY
  have hBridge8 : (q11EdgeS001G018082E2LogY ^ 2) = N3.frac (119086053955219621077201) (3437074179257593741107409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082E2LogH0 = N3.frac (26693154580220413246139718119041776940323480738425853027003880161861066502917070273368790282371865940286266868094632435571924) (26381969602570293272354850563103432174814787475828883928953371873676642112189485173037874449416046584344255306165447779382695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082E2LogH1 = N3.frac (7839330483663587601232527835951429994861382064851033593287616790240273337305146900555857479430211287) (23027116867406788265384049639861968965432089887486587715768377386909885024047241594065932315379918565) := rfl
  have hInt19 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23027116867406788265384049639861968965432089887486587715768377386909885024047241594065932315379918565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26381969602570293272354850563103432174814787475828883928953371873676642112189485173037874449416046584344255306165447779382695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119086053955219621077201 : Int) * (7839330483663587601232527835951429994861382064851033593287616790240273337305146900555857479430211287 : Int) * (26381969602570293272354850563103432174814787475828883928953371873676642112189485173037874449416046584344255306165447779382695 : Int) = (311184977650119973784867555938344765508693262596969098050508288184424390727585100330915832955819355942011561929184656189229 : Int) * 3437074179257593741107409 * 23027116867406788265384049639861968965432089887486587715768377386909885024047241594065932315379918565 := rfl
  have hBridge23 : ((q11EdgeS001G018082E2LogY ^ 2) * q11EdgeS001G018082E2LogH1) = N3.frac (311184977650119973784867555938344765508693262596969098050508288184424390727585100330915832955819355942011561929184656189229) (26381969602570293272354850563103432174814787475828883928953371873676642112189485173037874449416046584344255306165447779382695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26381969602570293272354850563103432174814787475828883928953371873676642112189485173037874449416046584344255306165447779382695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26381969602570293272354850563103432174814787475828883928953371873676642112189485173037874449416046584344255306165447779382695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26381969602570293272354850563103432174814787475828883928953371873676642112189485173037874449416046584344255306165447779382695 + (311184977650119973784867555938344765508693262596969098050508288184424390727585100330915832955819355942011561929184656189229 : Int) * 1) * (26381969602570293272354850563103432174814787475828883928953371873676642112189485173037874449416046584344255306165447779382695 : Int) = (26693154580220413246139718119041776940323480738425853027003880161861066502917070273368790282371865940286266868094632435571924 : Int) * 1 * 26381969602570293272354850563103432174814787475828883928953371873676642112189485173037874449416046584344255306165447779382695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082E2LogY ^ 2) * q11EdgeS001G018082E2LogH1)) = N3.frac (26693154580220413246139718119041776940323480738425853027003880161861066502917070273368790282371865940286266868094632435571924) (26381969602570293272354850563103432174814787475828883928953371873676642112189485173037874449416046584344255306165447779382695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26381969602570293272354850563103432174814787475828883928953371873676642112189485173037874449416046584344255306165447779382695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26381969602570293272354850563103432174814787475828883928953371873676642112189485173037874449416046584344255306165447779382695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26693154580220413246139718119041776940323480738425853027003880161861066502917070273368790282371865940286266868094632435571924 : Int) * 26381969602570293272354850563103432174814787475828883928953371873676642112189485173037874449416046584344255306165447779382695 = (26693154580220413246139718119041776940323480738425853027003880161861066502917070273368790282371865940286266868094632435571924 : Int) * 26381969602570293272354850563103432174814787475828883928953371873676642112189485173037874449416046584344255306165447779382695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082E2LogY ^ 2) * q11EdgeS001G018082E2LogH1)) = q11EdgeS001G018082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082E2LogY ^ 2) 0 5 q11EdgeS001G018082E2LogH1 q11EdgeS001G018082E2LogH0 q11EdgeS001G018082E2LogH1_exact hBridge32
theorem q11EdgeS001G018082E2LogP0_exact : (q11EdgeS001G018082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G018082E2LogP0 := by
  have hBridge1 : q11EdgeS001G018082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G018082E2LogP1_exact : (q11EdgeS001G018082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G018082E2LogP1 := by
  have hBridge1 : q11EdgeS001G018082E2LogP1 = N3.frac (119086053955219621077201) (3437074179257593741107409) := rfl
  have hBridge2 : q11EdgeS001G018082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082E2LogY = N3.frac (-345088472649) (1853934782903) := rfl
  have hInt4 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345088472649 : Int) * (-345088472649 : Int) * (3437074179257593741107409 : Int) = (119086053955219621077201 : Int) * 1853934782903 * 1853934782903 := rfl
  have hBridge8 : (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogY) = N3.frac (119086053955219621077201) (3437074179257593741107409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082E2LogY ^ 2) = (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogY) := pow_two q11EdgeS001G018082E2LogY
  have hBridge10 : (q11EdgeS001G018082E2LogY ^ 2) = N3.frac (119086053955219621077201) (3437074179257593741107409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (119086053955219621077201 : Int) * (3437074179257593741107409 : Int) = (119086053955219621077201 : Int) * 1 * 3437074179257593741107409 := rfl
  have hBridge15 : (q11EdgeS001G018082E2LogP0 * (q11EdgeS001G018082E2LogY ^ 2)) = N3.frac (119086053955219621077201) (3437074179257593741107409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119086053955219621077201 : Int) * 3437074179257593741107409 = (119086053955219621077201 : Int) * 3437074179257593741107409 := rfl
  have hBridge19 : (q11EdgeS001G018082E2LogP0 * (q11EdgeS001G018082E2LogY ^ 2)) = q11EdgeS001G018082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082E2LogY ^ 2) 0 q11EdgeS001G018082E2LogP0 q11EdgeS001G018082E2LogP1 q11EdgeS001G018082E2LogP0_exact hBridge19
theorem q11EdgeS001G018082E2LogP2_exact : (q11EdgeS001G018082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G018082E2LogP2 := by
  have hBridge1 : q11EdgeS001G018082E2LogP2 = N3.frac (14181488246625478756923475246177460927601994401) (11813478913719261633530927214442132853265674693281) := rfl
  have hBridge2 : q11EdgeS001G018082E2LogP1 = N3.frac (119086053955219621077201) (3437074179257593741107409) := rfl
  have hBridge3 : q11EdgeS001G018082E2LogY = N3.frac (-345088472649) (1853934782903) := rfl
  have hInt4 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345088472649 : Int) * (-345088472649 : Int) * (3437074179257593741107409 : Int) = (119086053955219621077201 : Int) * 1853934782903 * 1853934782903 := rfl
  have hBridge8 : (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogY) = N3.frac (119086053955219621077201) (3437074179257593741107409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082E2LogY ^ 2) = (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogY) := pow_two q11EdgeS001G018082E2LogY
  have hBridge10 : (q11EdgeS001G018082E2LogY ^ 2) = N3.frac (119086053955219621077201) (3437074179257593741107409) := hBridge9.trans hBridge8
  have hInt11 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11813478913719261633530927214442132853265674693281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119086053955219621077201 : Int) * (119086053955219621077201 : Int) * (11813478913719261633530927214442132853265674693281 : Int) = (14181488246625478756923475246177460927601994401 : Int) * 3437074179257593741107409 * 3437074179257593741107409 := rfl
  have hBridge15 : (q11EdgeS001G018082E2LogP1 * (q11EdgeS001G018082E2LogY ^ 2)) = N3.frac (14181488246625478756923475246177460927601994401) (11813478913719261633530927214442132853265674693281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11813478913719261633530927214442132853265674693281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11813478913719261633530927214442132853265674693281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14181488246625478756923475246177460927601994401 : Int) * 11813478913719261633530927214442132853265674693281 = (14181488246625478756923475246177460927601994401 : Int) * 11813478913719261633530927214442132853265674693281 := rfl
  have hBridge19 : (q11EdgeS001G018082E2LogP1 * (q11EdgeS001G018082E2LogY ^ 2)) = q11EdgeS001G018082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082E2LogY ^ 2) 1 q11EdgeS001G018082E2LogP1 q11EdgeS001G018082E2LogP2 q11EdgeS001G018082E2LogP1_exact hBridge19
theorem q11EdgeS001G018082E2LogP3_exact : (q11EdgeS001G018082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G018082E2LogP3 := by
  have hBridge1 : q11EdgeS001G018082E2LogP3 = N3.frac (1688817474502954663649732511370203895599605406629620944639143590751601) (40603803341548521244432945311270125472809827906157594150066693207351618929) := rfl
  have hBridge2 : q11EdgeS001G018082E2LogP2 = N3.frac (14181488246625478756923475246177460927601994401) (11813478913719261633530927214442132853265674693281) := rfl
  have hBridge3 : q11EdgeS001G018082E2LogY = N3.frac (-345088472649) (1853934782903) := rfl
  have hInt4 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345088472649 : Int) * (-345088472649 : Int) * (3437074179257593741107409 : Int) = (119086053955219621077201 : Int) * 1853934782903 * 1853934782903 := rfl
  have hBridge8 : (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogY) = N3.frac (119086053955219621077201) (3437074179257593741107409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082E2LogY ^ 2) = (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogY) := pow_two q11EdgeS001G018082E2LogY
  have hBridge10 : (q11EdgeS001G018082E2LogY ^ 2) = N3.frac (119086053955219621077201) (3437074179257593741107409) := hBridge9.trans hBridge8
  have hInt11 : (11813478913719261633530927214442132853265674693281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40603803341548521244432945311270125472809827906157594150066693207351618929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14181488246625478756923475246177460927601994401 : Int) * (119086053955219621077201 : Int) * (40603803341548521244432945311270125472809827906157594150066693207351618929 : Int) = (1688817474502954663649732511370203895599605406629620944639143590751601 : Int) * 11813478913719261633530927214442132853265674693281 * 3437074179257593741107409 := rfl
  have hBridge15 : (q11EdgeS001G018082E2LogP2 * (q11EdgeS001G018082E2LogY ^ 2)) = N3.frac (1688817474502954663649732511370203895599605406629620944639143590751601) (40603803341548521244432945311270125472809827906157594150066693207351618929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40603803341548521244432945311270125472809827906157594150066693207351618929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40603803341548521244432945311270125472809827906157594150066693207351618929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1688817474502954663649732511370203895599605406629620944639143590751601 : Int) * 40603803341548521244432945311270125472809827906157594150066693207351618929 = (1688817474502954663649732511370203895599605406629620944639143590751601 : Int) * 40603803341548521244432945311270125472809827906157594150066693207351618929 := rfl
  have hBridge19 : (q11EdgeS001G018082E2LogP2 * (q11EdgeS001G018082E2LogY ^ 2)) = q11EdgeS001G018082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082E2LogY ^ 2) 2 q11EdgeS001G018082E2LogP2 q11EdgeS001G018082E2LogP3 q11EdgeS001G018082E2LogP2_exact hBridge19
theorem q11EdgeS001G018082E2LogP4_exact : (q11EdgeS001G018082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G018082E2LogP4 := by
  have hBridge1 : q11EdgeS001G018082E2LogP4 = N3.frac (201114608889176595795257134325637772983028431690651346397689662631933555590262936712835348801) (139558284044889625850812422059769508881406605378706592216778044769150818327559039964035953426544961) := rfl
  have hBridge2 : q11EdgeS001G018082E2LogP3 = N3.frac (1688817474502954663649732511370203895599605406629620944639143590751601) (40603803341548521244432945311270125472809827906157594150066693207351618929) := rfl
  have hBridge3 : q11EdgeS001G018082E2LogY = N3.frac (-345088472649) (1853934782903) := rfl
  have hInt4 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345088472649 : Int) * (-345088472649 : Int) * (3437074179257593741107409 : Int) = (119086053955219621077201 : Int) * 1853934782903 * 1853934782903 := rfl
  have hBridge8 : (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogY) = N3.frac (119086053955219621077201) (3437074179257593741107409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082E2LogY ^ 2) = (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogY) := pow_two q11EdgeS001G018082E2LogY
  have hBridge10 : (q11EdgeS001G018082E2LogY ^ 2) = N3.frac (119086053955219621077201) (3437074179257593741107409) := hBridge9.trans hBridge8
  have hInt11 : (40603803341548521244432945311270125472809827906157594150066693207351618929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139558284044889625850812422059769508881406605378706592216778044769150818327559039964035953426544961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1688817474502954663649732511370203895599605406629620944639143590751601 : Int) * (119086053955219621077201 : Int) * (139558284044889625850812422059769508881406605378706592216778044769150818327559039964035953426544961 : Int) = (201114608889176595795257134325637772983028431690651346397689662631933555590262936712835348801 : Int) * 40603803341548521244432945311270125472809827906157594150066693207351618929 * 3437074179257593741107409 := rfl
  have hBridge15 : (q11EdgeS001G018082E2LogP3 * (q11EdgeS001G018082E2LogY ^ 2)) = N3.frac (201114608889176595795257134325637772983028431690651346397689662631933555590262936712835348801) (139558284044889625850812422059769508881406605378706592216778044769150818327559039964035953426544961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (139558284044889625850812422059769508881406605378706592216778044769150818327559039964035953426544961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139558284044889625850812422059769508881406605378706592216778044769150818327559039964035953426544961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (201114608889176595795257134325637772983028431690651346397689662631933555590262936712835348801 : Int) * 139558284044889625850812422059769508881406605378706592216778044769150818327559039964035953426544961 = (201114608889176595795257134325637772983028431690651346397689662631933555590262936712835348801 : Int) * 139558284044889625850812422059769508881406605378706592216778044769150818327559039964035953426544961 := rfl
  have hBridge19 : (q11EdgeS001G018082E2LogP3 * (q11EdgeS001G018082E2LogY ^ 2)) = q11EdgeS001G018082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082E2LogY ^ 2) 3 q11EdgeS001G018082E2LogP3 q11EdgeS001G018082E2LogP4 q11EdgeS001G018082E2LogP3_exact hBridge19
theorem q11EdgeS001G018082E2LogP5_exact : (q11EdgeS001G018082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G018082E2LogP5 := by
  have hBridge1 : q11EdgeS001G018082E2LogP5 = N3.frac (23949945165359375709442316005400054912330342036025805505467776545829368301641971478281652249894829147261626183786001) (479672174592187150406451828420062403178450681378706980526424943157757129312536094055234080898473574260804641930280868716049) := rfl
  have hBridge2 : q11EdgeS001G018082E2LogP4 = N3.frac (201114608889176595795257134325637772983028431690651346397689662631933555590262936712835348801) (139558284044889625850812422059769508881406605378706592216778044769150818327559039964035953426544961) := rfl
  have hBridge3 : q11EdgeS001G018082E2LogY = N3.frac (-345088472649) (1853934782903) := rfl
  have hInt4 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345088472649 : Int) * (-345088472649 : Int) * (3437074179257593741107409 : Int) = (119086053955219621077201 : Int) * 1853934782903 * 1853934782903 := rfl
  have hBridge8 : (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogY) = N3.frac (119086053955219621077201) (3437074179257593741107409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082E2LogY ^ 2) = (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogY) := pow_two q11EdgeS001G018082E2LogY
  have hBridge10 : (q11EdgeS001G018082E2LogY ^ 2) = N3.frac (119086053955219621077201) (3437074179257593741107409) := hBridge9.trans hBridge8
  have hInt11 : (139558284044889625850812422059769508881406605378706592216778044769150818327559039964035953426544961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (479672174592187150406451828420062403178450681378706980526424943157757129312536094055234080898473574260804641930280868716049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (201114608889176595795257134325637772983028431690651346397689662631933555590262936712835348801 : Int) * (119086053955219621077201 : Int) * (479672174592187150406451828420062403178450681378706980526424943157757129312536094055234080898473574260804641930280868716049 : Int) = (23949945165359375709442316005400054912330342036025805505467776545829368301641971478281652249894829147261626183786001 : Int) * 139558284044889625850812422059769508881406605378706592216778044769150818327559039964035953426544961 * 3437074179257593741107409 := rfl
  have hBridge15 : (q11EdgeS001G018082E2LogP4 * (q11EdgeS001G018082E2LogY ^ 2)) = N3.frac (23949945165359375709442316005400054912330342036025805505467776545829368301641971478281652249894829147261626183786001) (479672174592187150406451828420062403178450681378706980526424943157757129312536094055234080898473574260804641930280868716049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (479672174592187150406451828420062403178450681378706980526424943157757129312536094055234080898473574260804641930280868716049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (479672174592187150406451828420062403178450681378706980526424943157757129312536094055234080898473574260804641930280868716049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23949945165359375709442316005400054912330342036025805505467776545829368301641971478281652249894829147261626183786001 : Int) * 479672174592187150406451828420062403178450681378706980526424943157757129312536094055234080898473574260804641930280868716049 = (23949945165359375709442316005400054912330342036025805505467776545829368301641971478281652249894829147261626183786001 : Int) * 479672174592187150406451828420062403178450681378706980526424943157757129312536094055234080898473574260804641930280868716049 := rfl
  have hBridge19 : (q11EdgeS001G018082E2LogP4 * (q11EdgeS001G018082E2LogY ^ 2)) = q11EdgeS001G018082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082E2LogY ^ 2) 4 q11EdgeS001G018082E2LogP4 q11EdgeS001G018082E2LogP5 q11EdgeS001G018082E2LogP4_exact hBridge19
theorem q11EdgeS001G018082E2LogP6_exact : (q11EdgeS001G018082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G018082E2LogP6 := by
  have hBridge1 : q11EdgeS001G018082E2LogP6 = N3.frac (2852104462186537925455885154942823605677812109878564169531580444204664233173291939365567924190616301749900643839661911861538023340084063201) (1648668845799146859755932680516034678190360944518667767437765377401891241248363618711428925424486439461363733120615217604386176737157466477231107041) := rfl
  have hBridge2 : q11EdgeS001G018082E2LogP5 = N3.frac (23949945165359375709442316005400054912330342036025805505467776545829368301641971478281652249894829147261626183786001) (479672174592187150406451828420062403178450681378706980526424943157757129312536094055234080898473574260804641930280868716049) := rfl
  have hBridge3 : q11EdgeS001G018082E2LogY = N3.frac (-345088472649) (1853934782903) := rfl
  have hInt4 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345088472649 : Int) * (-345088472649 : Int) * (3437074179257593741107409 : Int) = (119086053955219621077201 : Int) * 1853934782903 * 1853934782903 := rfl
  have hBridge8 : (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogY) = N3.frac (119086053955219621077201) (3437074179257593741107409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082E2LogY ^ 2) = (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogY) := pow_two q11EdgeS001G018082E2LogY
  have hBridge10 : (q11EdgeS001G018082E2LogY ^ 2) = N3.frac (119086053955219621077201) (3437074179257593741107409) := hBridge9.trans hBridge8
  have hInt11 : (479672174592187150406451828420062403178450681378706980526424943157757129312536094055234080898473574260804641930280868716049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1648668845799146859755932680516034678190360944518667767437765377401891241248363618711428925424486439461363733120615217604386176737157466477231107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23949945165359375709442316005400054912330342036025805505467776545829368301641971478281652249894829147261626183786001 : Int) * (119086053955219621077201 : Int) * (1648668845799146859755932680516034678190360944518667767437765377401891241248363618711428925424486439461363733120615217604386176737157466477231107041 : Int) = (2852104462186537925455885154942823605677812109878564169531580444204664233173291939365567924190616301749900643839661911861538023340084063201 : Int) * 479672174592187150406451828420062403178450681378706980526424943157757129312536094055234080898473574260804641930280868716049 * 3437074179257593741107409 := rfl
  have hBridge15 : (q11EdgeS001G018082E2LogP5 * (q11EdgeS001G018082E2LogY ^ 2)) = N3.frac (2852104462186537925455885154942823605677812109878564169531580444204664233173291939365567924190616301749900643839661911861538023340084063201) (1648668845799146859755932680516034678190360944518667767437765377401891241248363618711428925424486439461363733120615217604386176737157466477231107041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1648668845799146859755932680516034678190360944518667767437765377401891241248363618711428925424486439461363733120615217604386176737157466477231107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1648668845799146859755932680516034678190360944518667767437765377401891241248363618711428925424486439461363733120615217604386176737157466477231107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2852104462186537925455885154942823605677812109878564169531580444204664233173291939365567924190616301749900643839661911861538023340084063201 : Int) * 1648668845799146859755932680516034678190360944518667767437765377401891241248363618711428925424486439461363733120615217604386176737157466477231107041 = (2852104462186537925455885154942823605677812109878564169531580444204664233173291939365567924190616301749900643839661911861538023340084063201 : Int) * 1648668845799146859755932680516034678190360944518667767437765377401891241248363618711428925424486439461363733120615217604386176737157466477231107041 := rfl
  have hBridge19 : (q11EdgeS001G018082E2LogP5 * (q11EdgeS001G018082E2LogY ^ 2)) = q11EdgeS001G018082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082E2LogY ^ 2) 5 q11EdgeS001G018082E2LogP5 q11EdgeS001G018082E2LogP6 q11EdgeS001G018082E2LogP5_exact hBridge19
def q11EdgeS001G018082E2LogPositive : QI := ⟨((-1938397573365 : Rat) / 1099511627776), ((-242299696487 : Rat) / 137438953472)⟩
theorem q11EdgeS001G018082E2LogPositive_exact : logPos q11EdgeS001G018082E2LogArgument q11EdgeS001G018082E2LogK = q11EdgeS001G018082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G018082E2LogArgument q11EdgeS001G018082E2LogK q11EdgeS001G018082E2LogDown q11EdgeS001G018082E2LogUp q11EdgeS001G018082E2LogY q11EdgeS001G018082E2LogH0 q11EdgeS001G018082E2LogP6 q11EdgeS001G018082E2LogPositive
    q11EdgeS001G018082E2LogDown_exact q11EdgeS001G018082E2LogUp_exact q11EdgeS001G018082E2LogY_exact q11EdgeS001G018082E2LogH0_exact q11EdgeS001G018082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082E2LogDown = N3.frac (754423155127) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G018082E2LogUp = N3.frac (94302894391) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G018082E2LogY = N3.frac (-345088472649) (1853934782903) := rfl
  have hBridge7 : q11EdgeS001G018082E2LogH0 = N3.frac (26693154580220413246139718119041776940323480738425853027003880161861066502917070273368790282371865940286266868094632435571924) (26381969602570293272354850563103432174814787475828883928953371873676642112189485173037874449416046584344255306165447779382695) := rfl
  have hBridge8 : q11EdgeS001G018082E2LogP6 = N3.frac (2852104462186537925455885154942823605677812109878564169531580444204664233173291939365567924190616301749900643839661911861538023340084063201) (1648668845799146859755932680516034678190360944518667767437765377401891241248363618711428925424486439461363733120615217604386176737157466477231107041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (754423155127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754423155126 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G018082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1853934782903 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1853934782902 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-345088472649 : Int) * 1 < (0 : Int) * 1853934782903 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345088472648 rfl
  have hBridge16 : q11EdgeS001G018082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G018082E2LogY) = N3.frac (345088472649) (1853934782903) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-345088472649) (1853934782903))
  have hInt18 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26381969602570293272354850563103432174814787475828883928953371873676642112189485173037874449416046584344255306165447779382695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48910451087694701848680231330286168830949438163234905286800955160634531834684040564275309156374708979470801639651045226269640094180063585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-345088472649 : Int) * (26693154580220413246139718119041776940323480738425853027003880161861066502917070273368790282371865940286266868094632435571924 : Int) * (48910451087694701848680231330286168830949438163234905286800955160634531834684040564275309156374708979470801639651045226269640094180063585 : Int) = (-9211499944271921152881963420955517967759178388014748305623722357653266340829867483746636738448500646381572071340789455986570149946306676 : Int) * 1853934782903 * 26381969602570293272354850563103432174814787475828883928953371873676642112189485173037874449416046584344255306165447779382695 := rfl
  have hBridge22 : (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogH0) = N3.frac (-9211499944271921152881963420955517967759178388014748305623722357653266340829867483746636738448500646381572071340789455986570149946306676) (48910451087694701848680231330286168830949438163234905286800955160634531834684040564275309156374708979470801639651045226269640094180063585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48910451087694701848680231330286168830949438163234905286800955160634531834684040564275309156374708979470801639651045226269640094180063585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48910451087694701848680231330286168830949438163234905286800955160634531834684040564275309156374708979470801639651045226269640094180063585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9211499944271921152881963420955517967759178388014748305623722357653266340829867483746636738448500646381572071340789455986570149946306676 : Int) * (48910451087694701848680231330286168830949438163234905286800955160634531834684040564275309156374708979470801639651045226269640094180063585 : Int) = (-18422999888543842305763926841911035935518356776029496611247444715306532681659734967493273476897001292763144142681578911973140299892613352 : Int) * 1 * 48910451087694701848680231330286168830949438163234905286800955160634531834684040564275309156374708979470801639651045226269640094180063585 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogH0)) = N3.frac (-18422999888543842305763926841911035935518356776029496611247444715306532681659734967493273476897001292763144142681578911973140299892613352) (48910451087694701848680231330286168830949438163234905286800955160634531834684040564275309156374708979470801639651045226269640094180063585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1648668845799146859755932680516034678190360944518667767437765377401891241248363618711428925424486439461363733120615217604386176737157466477231107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3056524518715580916984229241618777609121266286583426355255517247517025100525402204159776453461759844263070824819285404163185790309776216506790952624614689720023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (345088472649 : Int) * (2852104462186537925455885154942823605677812109878564169531580444204664233173291939365567924190616301749900643839661911861538023340084063201 : Int) * (3056524518715580916984229241618777609121266286583426355255517247517025100525402204159776453461759844263070824819285404163185790309776216506790952624614689720023 : Int) = (984228372691349947624684425147571711006779225385989874128790197261664543787650113895046953019405199108874119170130660012837412842468122869299075889449 : Int) * 1853934782903 * 1648668845799146859755932680516034678190360944518667767437765377401891241248363618711428925424486439461363733120615217604386176737157466477231107041 := rfl
  have hBridge32 : ((-q11EdgeS001G018082E2LogY) * q11EdgeS001G018082E2LogP6) = N3.frac (984228372691349947624684425147571711006779225385989874128790197261664543787650113895046953019405199108874119170130660012837412842468122869299075889449) (3056524518715580916984229241618777609121266286583426355255517247517025100525402204159776453461759844263070824819285404163185790309776216506790952624614689720023) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1853934782903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-345088472649 : Int) * (-345088472649 : Int) * (3437074179257593741107409 : Int) = (119086053955219621077201 : Int) * 1853934782903 * 1853934782903 := rfl
  have hBridge37 : (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogY) = N3.frac (119086053955219621077201) (3437074179257593741107409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G018082E2LogY ^ 2) = (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogY) := pow_two q11EdgeS001G018082E2LogY
  have hBridge39 : (q11EdgeS001G018082E2LogY ^ 2) = N3.frac (119086053955219621077201) (3437074179257593741107409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3437074179257593741107409 - (119086053955219621077201 : Int) * 1) * (3437074179257593741107409 : Int) = (3317988125302374120030208 : Int) * 1 * 3437074179257593741107409 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G018082E2LogY ^ 2)) = N3.frac (3317988125302374120030208) (3437074179257593741107409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3056524518715580916984229241618777609121266286583426355255517247517025100525402204159776453461759844263070824819285404163185790309776216506790952624614689720023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3437074179257593741107409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2950623562039156526677432176050120012657672915954368673531875998710138737148656694143650821688804327008497494209309929544299995705770812130263550200425664741376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3317988125302374120030208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (984228372691349947624684425147571711006779225385989874128790197261664543787650113895046953019405199108874119170130660012837412842468122869299075889449 : Int) * 3437074179257593741107409 * (2950623562039156526677432176050120012657672915954368673531875998710138737148656694143650821688804327008497494209309929544299995705770812130263550200425664741376 : Int) = (984228372691349947624684425147571711006779225385989874128790197261664543787650113895046953019405199108874119170130660012837412842468122869299075889449 : Int) * 3056524518715580916984229241618777609121266286583426355255517247517025100525402204159776453461759844263070824819285404163185790309776216506790952624614689720023 * (3317988125302374120030208 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G018082E2LogY) * q11EdgeS001G018082E2LogP6) / ((1 : Rat) - (q11EdgeS001G018082E2LogY ^ 2))) = N3.frac (984228372691349947624684425147571711006779225385989874128790197261664543787650113895046953019405199108874119170130660012837412842468122869299075889449) (2950623562039156526677432176050120012657672915954368673531875998710138737148656694143650821688804327008497494209309929544299995705770812130263550200425664741376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2950623562039156526677432176050120012657672915954368673531875998710138737148656694143650821688804327008497494209309929544299995705770812130263550200425664741376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1475311781019578263338716088025060006328836457977184336765937999355069368574328347071825410844402163504248747104654964772149997852885406065131775100212832370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (984228372691349947624684425147571711006779225385989874128790197261664543787650113895046953019405199108874119170130660012837412842468122869299075889449 : Int) * (1475311781019578263338716088025060006328836457977184336765937999355069368574328347071825410844402163504248747104654964772149997852885406065131775100212832370688 : Int) = (984228372691349947624684425147571711006779225385989874128790197261664543787650113895046953019405199108874119170130660012837412842468122869299075889449 : Int) * 1 * 2950623562039156526677432176050120012657672915954368673531875998710138737148656694143650821688804327008497494209309929544299995705770812130263550200425664741376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G018082E2LogY) * q11EdgeS001G018082E2LogP6) / ((1 : Rat) - (q11EdgeS001G018082E2LogY ^ 2)))) = N3.frac (984228372691349947624684425147571711006779225385989874128790197261664543787650113895046953019405199108874119170130660012837412842468122869299075889449) (1475311781019578263338716088025060006328836457977184336765937999355069368574328347071825410844402163504248747104654964772149997852885406065131775100212832370688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G018082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G018082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G018082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G018082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((94302894391 : Int) * 1099511627776 - (754423155127 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G018082E2LogUp - q11EdgeS001G018082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (754423155127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (754423155127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (754423155127 : Int) = (1 : Int) * 1099511627776 * (754423155127 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G018082E2LogUp - q11EdgeS001G018082E2LogDown) / q11EdgeS001G018082E2LogDown) = N3.frac (1) (754423155127) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (48910451087694701848680231330286168830949438163234905286800955160634531834684040564275309156374708979470801639651045226269640094180063585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1475311781019578263338716088025060006328836457977184336765937999355069368574328347071825410844402163504248747104654964772149997852885406065131775100212832370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (81142147956076804483629384841378300348086005188745138522126589964528815271588059088950397596442118992733681090756023062468249881908697333582247630511705780387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-18422999888543842305763926841911035935518356776029496611247444715306532681659734967493273476897001292763144142681578911973140299892613352 : Int) * 1475311781019578263338716088025060006328836457977184336765937999355069368574328347071825410844402163504248747104654964772149997852885406065131775100212832370688 - (984228372691349947624684425147571711006779225385989874128790197261664543787650113895046953019405199108874119170130660012837412842468122869299075889449 : Int) * 48910451087694701848680231330286168830949438163234905286800955160634531834684040564275309156374708979470801639651045226269640094180063585) * (81142147956076804483629384841378300348086005188745138522126589964528815271588059088950397596442118992733681090756023062468249881908697333582247630511705780387840 : Int) = (-30563647485450275844030443466401063500835403512228028822921871904753615051563265944629768590826730708513220253392580144259979178697653093706694097306652325988303 : Int) * 48910451087694701848680231330286168830949438163234905286800955160634531834684040564275309156374708979470801639651045226269640094180063585 * 1475311781019578263338716088025060006328836457977184336765937999355069368574328347071825410844402163504248747104654964772149997852885406065131775100212832370688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082E2LogY) * q11EdgeS001G018082E2LogP6) / ((1 : Rat) - (q11EdgeS001G018082E2LogY ^ 2))))) = N3.frac (-30563647485450275844030443466401063500835403512228028822921871904753615051563265944629768590826730708513220253392580144259979178697653093706694097306652325988303) (81142147956076804483629384841378300348086005188745138522126589964528815271588059088950397596442118992733681090756023062468249881908697333582247630511705780387840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G018082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (81142147956076804483629384841378300348086005188745138522126589964528815271588059088950397596442118992733681090756023062468249881908697333582247630511705780387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7738318248374634216654718860757665667351341742395891048634203907444840933951192768950500259060108088754051312518694216009926784697408421858048213053865984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-30563647485450275844030443466401063500835403512228028822921871904753615051563265944629768590826730708513220253392580144259979178697653093706694097306652325988303 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 81142147956076804483629384841378300348086005188745138522126589964528815271588059088950397596442118992733681090756023062468249881908697333582247630511705780387840) * (7738318248374634216654718860757665667351341742395891048634203907444840933951192768950500259060108088754051312518694216009926784697408421858048213053865984000000000000000000000 : Int) = (-13642363514529743949386758529871977531534024407989126242879829305691089728751589081443893623363951823098813530175588050447146970327396630101339107643550909705821329719819683999 : Int) * 81142147956076804483629384841378300348086005188745138522126589964528815271588059088950397596442118992733681090756023062468249881908697333582247630511705780387840 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082E2LogY) * q11EdgeS001G018082E2LogP6) / ((1 : Rat) - (q11EdgeS001G018082E2LogY ^ 2))))) + ((q11EdgeS001G018082E2LogK : Rat) * L2.hi)) = N3.frac (-13642363514529743949386758529871977531534024407989126242879829305691089728751589081443893623363951823098813530175588050447146970327396630101339107643550909705821329719819683999) (7738318248374634216654718860757665667351341742395891048634203907444840933951192768950500259060108088754051312518694216009926784697408421858048213053865984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (48910451087694701848680231330286168830949438163234905286800955160634531834684040564275309156374708979470801639651045226269640094180063585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1475311781019578263338716088025060006328836457977184336765937999355069368574328347071825410844402163504248747104654964772149997852885406065131775100212832370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (81142147956076804483629384841378300348086005188745138522126589964528815271588059088950397596442118992733681090756023062468249881908697333582247630511705780387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-18422999888543842305763926841911035935518356776029496611247444715306532681659734967493273476897001292763144142681578911973140299892613352 : Int) * 1475311781019578263338716088025060006328836457977184336765937999355069368574328347071825410844402163504248747104654964772149997852885406065131775100212832370688 + (984228372691349947624684425147571711006779225385989874128790197261664543787650113895046953019405199108874119170130660012837412842468122869299075889449 : Int) * 48910451087694701848680231330286168830949438163234905286800955160634531834684040564275309156374708979470801639651045226269640094180063585) * (81142147956076804483629384841378300348086005188745138522126589964528815271588059088950397596442118992733681090756023062468249881908697333582247630511705780387840 : Int) = (-30563647377185154847981949227685776734602515301482314030462985750586693352780166127988256062371565876378648351416427035545606577285537681035200581683753978148913 : Int) * 48910451087694701848680231330286168830949438163234905286800955160634531834684040564275309156374708979470801639651045226269640094180063585 * 1475311781019578263338716088025060006328836457977184336765937999355069368574328347071825410844402163504248747104654964772149997852885406065131775100212832370688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082E2LogY) * q11EdgeS001G018082E2LogP6) / ((1 : Rat) - (q11EdgeS001G018082E2LogY ^ 2))))) = N3.frac (-30563647377185154847981949227685776734602515301482314030462985750586693352780166127988256062371565876378648351416427035545606577285537681035200581683753978148913) (81142147956076804483629384841378300348086005188745138522126589964528815271588059088950397596442118992733681090756023062468249881908697333582247630511705780387840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (81142147956076804483629384841378300348086005188745138522126589964528815271588059088950397596442118992733681090756023062468249881908697333582247630511705780387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (754423155127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (81142147956076804483629384841378300348086005188745138522126589964528815271588059088950397596442118992733681090756023062468249881908697333582247630511705780387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-30563647377185154847981949227685776734602515301482314030462985750586693352780166127988256062371565876378648351416427035545606577285537681035200581683753978148913 : Int) * 754423155127 + (1 : Int) * 81142147956076804483629384841378300348086005188745138522126589964528815271588059088950397596442118992733681090756023062468249881908697333582247630511705780387840) * (81142147956076804483629384841378300348086005188745138522126589964528815271588059088950397596442118992733681090756023062468249881908697333582247630511705780387840 : Int) = (-30563647377077599628600569964979829939427964942723882087018163617967189940107404404679077780020615558929985964222394585789853916242826628602717390370972913874993 : Int) * 81142147956076804483629384841378300348086005188745138522126589964528815271588059088950397596442118992733681090756023062468249881908697333582247630511705780387840 * 754423155127 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082E2LogY) * q11EdgeS001G018082E2LogP6) / ((1 : Rat) - (q11EdgeS001G018082E2LogY ^ 2))))) + ((q11EdgeS001G018082E2LogUp - q11EdgeS001G018082E2LogDown) / q11EdgeS001G018082E2LogDown)) = N3.frac (-30563647377077599628600569964979829939427964942723882087018163617967189940107404404679077780020615558929985964222394585789853916242826628602717390370972913874993) (81142147956076804483629384841378300348086005188745138522126589964528815271588059088950397596442118992733681090756023062468249881908697333582247630511705780387840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G018082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (81142147956076804483629384841378300348086005188745138522126589964528815271588059088950397596442118992733681090756023062468249881908697333582247630511705780387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7738318248374634216654718860757665667351341742395891048634203907444840933951192768950500259060108088754051312518694216009926784697408421858048213053865984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-30563647377077599628600569964979829939427964942723882087018163617967189940107404404679077780020615558929985964222394585789853916242826628602717390370972913874993 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 81142147956076804483629384841378300348086005188745138522126589964528815271588059088950397596442118992733681090756023062468249881908697333582247630511705780387840) * (7738318248374634216654718860757665667351341742395891048634203907444840933951192768950500259060108088754051312518694216009926784697408421858048213053865984000000000000000000000 : Int) = (-13642363504194520158684686596379947657650329059327045159906360496833752216878332901645791393163251895982311237126436649265392607778917691881418643442625387208598954302012733281 : Int) * 81142147956076804483629384841378300348086005188745138522126589964528815271588059088950397596442118992733681090756023062468249881908697333582247630511705780387840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082E2LogY) * q11EdgeS001G018082E2LogP6) / ((1 : Rat) - (q11EdgeS001G018082E2LogY ^ 2))))) + ((q11EdgeS001G018082E2LogUp - q11EdgeS001G018082E2LogDown) / q11EdgeS001G018082E2LogDown)) + ((q11EdgeS001G018082E2LogK : Rat) * L2.lo)) = N3.frac (-13642363504194520158684686596379947657650329059327045159906360496833752216878332901645791393163251895982311237126436649265392607778917691881418643442625387208598954302012733281) (7738318248374634216654718860757665667351341742395891048634203907444840933951192768950500259060108088754051312518694216009926784697408421858048213053865984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7738318248374634216654718860757665667351341742395891048634203907444840933951192768950500259060108088754051312518694216009926784697408421858048213053865984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1938397573365 : Int) * 7738318248374634216654718860757665667351341742395891048634203907444840933951192768950500259060108088754051312518694216009926784697408421858048213053865984000000000000000000000 ≤ (-13642363514529743949386758529871977531534024407989126242879829305691089728751589081443893623363951823098813530175588050447146970327396630101339107643550909705821329719819683999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2977324024282879609165718330740593180787215602705801872242755680478285395940705724632041020041849441276402066946242208990660322854558596260395098144708616740253237053568843776 rfl
  have hInt115 : (-13642363514529743949386758529871977531534024407989126242879829305691089728751589081443893623363951823098813530175588050447146970327396630101339107643550909705821329719819683999 : Int) * 1099511627776 < ((-1938397573365 : Int)+1) * 7738318248374634216654718860757665667351341742395891048634203907444840933951192768950500259060108088754051312518694216009926784697408421858048213053865984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4760994224091754607489000530017072486564126139690089176391448226966555538010487044318459239018258647477649245572452007019266461842849825597653114909157367259746762946431156223 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082E2LogY) * q11EdgeS001G018082E2LogP6) / ((1 : Rat) - (q11EdgeS001G018082E2LogY ^ 2))))) + ((q11EdgeS001G018082E2LogK : Rat) * L2.hi))) = N3.frac (-1938397573365) 1099511627776 := root129_rdn_cert (-1938397573365 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7738318248374634216654718860757665667351341742395891048634203907444840933951192768950500259060108088754051312518694216009926784697408421858048213053865984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1938397571896 : Int)-1) * 7738318248374634216654718860757665667351341742395891048634203907444840933951192768950500259060108088754051312518694216009926784697408421858048213053865984000000000000000000000 < (-13642363504194520158684686596379947657650329059327045159906360496833752216878332901645791393163251895982311237126436649265392607778917691881418643442625387208598954302012733281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6824868954396095009703809294769257222542173073393350725126393792641423606852431068925104758193173372438102778325082303485469462095884771458774701733726539022541717128760786943 rfl
  have hInt119 : (-13642363504194520158684686596379947657650329059327045159906360496833752216878332901645791393163251895982311237126436649265392607778917691881418643442625387208598954302012733281 : Int) * 1099511627776 ≤ (-1938397571896 : Int) * 7738318248374634216654718860757665667351341742395891048634203907444840933951192768950500259060108088754051312518694216009926784697408421858048213053865984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 913449293978539206950909565988408444809168669002540323507810114803417327098761700025395500866934716315948534193611912524457322601523650399273511320139444977458282871239213056 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082E2LogY) * q11EdgeS001G018082E2LogP6) / ((1 : Rat) - (q11EdgeS001G018082E2LogY ^ 2))))) + ((q11EdgeS001G018082E2LogUp - q11EdgeS001G018082E2LogDown) / q11EdgeS001G018082E2LogDown)) + ((q11EdgeS001G018082E2LogK : Rat) * L2.lo))) = N3.frac (-1938397571896) 1099511627776 := root129_rup_cert (-1938397571896 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G018082E2LogPositive.lo = N3.frac (-1938397573365) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G018082E2LogPositive.hi = N3.frac (-242299696487) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1938397573365 : Int) * 1099511627776 = (-1938397573365 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082E2LogY) * q11EdgeS001G018082E2LogP6) / ((1 : Rat) - (q11EdgeS001G018082E2LogY ^ 2))))) + ((q11EdgeS001G018082E2LogK : Rat) * L2.hi))) = q11EdgeS001G018082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1938397571896 : Int) * 137438953472 = (-242299696487 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G018082E2LogY * q11EdgeS001G018082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082E2LogY) * q11EdgeS001G018082E2LogP6) / ((1 : Rat) - (q11EdgeS001G018082E2LogY ^ 2))))) + ((q11EdgeS001G018082E2LogUp - q11EdgeS001G018082E2LogDown) / q11EdgeS001G018082E2LogDown)) + ((q11EdgeS001G018082E2LogK : Rat) * L2.lo))) = q11EdgeS001G018082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G018082E2LogValue : QI := ⟨((-1938397573365 : Rat) / 1099511627776), ((-242299696487 : Rat) / 137438953472)⟩
theorem q11EdgeS001G018082E2LogValue_exact : logI q11EdgeS001G018082E2LogArgument = q11EdgeS001G018082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G018082E2LogArgument q11EdgeS001G018082E2LogK q11EdgeS001G018082E2LogPositive q11EdgeS001G018082E2LogValue q11EdgeS001G018082E2LogK_exact q11EdgeS001G018082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082E2LogArgument = N3.frac (4305706765544757873272610621249984075274241) (25100897936830131506501887017488256025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25100897936830131506501887017488256025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25100897936830131506501887017488256024999999 rfl
  have hInt7 : (0 : Int) * 25100897936830131506501887017488256025000000 < (4305706765544757873272610621249984075274241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4305706765544757873272610621249984075274240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G018082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082E2LogPositive.lo = N3.frac (-1938397573365) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G018082E2LogPositive.hi = N3.frac (-242299696487) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G018082E2LogValue.lo = N3.frac (-1938397573365) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G018082E2LogValue.hi = N3.frac (-242299696487) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1938397573365 : Int) * 1099511627776 = (-1938397573365 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G018082E2LogPositive.lo = q11EdgeS001G018082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-242299696487 : Int) * 137438953472 = (-242299696487 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G018082E2LogPositive.hi = q11EdgeS001G018082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G018082E2AtanMagnitude : Rat := ((2010326771443455953921 : Rat) / 514094385850000000000)
def q11EdgeS001G018082E2AtanReduced : Rat := ((514094385850000000000 : Rat) / 2010326771443455953921)
def q11EdgeS001G018082E2AtanRatio : Rat := ((46050771956544046079 : Rat) / 8555401471623823815684)
def q11EdgeS001G018082E2AtanDown : Rat := ((739786429 : Rat) / 137438953472)
def q11EdgeS001G018082E2AtanUp : Rat := ((5918291433 : Rat) / 1099511627776)
def q11EdgeS001G018082E2AtanIndex : Nat := 1
theorem q11EdgeS001G018082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G018082E2AtanArgument = q11EdgeS001G018082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G018082E2AtanArgument = N3.frac (2010326771443455953921) (514094385850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt5 : (0 : Int) * 514094385850000000000 ≤ (2010326771443455953921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2010326771443455953921 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G018082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G018082E2AtanMagnitude = N3.frac (2010326771443455953921) (514094385850000000000) := rfl
  have hInt8 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2010326771443455953921 : Int) * 514094385850000000000 = (2010326771443455953921 : Int) * 514094385850000000000 := rfl
  have hBridge11 : q11EdgeS001G018082E2AtanArgument = q11EdgeS001G018082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G018082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G018082E2AtanMagnitude = q11EdgeS001G018082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G018082E2AtanMagnitude = N3.frac (2010326771443455953921) (514094385850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt5 : (1 : Int) * 514094385850000000000 < (2010326771443455953921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1496232385593455953920 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G018082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2010326771443455953921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2010326771443455953921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 514094385850000000000 * (2010326771443455953921 : Int) = (514094385850000000000 : Int) * 1 * (2010326771443455953921 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G018082E2AtanMagnitude) = N3.frac (514094385850000000000) (2010326771443455953921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G018082E2AtanReduced = N3.frac (514094385850000000000) (2010326771443455953921) := rfl
  have hInt14 : (2010326771443455953921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2010326771443455953921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (514094385850000000000 : Int) * 2010326771443455953921 = (514094385850000000000 : Int) * 2010326771443455953921 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G018082E2AtanMagnitude) = q11EdgeS001G018082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G018082E2AtanIndex_exact : atIdx q11EdgeS001G018082E2AtanReduced = q11EdgeS001G018082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G018082E2AtanReduced = N3.frac (514094385850000000000) (2010326771443455953921) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2010326771443455953921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2010326771443455953920 rfl
  have hInt12 : (1 : Int) * 2010326771443455953921 ≤ (514094385850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2102428315356544046079 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G018082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2010326771443455953921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2010326771443455953920 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (514094385850000000000 : Int) * 8 < (3 : Int) * 2010326771443455953921 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918225227530367861762 rfl
  have hBridge25 : q11EdgeS001G018082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G018082E2AtanIndex]
theorem q11EdgeS001G018082E2AtanRatio_exact : (q11EdgeS001G018082E2AtanReduced - (q11EdgeS001G018082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G018082E2AtanReduced * ((q11EdgeS001G018082E2AtanIndex : Rat) / 4)) = q11EdgeS001G018082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G018082E2AtanReduced = N3.frac (514094385850000000000) (2010326771443455953921) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G018082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G018082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G018082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G018082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2010326771443455953921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8041307085773823815684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((514094385850000000000 : Int) * 4 - (1 : Int) * 2010326771443455953921) * (8041307085773823815684 : Int) = (46050771956544046079 : Int) * 2010326771443455953921 * 4 := rfl
  have hBridge16 : (q11EdgeS001G018082E2AtanReduced - ((q11EdgeS001G018082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (46050771956544046079) (8041307085773823815684) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2010326771443455953921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2010326771443455953921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (514094385850000000000 : Int) * (1 : Int) * (2010326771443455953921 : Int) = (128523596462500000000 : Int) * 2010326771443455953921 * 4 := rfl
  have hBridge22 : (q11EdgeS001G018082E2AtanReduced * ((q11EdgeS001G018082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (128523596462500000000) (2010326771443455953921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2010326771443455953921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2010326771443455953921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2010326771443455953921 + (128523596462500000000 : Int) * 1) * (2010326771443455953921 : Int) = (2138850367905955953921 : Int) * 1 * 2010326771443455953921 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G018082E2AtanReduced * ((q11EdgeS001G018082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2138850367905955953921) (2010326771443455953921) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8041307085773823815684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2010326771443455953921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8555401471623823815684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2138850367905955953921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (46050771956544046079 : Int) * 2010326771443455953921 * (8555401471623823815684 : Int) = (46050771956544046079 : Int) * 8041307085773823815684 * (2138850367905955953921 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082E2AtanReduced - ((q11EdgeS001G018082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082E2AtanReduced * ((q11EdgeS001G018082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (46050771956544046079) (8555401471623823815684) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G018082E2AtanRatio = N3.frac (46050771956544046079) (8555401471623823815684) := rfl
  have hInt35 : (8555401471623823815684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8555401471623823815684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (46050771956544046079 : Int) * 8555401471623823815684 = (46050771956544046079 : Int) * 8555401471623823815684 := rfl
  have hBridge38 : ((q11EdgeS001G018082E2AtanReduced - ((q11EdgeS001G018082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082E2AtanReduced * ((q11EdgeS001G018082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G018082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G018082E2AtanDown_exact : rdn q11EdgeS001G018082E2AtanRatio = q11EdgeS001G018082E2AtanDown := by
  have hBridge1 : q11EdgeS001G018082E2AtanRatio = N3.frac (46050771956544046079) (8555401471623823815684) := rfl
  have hInt2 : 0 < (8555401471623823815684 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (5918291432 : Int) * 8555401471623823815684 ≤ (46050771956544046079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7449648824322275870816 rfl
  have hInt4 : (46050771956544046079 : Int) * 1099511627776 < ((5918291432 : Int)+1) * 8555401471623823815684 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1105752647301547944867 rfl
  have hBridge5 : (rdn q11EdgeS001G018082E2AtanRatio) = N3.frac (5918291432) 1099511627776 := root129_rdn_cert (5918291432 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082E2AtanDown = N3.frac (739786429) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5918291432 : Int) * 137438953472 = (739786429 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G018082E2AtanRatio) = q11EdgeS001G018082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G018082E2AtanUp_exact : rup q11EdgeS001G018082E2AtanRatio = q11EdgeS001G018082E2AtanUp := by
  have hBridge1 : q11EdgeS001G018082E2AtanRatio = N3.frac (46050771956544046079) (8555401471623823815684) := rfl
  have hInt2 : 0 < (8555401471623823815684 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((5918291433 : Int)-1) * 8555401471623823815684 < (46050771956544046079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7449648824322275870815 rfl
  have hInt4 : (46050771956544046079 : Int) * 1099511627776 ≤ (5918291433 : Int) * 8555401471623823815684 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1105752647301547944868 rfl
  have hBridge5 : (rup q11EdgeS001G018082E2AtanRatio) = N3.frac (5918291433) 1099511627776 := root129_rup_cert (5918291433 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082E2AtanUp = N3.frac (5918291433) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5918291433 : Int) * 1099511627776 = (5918291433 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G018082E2AtanRatio) = q11EdgeS001G018082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G018082E2AtanH0 : Rat := ((8332924374589400685539340548418888981788286943485562555861264195878166781415901812549430943793387003438738982226317 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS001G018082E2AtanH1 : Rat := ((147045978334734590424236996000303594110923198345492602012730019260335713854716131739903664923 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS001G018082E2AtanH2 : Rat := ((4670714099928009081978200125829055215060725540329184006078829892446077 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS001G018082E2AtanH3 : Rat := ((35323584394909246262972940276043733953690987759 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G018082E2AtanH4 : Rat := ((207779199690619596254255 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G018082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082E2AtanP1 : Rat := ((547283960532572041 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G018082E2AtanP2 : Rat := ((299519733456217871451157698854905681 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G018082E2AtanP3 : Rat := ((163922345983579239077114467953218934016197241392664921 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G018082E2AtanP4 : Rat := ((89712070729683799301892899235256561543838030619304064825028399406073761 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G018082E2AtanP5 : Rat := ((49097977376519579840629241668195659126823317135977911981881509342879378526829450692316201 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G018082E2AtanP6 : Rat := ((26870535512760256693100598384153496341251214191026421995473591799057014533400027458360685869551662183936241 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G018082E2AtanH6_exact : hsum (-q11EdgeS001G018082E2AtanDown ^ 2) 6 0 = q11EdgeS001G018082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G018082E2AtanDown = N3.frac (739786429) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (739786429 : Int) * (739786429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (547283960532572041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanDown) = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E2AtanDown ^ 2) = (q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanDown) := pow_two q11EdgeS001G018082E2AtanDown
  have hBridge8 : (q11EdgeS001G018082E2AtanDown ^ 2) = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082E2AtanDown ^ 2)) = N3.frac (-547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G018082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G018082E2AtanH5_exact : hsum (-q11EdgeS001G018082E2AtanDown ^ 2) 5 1 = q11EdgeS001G018082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G018082E2AtanDown = N3.frac (739786429) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (739786429 : Int) * (739786429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (547283960532572041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanDown) = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E2AtanDown ^ 2) = (q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanDown) := pow_two q11EdgeS001G018082E2AtanDown
  have hBridge8 : (q11EdgeS001G018082E2AtanDown ^ 2) = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082E2AtanDown ^ 2)) = N3.frac (-547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-547283960532572041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082E2AtanDown ^ 2)) * q11EdgeS001G018082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082E2AtanDown ^ 2)) * q11EdgeS001G018082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082E2AtanDown ^ 2)) * q11EdgeS001G018082E2AtanH6)) = q11EdgeS001G018082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082E2AtanDown ^ 2) 5 0 q11EdgeS001G018082E2AtanH6 q11EdgeS001G018082E2AtanH5 q11EdgeS001G018082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e0a5dc7595d6fc93 : q11EdgeS001G018082E2AtanH4 = N3.frac (207779199690619596254255) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G018082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082E2AtanH4_exact : hsum (-q11EdgeS001G018082E2AtanDown ^ 2) 4 2 = q11EdgeS001G018082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G018082E2AtanDown = N3.frac (739786429) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (739786429 : Int) * (739786429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (547283960532572041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanDown) = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E2AtanDown ^ 2) = (q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanDown) := pow_two q11EdgeS001G018082E2AtanDown
  have hBridge8 : (q11EdgeS001G018082E2AtanDown ^ 2) = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082E2AtanDown ^ 2)) = N3.frac (-547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082E2AtanH4 = N3.frac (207779199690619596254255) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e0a5dc7595d6fc93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-547283960532572041 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-547283960532572041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082E2AtanDown ^ 2)) * q11EdgeS001G018082E2AtanH5) = N3.frac (-547283960532572041) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-547283960532572041 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207779199690619596254255 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082E2AtanDown ^ 2)) * q11EdgeS001G018082E2AtanH5)) = N3.frac (207779199690619596254255) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207779199690619596254255 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207779199690619596254255 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082E2AtanDown ^ 2)) * q11EdgeS001G018082E2AtanH5)) = q11EdgeS001G018082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082E2AtanDown ^ 2) 4 1 q11EdgeS001G018082E2AtanH5 q11EdgeS001G018082E2AtanH4 q11EdgeS001G018082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_532db6b9046e589d : q11EdgeS001G018082E2AtanH3 = N3.frac (35323584394909246262972940276043733953690987759) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G018082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082E2AtanH3_exact : hsum (-q11EdgeS001G018082E2AtanDown ^ 2) 3 3 = q11EdgeS001G018082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G018082E2AtanDown = N3.frac (739786429) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (739786429 : Int) * (739786429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (547283960532572041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanDown) = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E2AtanDown ^ 2) = (q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanDown) := pow_two q11EdgeS001G018082E2AtanDown
  have hBridge8 : (q11EdgeS001G018082E2AtanDown ^ 2) = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082E2AtanDown ^ 2)) = N3.frac (-547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082E2AtanH3 = N3.frac (35323584394909246262972940276043733953690987759) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_532db6b9046e589d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082E2AtanH4 = N3.frac (207779199690619596254255) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e0a5dc7595d6fc93
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-547283960532572041 : Int) * (207779199690619596254255 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-113714223322970459948209690181524540284455 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082E2AtanDown ^ 2)) * q11EdgeS001G018082E2AtanH4) = N3.frac (-113714223322970459948209690181524540284455) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-113714223322970459948209690181524540284455 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35323584394909246262972940276043733953690987759 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082E2AtanDown ^ 2)) * q11EdgeS001G018082E2AtanH4)) = N3.frac (35323584394909246262972940276043733953690987759) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35323584394909246262972940276043733953690987759 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35323584394909246262972940276043733953690987759 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082E2AtanDown ^ 2)) * q11EdgeS001G018082E2AtanH4)) = q11EdgeS001G018082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082E2AtanDown ^ 2) 3 2 q11EdgeS001G018082E2AtanH4 q11EdgeS001G018082E2AtanH3 q11EdgeS001G018082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_baaf1abc7ecc3d36 : q11EdgeS001G018082E2AtanH2 = N3.frac (4670714099928009081978200125829055215060725540329184006078829892446077) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G018082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082E2AtanH2_exact : hsum (-q11EdgeS001G018082E2AtanDown ^ 2) 2 4 = q11EdgeS001G018082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G018082E2AtanDown = N3.frac (739786429) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (739786429 : Int) * (739786429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (547283960532572041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanDown) = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E2AtanDown ^ 2) = (q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanDown) := pow_two q11EdgeS001G018082E2AtanDown
  have hBridge8 : (q11EdgeS001G018082E2AtanDown ^ 2) = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082E2AtanDown ^ 2)) = N3.frac (-547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082E2AtanH2 = N3.frac (4670714099928009081978200125829055215060725540329184006078829892446077) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_baaf1abc7ecc3d36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082E2AtanH3 = N3.frac (35323584394909246262972940276043733953690987759) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_532db6b9046e589d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-547283960532572041 : Int) * (35323584394909246262972940276043733953690987759 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-19332031167852489572047599419159829381946175194035254474116646119 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082E2AtanDown ^ 2)) * q11EdgeS001G018082E2AtanH3) = N3.frac (-19332031167852489572047599419159829381946175194035254474116646119) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-19332031167852489572047599419159829381946175194035254474116646119 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4670714099928009081978200125829055215060725540329184006078829892446077 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082E2AtanDown ^ 2)) * q11EdgeS001G018082E2AtanH3)) = N3.frac (4670714099928009081978200125829055215060725540329184006078829892446077) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4670714099928009081978200125829055215060725540329184006078829892446077 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4670714099928009081978200125829055215060725540329184006078829892446077 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082E2AtanDown ^ 2)) * q11EdgeS001G018082E2AtanH3)) = q11EdgeS001G018082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082E2AtanDown ^ 2) 2 3 q11EdgeS001G018082E2AtanH3 q11EdgeS001G018082E2AtanH2 q11EdgeS001G018082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2ce7620e4ecf6504 : q11EdgeS001G018082E2AtanH1 = N3.frac (147045978334734590424236996000303594110923198345492602012730019260335713854716131739903664923) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G018082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082E2AtanH1_exact : hsum (-q11EdgeS001G018082E2AtanDown ^ 2) 1 5 = q11EdgeS001G018082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G018082E2AtanDown = N3.frac (739786429) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (739786429 : Int) * (739786429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (547283960532572041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanDown) = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E2AtanDown ^ 2) = (q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanDown) := pow_two q11EdgeS001G018082E2AtanDown
  have hBridge8 : (q11EdgeS001G018082E2AtanDown ^ 2) = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082E2AtanDown ^ 2)) = N3.frac (-547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082E2AtanH1 = N3.frac (147045978334734590424236996000303594110923198345492602012730019260335713854716131739903664923) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2ce7620e4ecf6504
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082E2AtanH2 = N3.frac (4670714099928009081978200125829055215060725540329184006078829892446077) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_baaf1abc7ecc3d36
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-547283960532572041 : Int) * (4670714099928009081978200125829055215060725540329184006078829892446077 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-2556206911123928266427131748391889979676322267171080066369427433686221949736737710333157 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082E2AtanDown ^ 2)) * q11EdgeS001G018082E2AtanH2) = N3.frac (-2556206911123928266427131748391889979676322267171080066369427433686221949736737710333157) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-2556206911123928266427131748391889979676322267171080066369427433686221949736737710333157 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (147045978334734590424236996000303594110923198345492602012730019260335713854716131739903664923 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082E2AtanDown ^ 2)) * q11EdgeS001G018082E2AtanH2)) = N3.frac (147045978334734590424236996000303594110923198345492602012730019260335713854716131739903664923) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (147045978334734590424236996000303594110923198345492602012730019260335713854716131739903664923 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (147045978334734590424236996000303594110923198345492602012730019260335713854716131739903664923 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082E2AtanDown ^ 2)) * q11EdgeS001G018082E2AtanH2)) = q11EdgeS001G018082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082E2AtanDown ^ 2) 1 4 q11EdgeS001G018082E2AtanH2 q11EdgeS001G018082E2AtanH1 q11EdgeS001G018082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_140dac792313600c : q11EdgeS001G018082E2AtanH0 = N3.frac (8332924374589400685539340548418888981788286943485562555861264195878166781415901812549430943793387003438738982226317) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G018082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082E2AtanH0_exact : hsum (-q11EdgeS001G018082E2AtanDown ^ 2) 0 6 = q11EdgeS001G018082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G018082E2AtanDown = N3.frac (739786429) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (739786429 : Int) * (739786429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (547283960532572041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanDown) = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E2AtanDown ^ 2) = (q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanDown) := pow_two q11EdgeS001G018082E2AtanDown
  have hBridge8 : (q11EdgeS001G018082E2AtanDown ^ 2) = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082E2AtanDown ^ 2)) = N3.frac (-547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082E2AtanH0 = N3.frac (8332924374589400685539340548418888981788286943485562555861264195878166781415901812549430943793387003438738982226317) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_140dac792313600c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082E2AtanH1 = N3.frac (147045978334734590424236996000303594110923198345492602012730019260335713854716131739903664923) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2ce7620e4ecf6504
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-547283960532572041 : Int) * (147045978334734590424236996000303594110923198345492602012730019260335713854716131739903664923 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-80475905403420328998925885165085265014849248981676587517337673555993134747282210727294315513917911051422217843 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082E2AtanDown ^ 2)) * q11EdgeS001G018082E2AtanH1) = N3.frac (-80475905403420328998925885165085265014849248981676587517337673555993134747282210727294315513917911051422217843) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-80475905403420328998925885165085265014849248981676587517337673555993134747282210727294315513917911051422217843 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8332924374589400685539340548418888981788286943485562555861264195878166781415901812549430943793387003438738982226317 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082E2AtanDown ^ 2)) * q11EdgeS001G018082E2AtanH1)) = N3.frac (8332924374589400685539340548418888981788286943485562555861264195878166781415901812549430943793387003438738982226317) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8332924374589400685539340548418888981788286943485562555861264195878166781415901812549430943793387003438738982226317 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8332924374589400685539340548418888981788286943485562555861264195878166781415901812549430943793387003438738982226317 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082E2AtanDown ^ 2)) * q11EdgeS001G018082E2AtanH1)) = q11EdgeS001G018082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082E2AtanDown ^ 2) 0 5 q11EdgeS001G018082E2AtanH1 q11EdgeS001G018082E2AtanH0 q11EdgeS001G018082E2AtanH1_exact hBridge33
theorem q11EdgeS001G018082E2AtanP0_exact : (q11EdgeS001G018082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G018082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G018082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6677145a4947430d : q11EdgeS001G018082E2AtanP1 = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G018082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082E2AtanP1_exact : (q11EdgeS001G018082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G018082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G018082E2AtanP1 = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6677145a4947430d
  have hBridge2 : q11EdgeS001G018082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082E2AtanDown = N3.frac (739786429) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (739786429 : Int) * (739786429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (547283960532572041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanDown) = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082E2AtanDown ^ 2) = (q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanDown) := pow_two q11EdgeS001G018082E2AtanDown
  have hBridge10 : (q11EdgeS001G018082E2AtanDown ^ 2) = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (547283960532572041 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (547283960532572041 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082E2AtanP0 * (q11EdgeS001G018082E2AtanDown ^ 2)) = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (547283960532572041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (547283960532572041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082E2AtanP0 * (q11EdgeS001G018082E2AtanDown ^ 2)) = q11EdgeS001G018082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082E2AtanDown ^ 2) 0 q11EdgeS001G018082E2AtanP0 q11EdgeS001G018082E2AtanP1 q11EdgeS001G018082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_77c9a2dae71ba175 : q11EdgeS001G018082E2AtanP2 = N3.frac (299519733456217871451157698854905681) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G018082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082E2AtanP2_exact : (q11EdgeS001G018082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G018082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G018082E2AtanP2 = N3.frac (299519733456217871451157698854905681) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_77c9a2dae71ba175
  have hBridge2 : q11EdgeS001G018082E2AtanP1 = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6677145a4947430d
  have hBridge3 : q11EdgeS001G018082E2AtanDown = N3.frac (739786429) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (739786429 : Int) * (739786429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (547283960532572041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanDown) = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082E2AtanDown ^ 2) = (q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanDown) := pow_two q11EdgeS001G018082E2AtanDown
  have hBridge10 : (q11EdgeS001G018082E2AtanDown ^ 2) = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (547283960532572041 : Int) * (547283960532572041 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (299519733456217871451157698854905681 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082E2AtanP1 * (q11EdgeS001G018082E2AtanDown ^ 2)) = N3.frac (299519733456217871451157698854905681) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (299519733456217871451157698854905681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (299519733456217871451157698854905681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082E2AtanP1 * (q11EdgeS001G018082E2AtanDown ^ 2)) = q11EdgeS001G018082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082E2AtanDown ^ 2) 1 q11EdgeS001G018082E2AtanP1 q11EdgeS001G018082E2AtanP2 q11EdgeS001G018082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_352da72fdad2507d : q11EdgeS001G018082E2AtanP3 = N3.frac (163922345983579239077114467953218934016197241392664921) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G018082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082E2AtanP3_exact : (q11EdgeS001G018082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G018082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G018082E2AtanP3 = N3.frac (163922345983579239077114467953218934016197241392664921) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_352da72fdad2507d
  have hBridge2 : q11EdgeS001G018082E2AtanP2 = N3.frac (299519733456217871451157698854905681) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_77c9a2dae71ba175
  have hBridge3 : q11EdgeS001G018082E2AtanDown = N3.frac (739786429) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (739786429 : Int) * (739786429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (547283960532572041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanDown) = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082E2AtanDown ^ 2) = (q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanDown) := pow_two q11EdgeS001G018082E2AtanDown
  have hBridge10 : (q11EdgeS001G018082E2AtanDown ^ 2) = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (299519733456217871451157698854905681 : Int) * (547283960532572041 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (163922345983579239077114467953218934016197241392664921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082E2AtanP2 * (q11EdgeS001G018082E2AtanDown ^ 2)) = N3.frac (163922345983579239077114467953218934016197241392664921) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (163922345983579239077114467953218934016197241392664921 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (163922345983579239077114467953218934016197241392664921 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082E2AtanP2 * (q11EdgeS001G018082E2AtanDown ^ 2)) = q11EdgeS001G018082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082E2AtanDown ^ 2) 2 q11EdgeS001G018082E2AtanP2 q11EdgeS001G018082E2AtanP3 q11EdgeS001G018082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_72ef689a1cd75549 : q11EdgeS001G018082E2AtanP4 = N3.frac (89712070729683799301892899235256561543838030619304064825028399406073761) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G018082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082E2AtanP4_exact : (q11EdgeS001G018082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G018082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G018082E2AtanP4 = N3.frac (89712070729683799301892899235256561543838030619304064825028399406073761) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_72ef689a1cd75549
  have hBridge2 : q11EdgeS001G018082E2AtanP3 = N3.frac (163922345983579239077114467953218934016197241392664921) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_352da72fdad2507d
  have hBridge3 : q11EdgeS001G018082E2AtanDown = N3.frac (739786429) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (739786429 : Int) * (739786429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (547283960532572041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanDown) = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082E2AtanDown ^ 2) = (q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanDown) := pow_two q11EdgeS001G018082E2AtanDown
  have hBridge10 : (q11EdgeS001G018082E2AtanDown ^ 2) = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (163922345983579239077114467953218934016197241392664921 : Int) * (547283960532572041 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (89712070729683799301892899235256561543838030619304064825028399406073761 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082E2AtanP3 * (q11EdgeS001G018082E2AtanDown ^ 2)) = N3.frac (89712070729683799301892899235256561543838030619304064825028399406073761) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89712070729683799301892899235256561543838030619304064825028399406073761 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (89712070729683799301892899235256561543838030619304064825028399406073761 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082E2AtanP3 * (q11EdgeS001G018082E2AtanDown ^ 2)) = q11EdgeS001G018082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082E2AtanDown ^ 2) 3 q11EdgeS001G018082E2AtanP3 q11EdgeS001G018082E2AtanP4 q11EdgeS001G018082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b40bfde70bd43b74 : q11EdgeS001G018082E2AtanP5 = N3.frac (49097977376519579840629241668195659126823317135977911981881509342879378526829450692316201) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G018082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082E2AtanP5_exact : (q11EdgeS001G018082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G018082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G018082E2AtanP5 = N3.frac (49097977376519579840629241668195659126823317135977911981881509342879378526829450692316201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b40bfde70bd43b74
  have hBridge2 : q11EdgeS001G018082E2AtanP4 = N3.frac (89712070729683799301892899235256561543838030619304064825028399406073761) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_72ef689a1cd75549
  have hBridge3 : q11EdgeS001G018082E2AtanDown = N3.frac (739786429) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (739786429 : Int) * (739786429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (547283960532572041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanDown) = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082E2AtanDown ^ 2) = (q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanDown) := pow_two q11EdgeS001G018082E2AtanDown
  have hBridge10 : (q11EdgeS001G018082E2AtanDown ^ 2) = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (89712070729683799301892899235256561543838030619304064825028399406073761 : Int) * (547283960532572041 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (49097977376519579840629241668195659126823317135977911981881509342879378526829450692316201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082E2AtanP4 * (q11EdgeS001G018082E2AtanDown ^ 2)) = N3.frac (49097977376519579840629241668195659126823317135977911981881509342879378526829450692316201) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49097977376519579840629241668195659126823317135977911981881509342879378526829450692316201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (49097977376519579840629241668195659126823317135977911981881509342879378526829450692316201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082E2AtanP4 * (q11EdgeS001G018082E2AtanDown ^ 2)) = q11EdgeS001G018082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082E2AtanDown ^ 2) 4 q11EdgeS001G018082E2AtanP4 q11EdgeS001G018082E2AtanP5 q11EdgeS001G018082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_83f5682bf7e43029 : q11EdgeS001G018082E2AtanP6 = N3.frac (26870535512760256693100598384153496341251214191026421995473591799057014533400027458360685869551662183936241) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G018082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082E2AtanP6_exact : (q11EdgeS001G018082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G018082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G018082E2AtanP6 = N3.frac (26870535512760256693100598384153496341251214191026421995473591799057014533400027458360685869551662183936241) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_83f5682bf7e43029
  have hBridge2 : q11EdgeS001G018082E2AtanP5 = N3.frac (49097977376519579840629241668195659126823317135977911981881509342879378526829450692316201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b40bfde70bd43b74
  have hBridge3 : q11EdgeS001G018082E2AtanDown = N3.frac (739786429) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (739786429 : Int) * (739786429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (547283960532572041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanDown) = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082E2AtanDown ^ 2) = (q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanDown) := pow_two q11EdgeS001G018082E2AtanDown
  have hBridge10 : (q11EdgeS001G018082E2AtanDown ^ 2) = N3.frac (547283960532572041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49097977376519579840629241668195659126823317135977911981881509342879378526829450692316201 : Int) * (547283960532572041 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (26870535512760256693100598384153496341251214191026421995473591799057014533400027458360685869551662183936241 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082E2AtanP5 * (q11EdgeS001G018082E2AtanDown ^ 2)) = N3.frac (26870535512760256693100598384153496341251214191026421995473591799057014533400027458360685869551662183936241) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26870535512760256693100598384153496341251214191026421995473591799057014533400027458360685869551662183936241 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (26870535512760256693100598384153496341251214191026421995473591799057014533400027458360685869551662183936241 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082E2AtanP5 * (q11EdgeS001G018082E2AtanDown ^ 2)) = q11EdgeS001G018082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082E2AtanDown ^ 2) 5 q11EdgeS001G018082E2AtanP5 q11EdgeS001G018082E2AtanP6 q11EdgeS001G018082E2AtanP5_exact hBridge19
def q11EdgeS001G018082E2AtanSeries : QI := ⟨((1513794182772902515582430193552238371084943093383528819693959070647615009367504122367057454554151570408699496933792293988040776648990009323331305771 : Rat) / (45045 * 2 ^ 481)), ((1513794183028687283831614665446201479507037292114877390072947232226774610803471440362813024531873530955544753220288927658690773888542958915774791381 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G018082E2AtanShifted : QI := ⟨((6714933731677345215915362979364333480793517983121115067111162709911115596057981001998592600914224995812588248373641706951385723573614262885283360823684952572881723 : Rat) / (4295825958251953125 * 2 ^ 481)), ((6714933731701738752369722141283917620490824653080706100603133780670367581931944378900319805225430605132286773796355617725066182947947453317426124139638604310713541 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS001G018082E2AtanPositive : QI := ⟨((35415358287691237846773587704584213861728776829734211294637097503067403053020052624851657999451517960272962519889588038894552404662168075573436522043111107393022779 : Rat) / (4295825958251953125 * 2 ^ 481)), ((35415358287715631383362051751079626429754200915327989240896903812604143390229971359539873612781370136325372063314330410972796771766950714904205092229023198778168517 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS001G018082E2AtanValue : QI := ⟨((362958425809 : Rat) / 274877906944), ((725916851619 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_463676ee48813e4b : q11EdgeS001G018082E2AtanSeries.lo = N3.frac (1513794182772902515582430193552238371084943093383528819693959070647615009367504122367057454554151570408699496933792293988040776648990009323331305771) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G018082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e5eee7a59dc9267f : q11EdgeS001G018082E2AtanSeries.hi = N3.frac (1513794183028687283831614665446201479507037292114877390072947232226774610803471440362813024531873530955544753220288927658690773888542958915774791381) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G018082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082E2AtanSeries_exact : atser q11EdgeS001G018082E2AtanRatio = q11EdgeS001G018082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G018082E2AtanRatio q11EdgeS001G018082E2AtanDown q11EdgeS001G018082E2AtanUp q11EdgeS001G018082E2AtanH0 q11EdgeS001G018082E2AtanP6 q11EdgeS001G018082E2AtanSeries
    q11EdgeS001G018082E2AtanDown_exact q11EdgeS001G018082E2AtanUp_exact q11EdgeS001G018082E2AtanH0_exact q11EdgeS001G018082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082E2AtanDown = N3.frac (739786429) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G018082E2AtanUp = N3.frac (5918291433) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G018082E2AtanH0 = N3.frac (8332924374589400685539340548418888981788286943485562555861264195878166781415901812549430943793387003438738982226317) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_140dac792313600c
  have hBridge7 : q11EdgeS001G018082E2AtanP6 = N3.frac (26870535512760256693100598384153496341251214191026421995473591799057014533400027458360685869551662183936241) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_83f5682bf7e43029
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (739786429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 739786429 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G018082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (739786429 : Int) * (8332924374589400685539340548418888981788286943485562555861264195878166781415901812549430943793387003438738982226317 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (6164584366204551074405300683329711475984602831948509136256717658894265522290093565720570903891009485088955431924301523251993 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanH0) = N3.frac (6164584366204551074405300683329711475984602831948509136256717658894265522290093565720570903891009485088955431924301523251993) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (739786429 : Int) * (26870535512760256693100598384153496341251214191026421995473591799057014533400027458360685869551662183936241 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (19878457512302594232112240616376085246158801138293560572678462640828074349065107541922597993426383998068532893073389 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanP6) = N3.frac (19878457512302594232112240616376085246158801138293560572678462640828074349065107541922597993426383998068532893073389) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (19878457512302594232112240616376085246158801138293560572678462640828074349065107541922597993426383998068532893073389 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (19878457512302594232112240616376085246158801138293560572678462640828074349065107541922597993426383998068532893073389 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanP6) / (13 : Rat)) = N3.frac (19878457512302594232112240616376085246158801138293560572678462640828074349065107541922597993426383998068532893073389) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((6164584366204551074405300683329711475984602831948509136256717658894265522290093565720570903891009485088955431924301523251993 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (19878457512302594232112240616376085246158801138293560572678462640828074349065107541922597993426383998068532893073389 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (1513794182772902515582430193552238371084943093383528819693959070647615009367504122367057454554151570408699496933792293988040776648990009323331305771 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanH0) - ((q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanP6) / (13 : Rat))) = N3.frac (1513794182772902515582430193552238371084943093383528819693959070647615009367504122367057454554151570408699496933792293988040776648990009323331305771) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((6164584366204551074405300683329711475984602831948509136256717658894265522290093565720570903891009485088955431924301523251993 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (19878457512302594232112240616376085246158801138293560572678462640828074349065107541922597993426383998068532893073389 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (1513794182772902515582430193689996081645200071412066647165445341403495501255878497135719200655090125647720692199315898082485617755604942272329891541 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanH0) + ((q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanP6) / (13 : Rat))) = N3.frac (1513794182772902515582430193689996081645200071412066647165445341403495501255878497135719200655090125647720692199315898082485617755604942272329891541) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5918291433 : Int) * 137438953472 - (739786429 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G018082E2AtanUp - q11EdgeS001G018082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1513794182772902515582430193689996081645200071412066647165445341403495501255878497135719200655090125647720692199315898082485617755604942272329891541 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (1513794183028687283831614665446201479507037292114877390072947232226774610803471440362813024531873530955544753220288927658690773888542958915774791381 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanH0) + ((q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G018082E2AtanUp - q11EdgeS001G018082E2AtanDown)) = N3.frac (1513794183028687283831614665446201479507037292114877390072947232226774610803471440362813024531873530955544753220288927658690773888542958915774791381) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G018082E2AtanSeries.lo = N3.frac (1513794182772902515582430193552238371084943093383528819693959070647615009367504122367057454554151570408699496933792293988040776648990009323331305771) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_463676ee48813e4b
  have hBridge52 : q11EdgeS001G018082E2AtanSeries.hi = N3.frac (1513794183028687283831614665446201479507037292114877390072947232226774610803471440362813024531873530955544753220288927658690773888542958915774791381) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e5eee7a59dc9267f
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1513794182772902515582430193552238371084943093383528819693959070647615009367504122367057454554151570408699496933792293988040776648990009323331305771 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (1513794182772902515582430193552238371084943093383528819693959070647615009367504122367057454554151570408699496933792293988040776648990009323331305771 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanH0) - ((q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanP6) / (13 : Rat))) = q11EdgeS001G018082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1513794183028687283831614665446201479507037292114877390072947232226774610803471440362813024531873530955544753220288927658690773888542958915774791381 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (1513794183028687283831614665446201479507037292114877390072947232226774610803471440362813024531873530955544753220288927658690773888542958915774791381 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanH0) + ((q11EdgeS001G018082E2AtanDown * q11EdgeS001G018082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G018082E2AtanUp - q11EdgeS001G018082E2AtanDown)) = q11EdgeS001G018082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4f95f13290be99b3 : q11EdgeS001G018082E2AtanShifted.lo = N3.frac (6714933731677345215915362979364333480793517983121115067111162709911115596057981001998592600914224995812588248373641706951385723573614262885283360823684952572881723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G018082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fe2c1e6596a40034 : q11EdgeS001G018082E2AtanShifted.hi = N3.frac (6714933731701738752369722141283917620490824653080706100603133780670367581931944378900319805225430605132286773796355617725066182947947453317426124139638604310713541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G018082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082E2AtanShifted_exact : atanS q11EdgeS001G018082E2AtanReduced = q11EdgeS001G018082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G018082E2AtanReduced q11EdgeS001G018082E2AtanRatio q11EdgeS001G018082E2AtanIndex q11EdgeS001G018082E2AtanSeries q11EdgeS001G018082E2AtanShifted
    q11EdgeS001G018082E2AtanIndex_exact q11EdgeS001G018082E2AtanRatio_exact q11EdgeS001G018082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G018082E2AtanSeries.lo = N3.frac (1513794182772902515582430193552238371084943093383528819693959070647615009367504122367057454554151570408699496933792293988040776648990009323331305771) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_463676ee48813e4b
  have hBridge9 : q11EdgeS001G018082E2AtanSeries.hi = N3.frac (1513794183028687283831614665446201479507037292114877390072947232226774610803471440362813024531873530955544753220288927658690773888542958915774791381) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e5eee7a59dc9267f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (1513794182772902515582430193552238371084943093383528819693959070647615009367504122367057454554151570408699496933792293988040776648990009323331305771 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (6714933731677345215915362979364333480793517983121115067111162709911115596057981001998592600914224995812588248373641706951385723573614262885283360823684952572881723 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G018082E2AtanSeries.lo) = N3.frac (6714933731677345215915362979364333480793517983121115067111162709911115596057981001998592600914224995812588248373641706951385723573614262885283360823684952572881723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (1513794183028687283831614665446201479507037292114877390072947232226774610803471440362813024531873530955544753220288927658690773888542958915774791381 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (6714933731701738752369722141283917620490824653080706100603133780670367581931944378900319805225430605132286773796355617725066182947947453317426124139638604310713541 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G018082E2AtanSeries.hi) = N3.frac (6714933731701738752369722141283917620490824653080706100603133780670367581931944378900319805225430605132286773796355617725066182947947453317426124139638604310713541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G018082E2AtanShifted.lo = N3.frac (6714933731677345215915362979364333480793517983121115067111162709911115596057981001998592600914224995812588248373641706951385723573614262885283360823684952572881723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4f95f13290be99b3
  have hBridge21 : q11EdgeS001G018082E2AtanShifted.hi = N3.frac (6714933731701738752369722141283917620490824653080706100603133780670367581931944378900319805225430605132286773796355617725066182947947453317426124139638604310713541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fe2c1e6596a40034
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6714933731677345215915362979364333480793517983121115067111162709911115596057981001998592600914224995812588248373641706951385723573614262885283360823684952572881723 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (6714933731677345215915362979364333480793517983121115067111162709911115596057981001998592600914224995812588248373641706951385723573614262885283360823684952572881723 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G018082E2AtanSeries.lo) = q11EdgeS001G018082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (6714933731701738752369722141283917620490824653080706100603133780670367581931944378900319805225430605132286773796355617725066182947947453317426124139638604310713541 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (6714933731701738752369722141283917620490824653080706100603133780670367581931944378900319805225430605132286773796355617725066182947947453317426124139638604310713541 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G018082E2AtanSeries.hi) = q11EdgeS001G018082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G018082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5ceb1504a95e34b2 : q11EdgeS001G018082E2AtanPositive.lo = N3.frac (35415358287691237846773587704584213861728776829734211294637097503067403053020052624851657999451517960272962519889588038894552404662168075573436522043111107393022779) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G018082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0fb1586ed0b73997 : q11EdgeS001G018082E2AtanPositive.hi = N3.frac (35415358287715631383362051751079626429754200915327989240896903812604143390229971359539873612781370136325372063314330410972796771766950714904205092229023198778168517) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G018082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082E2AtanPositive_exact : atanP q11EdgeS001G018082E2AtanMagnitude = q11EdgeS001G018082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G018082E2AtanMagnitude q11EdgeS001G018082E2AtanReduced q11EdgeS001G018082E2AtanShifted q11EdgeS001G018082E2AtanPositive
    q11EdgeS001G018082E2AtanReduced_exact q11EdgeS001G018082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082E2AtanMagnitude = N3.frac (2010326771443455953921) (514094385850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt7 : (1 : Int) * 514094385850000000000 < (2010326771443455953921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1496232385593455953920 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G018082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G018082E2AtanShifted.lo = N3.frac (6714933731677345215915362979364333480793517983121115067111162709911115596057981001998592600914224995812588248373641706951385723573614262885283360823684952572881723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4f95f13290be99b3
  have hBridge24 : q11EdgeS001G018082E2AtanShifted.hi = N3.frac (6714933731701738752369722141283917620490824653080706100603133780670367581931944378900319805225430605132286773796355617725066182947947453317426124139638604310713541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fe2c1e6596a40034
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (6714933731701738752369722141283917620490824653080706100603133780670367581931944378900319805225430605132286773796355617725066182947947453317426124139638604310713541 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (35415358287691237846773587704584213861728776829734211294637097503067403053020052624851657999451517960272962519889588038894552404662168075573436522043111107393022779 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082E2AtanShifted.hi) = N3.frac (35415358287691237846773587704584213861728776829734211294637097503067403053020052624851657999451517960272962519889588038894552404662168075573436522043111107393022779) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (6714933731677345215915362979364333480793517983121115067111162709911115596057981001998592600914224995812588248373641706951385723573614262885283360823684952572881723 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (35415358287715631383362051751079626429754200915327989240896903812604143390229971359539873612781370136325372063314330410972796771766950714904205092229023198778168517 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082E2AtanShifted.lo) = N3.frac (35415358287715631383362051751079626429754200915327989240896903812604143390229971359539873612781370136325372063314330410972796771766950714904205092229023198778168517) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G018082E2AtanPositive.lo = N3.frac (35415358287691237846773587704584213861728776829734211294637097503067403053020052624851657999451517960272962519889588038894552404662168075573436522043111107393022779) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5ceb1504a95e34b2
  have hBridge46 : q11EdgeS001G018082E2AtanPositive.hi = N3.frac (35415358287715631383362051751079626429754200915327989240896903812604143390229971359539873612781370136325372063314330410972796771766950714904205092229023198778168517) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0fb1586ed0b73997
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (35415358287691237846773587704584213861728776829734211294637097503067403053020052624851657999451517960272962519889588038894552404662168075573436522043111107393022779 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (35415358287691237846773587704584213861728776829734211294637097503067403053020052624851657999451517960272962519889588038894552404662168075573436522043111107393022779 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082E2AtanShifted.hi) = q11EdgeS001G018082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (35415358287715631383362051751079626429754200915327989240896903812604143390229971359539873612781370136325372063314330410972796771766950714904205092229023198778168517 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (35415358287715631383362051751079626429754200915327989240896903812604143390229971359539873612781370136325372063314330410972796771766950714904205092229023198778168517 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082E2AtanShifted.lo) = q11EdgeS001G018082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G018082E2AtanValue_exact : atanI q11EdgeS001G018082E2AtanArgument = q11EdgeS001G018082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G018082E2AtanArgument q11EdgeS001G018082E2AtanMagnitude q11EdgeS001G018082E2AtanPositive q11EdgeS001G018082E2AtanValue
    q11EdgeS001G018082E2AtanMagnitude_exact q11EdgeS001G018082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082E2AtanArgument = N3.frac (2010326771443455953921) (514094385850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt7 : (0 : Int) * 514094385850000000000 ≤ (2010326771443455953921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2010326771443455953921 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G018082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082E2AtanPositive.lo = N3.frac (35415358287691237846773587704584213861728776829734211294637097503067403053020052624851657999451517960272962519889588038894552404662168075573436522043111107393022779) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5ceb1504a95e34b2
  have hBridge10 : q11EdgeS001G018082E2AtanPositive.hi = N3.frac (35415358287715631383362051751079626429754200915327989240896903812604143390229971359539873612781370136325372063314330410972796771766950714904205092229023198778168517) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0fb1586ed0b73997
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1451833703236 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (35415358287691237846773587704584213861728776829734211294637097503067403053020052624851657999451517960272962519889588038894552404662168075573436522043111107393022779 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17380199363141557909410590876245317198650955815496404167102549924848983082020308768501680558635155860473425801559566178977210024655728215460174936928423523337109504 rfl
  have hInt13 : (35415358287691237846773587704584213861728776829734211294637097503067403053020052624851657999451517960272962519889588038894552404662168075573436522043111107393022779 : Int) * 1099511627776 < ((1451833703236 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9440777552024127756212892250592065354916091940001266100088521632448698721709004578040523041770536400439355744530323600747951349335959714002609063071576476662890495 rfl
  have hBridge14 : (rdn q11EdgeS001G018082E2AtanPositive.lo) = N3.frac (1451833703236) 1099511627776 := root129_rdn_cert (1451833703236 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1451833703238 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (35415358287715631383362051751079626429754200915327989240896903812604143390229971359539873612781370136325372063314330410972796771766950714904205092229023198778168517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17380199569571389829609928535730301149015049249608620301128159010268191468009220279123446663070006577496087532659592510934516775902910172249697479050480458705928191 rfl
  have hInt17 : (35415358287715631383362051751079626429754200915327989240896903812604143390229971359539873612781370136325372063314330410972796771766950714904205092229023198778168517 : Int) * 1099511627776 ≤ (1451833703238 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9440777345594295836013554591107081404551998505889049966062912547029490335720093067418756937335685683416694013430297268790644598088777757213086520949519541294071808 rfl
  have hBridge18 : (rup q11EdgeS001G018082E2AtanPositive.hi) = N3.frac (1451833703238) 1099511627776 := root129_rup_cert (1451833703238 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G018082E2AtanValue.lo = N3.frac (362958425809) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G018082E2AtanValue.hi = N3.frac (725916851619) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1451833703236 : Int) * 274877906944 = (362958425809 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G018082E2AtanPositive.lo) = q11EdgeS001G018082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1451833703238 : Int) * 549755813888 = (725916851619 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G018082E2AtanPositive.hi) = q11EdgeS001G018082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G018082E2 : EV := ⟨⟨((-340553905523 : Rat) / 549755813888), ((-340553905375 : Rat) / 549755813888)⟩, ⟨((-1938397573365 : Rat) / 2199023255552), ((-242299696487 : Rat) / 274877906944)⟩, ⟨((362958425809 : Rat) / 274877906944), ((725916851619 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G018082E2AtU_exact : edge q11EdgeS001G018082E2U q11EdgeS001G018082Y = q11EdgeS001G018082E2 := by
  refine q11Edge082_exact q11EdgeS001G018082E2U q11EdgeS001G018082Y q11EdgeS001G018082E2LogArgument q11EdgeS001G018082E2AtanArgument q11EdgeS001G018082E2LogValue q11EdgeS001G018082E2AtanValue q11EdgeS001G018082E2
    q11EdgeS001G018082E2LogArgument_exact q11EdgeS001G018082E2AtanArgument_exact q11EdgeS001G018082E2LogValue_exact q11EdgeS001G018082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082E2U = N3.frac (2010326771443455953921) (5010079633781296645000) := rfl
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
  have hInt18 : (0 : Int) * 5010079633781296645000 ≤ (2010326771443455953921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2010326771443455953921 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G018082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002015926756259329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002015926756259328 rfl
  have hInt22 : (0 : Int) * 1002015926756259329 ≤ (102818877170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102818877170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G018082E2LogValue.lo = N3.frac (-1938397573365) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G018082E2LogValue.hi = N3.frac (-242299696487) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1938397573365 : Int) * (2199023255552 : Int) = (-1938397573365 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082E2LogValue.lo) = N3.frac (-1938397573365) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-242299696487 : Int) * (274877906944 : Int) = (-242299696487 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082E2LogValue.hi) = N3.frac (-242299696487) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G018082E2AtanValue.lo = N3.frac (362958425809) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G018082E2AtanValue.hi = N3.frac (725916851619) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1938397573365 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4137420828917 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4137420828917) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2010326771443455953921 : Int) * (-4137420828917 : Int) * (11017281626852518864255755223040000 : Int) = (-8317567857099619937467002776333557 : Int) * 5010079633781296645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082E2LogValue.lo) - (1 : Rat))) = N3.frac (-8317567857099619937467002776333557) (11017281626852518864255755223040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2151812817744632590674952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (102818877170000000 : Int) * (362958425809 : Int) * (2151812817744632590674952192 : Int) = (291554514070876006879140625 : Int) * 1002015926756259329 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G018082Y * q11EdgeS001G018082E2AtanValue.lo) = N3.frac (291554514070876006879140625) (2151812817744632590674952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2151812817744632590674952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8317567857099619937467002776333557 : Int) * 2151812817744632590674952192 + (291554514070876006879140625 : Int) * 11017281626852518864255755223040000) * (11017281626852518864255755223040000 : Int) = (-6824808745056734782245802776333557 : Int) * 11017281626852518864255755223040000 * 2151812817744632590674952192 := rfl
  have hBridge57 : ((q11EdgeS001G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082E2AtanValue.lo)) = N3.frac (-6824808745056734782245802776333557) (11017281626852518864255755223040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-242299696487 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-517177603431 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082E2LogValue.hi) - (1 : Rat)) = N3.frac (-517177603431) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1377160203356564858031969402880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2010326771443455953921 : Int) * (-517177603431 : Int) * (1377160203356564858031969402880000 : Int) = (-1039695981768306238777070747502951 : Int) * 5010079633781296645000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082E2LogValue.hi) - (1 : Rat))) = N3.frac (-1039695981768306238777070747502951) (1377160203356564858031969402880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4303625635489265181349904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (102818877170000000 : Int) * (725916851619 : Int) * (4303625635489265181349904384 : Int) = (583109028142555286236171875 : Int) * 1002015926756259329 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G018082Y * q11EdgeS001G018082E2AtanValue.hi) = N3.frac (583109028142555286236171875) (4303625635489265181349904384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1377160203356564858031969402880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4303625635489265181349904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1377160203356564858031969402880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1039695981768306238777070747502951 : Int) * 4303625635489265181349904384 + (583109028142555286236171875 : Int) * 1377160203356564858031969402880000) * (1377160203356564858031969402880000 : Int) = (-853101092762688547181495747502951 : Int) * 1377160203356564858031969402880000 * 4303625635489265181349904384 := rfl
  have hBridge77 : ((q11EdgeS001G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082E2AtanValue.hi)) = N3.frac (-853101092762688547181495747502951) (1377160203356564858031969402880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11017281626852518864255755223040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-681107811046 : Int) * 11017281626852518864255755223040000 ≤ (-6824808745056734782245802776333557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5622644406059936321986599497760768 rfl
  have hInt80 : (-6824808745056734782245802776333557 : Int) * 1099511627776 < ((-681107811046 : Int)+1) * 11017281626852518864255755223040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5394637220792582542269155725279231 rfl
  have hBridge81 : (rdn ((q11EdgeS001G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082E2AtanValue.lo))) = N3.frac (-681107811046) 1099511627776 := root129_rdn_cert (-681107811046 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1377160203356564858031969402880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-681107810750 : Int)-1) * 1377160203356564858031969402880000 < (-853101092762688547181495747502951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 603794908256832121221972989313023 rfl
  have hInt84 : (-853101092762688547181495747502951 : Int) * 1099511627776 ≤ (-681107810750 : Int) * 1377160203356564858031969402880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 773365295099732736809996413566976 rfl
  have hBridge85 : (rup ((q11EdgeS001G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082E2AtanValue.hi))) = N3.frac (-681107810750) 1099511627776 := root129_rup_cert (-681107810750 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G018082E2.g.lo = N3.frac (-340553905523) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-681107811046 : Int) * 549755813888 = (-340553905523 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082E2AtanValue.lo))) = q11EdgeS001G018082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G018082E2.g.hi = N3.frac (-340553905375) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-681107810750 : Int) * 549755813888 = (-340553905375 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082E2AtanValue.hi))) = q11EdgeS001G018082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G018082E2.l.lo = N3.frac (-1938397573365) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1938397573365 : Int) * 2199023255552 = (-1938397573365 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082E2LogValue.lo) = q11EdgeS001G018082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G018082E2.l.hi = N3.frac (-242299696487) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-242299696487 : Int) * 274877906944 = (-242299696487 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082E2LogValue.hi) = q11EdgeS001G018082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G018082E2.a.lo = N3.frac (362958425809) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (362958425809 : Int) * 274877906944 = (362958425809 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G018082E2AtanValue.lo = q11EdgeS001G018082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G018082E2.a.hi = N3.frac (725916851619) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (725916851619 : Int) * 549755813888 = (725916851619 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G018082E2AtanValue.hi = q11EdgeS001G018082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G018082E2_exact : edge (q11EdgeS001G018082X - 2) q11EdgeS001G018082Y = q11EdgeS001G018082E2 := by
  rw [q11EdgeS001G018082E2U_exact]
  exact q11EdgeS001G018082E2AtU_exact

end Li2Lean.P0.Q11Data
end
