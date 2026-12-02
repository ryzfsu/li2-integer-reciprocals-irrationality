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
def q11EdgeS001G018082P06U : Rat := ((7020406405224752598921 : Rat) / 5010079633781296645000)
def q11EdgeS001G018082P06LogArgument : Rat := ((49550399132083221875283782708731743890364241 : Rat) / 25100897936830131506501887017488256025000000)
def q11EdgeS001G018082P06AtanArgument : Rat := ((7020406405224752598921 : Rat) / 514094385850000000000)
theorem q11EdgeS001G018082P06U_exact : q11EdgeS001G018082X - pinnedEdge 6 = q11EdgeS001G018082P06U := by
  have hBridge1 : q11EdgeS001G018082X = N3.frac (12030486039006049243921) (5010079633781296645000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030486039006049243921 : Int) * 32 - (32 : Int) * 5010079633781296645000) * (5010079633781296645000 : Int) = (7020406405224752598921 : Int) * 5010079633781296645000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G018082X - pinnedEdge 6) = N3.frac (7020406405224752598921) (5010079633781296645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G018082P06U = N3.frac (7020406405224752598921) (5010079633781296645000) := rfl
  have hInt9 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7020406405224752598921 : Int) * 5010079633781296645000 = (7020406405224752598921 : Int) * 5010079633781296645000 := rfl
  have hBridge12 : (q11EdgeS001G018082X - pinnedEdge 6) = q11EdgeS001G018082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G018082P06LogArgument_exact : q11EdgeS001G018082P06U ^ 2 + q11EdgeS001G018082Y ^ 2 = q11EdgeS001G018082P06LogArgument := by
  have hBridge1 : q11EdgeS001G018082P06U = N3.frac (7020406405224752598921) (5010079633781296645000) := rfl
  have hInt2 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7020406405224752598921 : Int) * (7020406405224752598921 : Int) * (25100897936830131506501887017488256025000000 : Int) = (49286106094520733195061282708731743890364241 : Int) * 5010079633781296645000 * 5010079633781296645000 := rfl
  have hBridge6 : (q11EdgeS001G018082P06U * q11EdgeS001G018082P06U) = N3.frac (49286106094520733195061282708731743890364241) (25100897936830131506501887017488256025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P06U ^ 2) = (q11EdgeS001G018082P06U * q11EdgeS001G018082P06U) := pow_two q11EdgeS001G018082P06U
  have hBridge8 : (q11EdgeS001G018082P06U ^ 2) = N3.frac (49286106094520733195061282708731743890364241) (25100897936830131506501887017488256025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((49286106094520733195061282708731743890364241 : Int) * 1004035917473205260260075480699530241 + (10571721502499547208900000000000000 : Int) * 25100897936830131506501887017488256025000000) * (25100897936830131506501887017488256025000000 : Int) = (49550399132083221875283782708731743890364241 : Int) * 25100897936830131506501887017488256025000000 * 1004035917473205260260075480699530241 := rfl
  have hBridge21 : ((q11EdgeS001G018082P06U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = N3.frac (49550399132083221875283782708731743890364241) (25100897936830131506501887017488256025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G018082P06LogArgument = N3.frac (49550399132083221875283782708731743890364241) (25100897936830131506501887017488256025000000) := rfl
  have hInt23 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49550399132083221875283782708731743890364241 : Int) * 25100897936830131506501887017488256025000000 = (49550399132083221875283782708731743890364241 : Int) * 25100897936830131506501887017488256025000000 := rfl
  have hBridge26 : ((q11EdgeS001G018082P06U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = q11EdgeS001G018082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G018082P06AtanArgument_exact : q11EdgeS001G018082P06U / q11EdgeS001G018082Y = q11EdgeS001G018082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G018082P06U = N3.frac (7020406405224752598921) (5010079633781296645000) := rfl
  have hBridge2 : q11EdgeS001G018082Y = N3.frac (102818877170000000) (1002015926756259329) := rfl
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102818877170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7020406405224752598921 : Int) * 1002015926756259329 * (514094385850000000000 : Int) = (7020406405224752598921 : Int) * 5010079633781296645000 * (102818877170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G018082P06U / q11EdgeS001G018082Y) = N3.frac (7020406405224752598921) (514094385850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G018082P06AtanArgument = N3.frac (7020406405224752598921) (514094385850000000000) := rfl
  have hInt10 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7020406405224752598921 : Int) * 514094385850000000000 = (7020406405224752598921 : Int) * 514094385850000000000 := rfl
  have hBridge13 : (q11EdgeS001G018082P06U / q11EdgeS001G018082Y) = q11EdgeS001G018082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G018082P06LogK : Int := 1
def q11EdgeS001G018082P06LogDown : Rat := ((542622420757 : Rat) / 549755813888)
def q11EdgeS001G018082P06LogUp : Rat := ((1085244841515 : Rat) / 1099511627776)
def q11EdgeS001G018082P06LogY : Rat := ((-7133393131 : Rat) / 1092378234645)
theorem q11EdgeS001G018082P06LogK_exact : logRed q11EdgeS001G018082P06LogArgument = q11EdgeS001G018082P06LogK := by
  have hBridge1 : q11EdgeS001G018082P06LogArgument = N3.frac (49550399132083221875283782708731743890364241) (25100897936830131506501887017488256025000000) := rfl
  have hInt2 : (25100897936830131506501887017488256025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7363270390539645339762072507974349542250639 : Int) * 49550399132083221875283782708731743890364241 + (14535455571625068775535311088424410838284185 : Int) * 25100897936830131506501887017488256025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G018082P06LogArgument.num = (49550399132083221875283782708731743890364241 : Int) ∧ q11EdgeS001G018082P06LogArgument.den = (25100897936830131506501887017488256025000000 : Nat) := N3.canonical hInt2 (-7363270390539645339762072507974349542250639) (14535455571625068775535311088424410838284185) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49550399132083221875283782708731743890364241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49550399132083221875283782708731743890364241 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49550399132083221875283782708731743890364241 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25100897936830131506501887017488256025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25100897936830131506501887017488256025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25100897936830131506501887017488256025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50201795873660263013003774034976512050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49550399132083221875283782708731743890364241 : Int) * 1 * (50201795873660263013003774034976512050000000 : Int) = (49550399132083221875283782708731743890364241 : Int) * 25100897936830131506501887017488256025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G018082P06LogArgument / pow2z (1 : Int)) = N3.frac (49550399132083221875283782708731743890364241) (50201795873660263013003774034976512050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50201795873660263013003774034976512050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50201795873660263013003774034976512049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49550399132083221875283782708731743890364241 : Int) * 3 ≤ (4 : Int) * 50201795873660263013003774034976512050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52155986098391386426163748013710816528907277 rfl
  have hBridge42 : (q11EdgeS001G018082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50201795873660263013003774034976512050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50201795873660263013003774034976512049999999 rfl
  have hInt45 : (2 : Int) * 50201795873660263013003774034976512050000000 ≤ (49550399132083221875283782708731743890364241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48247605648929139599843800056242207571092723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G018082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G018082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G018082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49550399132083221875283782708731743890364241 : Int) - (Nat.log2 25100897936830131506501887017488256025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G018082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G018082P06LogDown_exact : rdn (q11EdgeS001G018082P06LogArgument / pow2z q11EdgeS001G018082P06LogK) = q11EdgeS001G018082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G018082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G018082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P06LogArgument = N3.frac (49550399132083221875283782708731743890364241) (25100897936830131506501887017488256025000000) := rfl
  have hInt10 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50201795873660263013003774034976512050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49550399132083221875283782708731743890364241 : Int) * 1 * (50201795873660263013003774034976512050000000 : Int) = (49550399132083221875283782708731743890364241 : Int) * 25100897936830131506501887017488256025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P06LogArgument / pow2z q11EdgeS001G018082P06LogK) = N3.frac (49550399132083221875283782708731743890364241) (50201795873660263013003774034976512050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50201795873660263013003774034976512050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1085244841514 : Int) * 50201795873660263013003774034976512050000000 ≤ (49550399132083221875283782708731743890364241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38709609365006314340369101002768259752758016 rfl
  have hInt18 : (49550399132083221875283782708731743890364241 : Int) * 1099511627776 < ((1085244841514 : Int)+1) * 50201795873660263013003774034976512050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11492186508653948672634673032208252297241983 rfl
  have hBridge19 : (rdn (q11EdgeS001G018082P06LogArgument / pow2z q11EdgeS001G018082P06LogK)) = N3.frac (1085244841514) 1099511627776 := root129_rdn_cert (1085244841514 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082P06LogDown = N3.frac (542622420757) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085244841514 : Int) * 549755813888 = (542622420757 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G018082P06LogArgument / pow2z q11EdgeS001G018082P06LogK)) = q11EdgeS001G018082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082P06LogUp_exact : rup (q11EdgeS001G018082P06LogArgument / pow2z q11EdgeS001G018082P06LogK) = q11EdgeS001G018082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G018082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G018082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P06LogArgument = N3.frac (49550399132083221875283782708731743890364241) (25100897936830131506501887017488256025000000) := rfl
  have hInt10 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50201795873660263013003774034976512050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49550399132083221875283782708731743890364241 : Int) * 1 * (50201795873660263013003774034976512050000000 : Int) = (49550399132083221875283782708731743890364241 : Int) * 25100897936830131506501887017488256025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P06LogArgument / pow2z q11EdgeS001G018082P06LogK) = N3.frac (49550399132083221875283782708731743890364241) (50201795873660263013003774034976512050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50201795873660263013003774034976512050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1085244841515 : Int)-1) * 50201795873660263013003774034976512050000000 < (49550399132083221875283782708731743890364241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38709609365006314340369101002768259752758015 rfl
  have hInt18 : (49550399132083221875283782708731743890364241 : Int) * 1099511627776 ≤ (1085244841515 : Int) * 50201795873660263013003774034976512050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11492186508653948672634673032208252297241984 rfl
  have hBridge19 : (rup (q11EdgeS001G018082P06LogArgument / pow2z q11EdgeS001G018082P06LogK)) = N3.frac (1085244841515) 1099511627776 := root129_rup_cert (1085244841515 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082P06LogUp = N3.frac (1085244841515) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085244841515 : Int) * 1099511627776 = (1085244841515 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G018082P06LogArgument / pow2z q11EdgeS001G018082P06LogK)) = q11EdgeS001G018082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082P06LogY_exact : logCoordinate q11EdgeS001G018082P06LogDown = q11EdgeS001G018082P06LogY := by
  have hBridge1 : q11EdgeS001G018082P06LogDown = N3.frac (542622420757) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((542622420757 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-7133393131 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G018082P06LogDown - (1 : Rat)) = N3.frac (-7133393131) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((542622420757 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1092378234645 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G018082P06LogDown + (1 : Rat)) = N3.frac (1092378234645) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-7133393131 : Int) * 549755813888 * (1092378234645 : Int) = (-7133393131 : Int) * 549755813888 * (1092378234645 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G018082P06LogDown - (1 : Rat)) / (q11EdgeS001G018082P06LogDown + (1 : Rat))) = N3.frac (-7133393131) (1092378234645) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G018082P06LogDown = ((q11EdgeS001G018082P06LogDown - (1 : Rat)) / (q11EdgeS001G018082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G018082P06LogDown = N3.frac (-7133393131) (1092378234645) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G018082P06LogY = N3.frac (-7133393131) (1092378234645) := rfl
  have hInt23 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-7133393131 : Int) * 1092378234645 = (-7133393131 : Int) * 1092378234645 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G018082P06LogDown = q11EdgeS001G018082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G018082P06LogH0 : Rat := ((186306188900711422582342910040527782323589023171828046488688707331779551570444858661474024138984798289869673815256754159932 : Rat) / 186303540661524709202813570429786947402922686001457422765416076477154918546512097084278722136900156516506177167602314453125)
def q11EdgeS001G018082P06LogH1 : Rat := ((52043307470454022866348165496372838296319867999759657274517623391020947404344709745909983869563887 : Rat) / 156125927696800995762242781993933333123970958216034175561781951012680156513185134547242223280078125)
def q11EdgeS001G018082P06LogH2 : Rat := ((26168099316918482121925856756474140574510028576978258272829793986437581792 : Rat) / 130836511279577120241543383796912598310923952548465475966195867844498703125)
def q11EdgeS001G018082P06LogH3 : Rat := ((15663876232547195150388504334470641023613222576647 : Rat) / 109643496992086478569860237092344771583288914648125)
def q11EdgeS001G018082P06LogH4 : Rat := ((1458516694496160671431636 : Rat) / 13126192282787393461036275)
def q11EdgeS001G018082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082P06LogP1 : Rat := ((50885297561397983161 : Rat) / 1193290207526126678276025)
def q11EdgeS001G018082P06LogP2 : Rat := ((2589313507912015531864663131238439551921 : Rat) / 1423941519377746474933249832368113916666089800625)
def q11EdgeS001G018082P06LogP3 : Rat := ((131757988329850141320885883065346585897982026182261943202281 : Rat) / 1699175471163339223916147841518345432609401981148902285275271010967515625)
def q11EdgeS001G018082P06LogP4 : Rat := ((6704544442255627320333694613803594710076884795530328710195351269222287254790241 : Rat) / 2027609450607805139769386779141991339272350106701742539763401961203638396275131617496652250390625)
def q11EdgeS001G018082P06LogP5 : Rat := ((341162738957794674012094992768883258190918036864356696382389782664747706838649683817213633505131801 : Rat) / 2419526502097723496140435979607622693544450467551395100849559434768245695409248014081541845933768266448132171007822265625)
def q11EdgeS001G018082P06LogP6 : Rat := ((17360167488728926032712288389995066012170487155139558592064027537439587317916103072112629192951856342483505224883602961 : Rat) / 2887197281803155846487669648304665394202352974628798866845525892754730418791934963033074510415624958565901687177326654150484357505148984619140625)
theorem q11EdgeS001G018082P06LogH6_exact : hsum (q11EdgeS001G018082P06LogY ^ 2) 6 0 = q11EdgeS001G018082P06LogH6 := by
  have hBridge1 : q11EdgeS001G018082P06LogY = N3.frac (-7133393131) (1092378234645) := rfl
  have hInt2 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7133393131 : Int) * (-7133393131 : Int) * (1193290207526126678276025 : Int) = (50885297561397983161 : Int) * 1092378234645 * 1092378234645 := rfl
  have hBridge6 : (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogY) = N3.frac (50885297561397983161) (1193290207526126678276025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P06LogY ^ 2) = (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogY) := pow_two q11EdgeS001G018082P06LogY
  have hBridge8 : (q11EdgeS001G018082P06LogY ^ 2) = N3.frac (50885297561397983161) (1193290207526126678276025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G018082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G018082P06LogH5_exact : hsum (q11EdgeS001G018082P06LogY ^ 2) 5 1 = q11EdgeS001G018082P06LogH5 := by
  have hBridge1 : q11EdgeS001G018082P06LogY = N3.frac (-7133393131) (1092378234645) := rfl
  have hInt2 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7133393131 : Int) * (-7133393131 : Int) * (1193290207526126678276025 : Int) = (50885297561397983161 : Int) * 1092378234645 * 1092378234645 := rfl
  have hBridge6 : (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogY) = N3.frac (50885297561397983161) (1193290207526126678276025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P06LogY ^ 2) = (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogY) := pow_two q11EdgeS001G018082P06LogY
  have hBridge8 : (q11EdgeS001G018082P06LogY ^ 2) = N3.frac (50885297561397983161) (1193290207526126678276025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (50885297561397983161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1193290207526126678276025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G018082P06LogY ^ 2) * q11EdgeS001G018082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082P06LogY ^ 2) * q11EdgeS001G018082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082P06LogY ^ 2) * q11EdgeS001G018082P06LogH6)) = q11EdgeS001G018082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P06LogY ^ 2) 5 0 q11EdgeS001G018082P06LogH6 q11EdgeS001G018082P06LogH5 q11EdgeS001G018082P06LogH6_exact hBridge32
theorem q11EdgeS001G018082P06LogH4_exact : hsum (q11EdgeS001G018082P06LogY ^ 2) 4 2 = q11EdgeS001G018082P06LogH4 := by
  have hBridge1 : q11EdgeS001G018082P06LogY = N3.frac (-7133393131) (1092378234645) := rfl
  have hInt2 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7133393131 : Int) * (-7133393131 : Int) * (1193290207526126678276025 : Int) = (50885297561397983161 : Int) * 1092378234645 * 1092378234645 := rfl
  have hBridge6 : (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogY) = N3.frac (50885297561397983161) (1193290207526126678276025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P06LogY ^ 2) = (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogY) := pow_two q11EdgeS001G018082P06LogY
  have hBridge8 : (q11EdgeS001G018082P06LogY ^ 2) = N3.frac (50885297561397983161) (1193290207526126678276025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P06LogH4 = N3.frac (1458516694496160671431636) (13126192282787393461036275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13126192282787393461036275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (50885297561397983161 : Int) * (1 : Int) * (13126192282787393461036275 : Int) = (50885297561397983161 : Int) * 1193290207526126678276025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G018082P06LogY ^ 2) * q11EdgeS001G018082P06LogH5) = N3.frac (50885297561397983161) (13126192282787393461036275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13126192282787393461036275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13126192282787393461036275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13126192282787393461036275 + (50885297561397983161 : Int) * 9) * (13126192282787393461036275 : Int) = (1458516694496160671431636 : Int) * 9 * 13126192282787393461036275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082P06LogY ^ 2) * q11EdgeS001G018082P06LogH5)) = N3.frac (1458516694496160671431636) (13126192282787393461036275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13126192282787393461036275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13126192282787393461036275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1458516694496160671431636 : Int) * 13126192282787393461036275 = (1458516694496160671431636 : Int) * 13126192282787393461036275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082P06LogY ^ 2) * q11EdgeS001G018082P06LogH5)) = q11EdgeS001G018082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P06LogY ^ 2) 4 1 q11EdgeS001G018082P06LogH5 q11EdgeS001G018082P06LogH4 q11EdgeS001G018082P06LogH5_exact hBridge32
theorem q11EdgeS001G018082P06LogH3_exact : hsum (q11EdgeS001G018082P06LogY ^ 2) 3 3 = q11EdgeS001G018082P06LogH3 := by
  have hBridge1 : q11EdgeS001G018082P06LogY = N3.frac (-7133393131) (1092378234645) := rfl
  have hInt2 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7133393131 : Int) * (-7133393131 : Int) * (1193290207526126678276025 : Int) = (50885297561397983161 : Int) * 1092378234645 * 1092378234645 := rfl
  have hBridge6 : (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogY) = N3.frac (50885297561397983161) (1193290207526126678276025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P06LogY ^ 2) = (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogY) := pow_two q11EdgeS001G018082P06LogY
  have hBridge8 : (q11EdgeS001G018082P06LogY ^ 2) = N3.frac (50885297561397983161) (1193290207526126678276025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P06LogH3 = N3.frac (15663876232547195150388504334470641023613222576647) (109643496992086478569860237092344771583288914648125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P06LogH4 = N3.frac (1458516694496160671431636) (13126192282787393461036275) := rfl
  have hInt19 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13126192282787393461036275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15663356713155211224265748156049253083326987806875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (50885297561397983161 : Int) * (1458516694496160671431636 : Int) * (15663356713155211224265748156049253083326987806875 : Int) = (74217055997703731822311203055420040890681396 : Int) * 1193290207526126678276025 * 13126192282787393461036275 := rfl
  have hBridge23 : ((q11EdgeS001G018082P06LogY ^ 2) * q11EdgeS001G018082P06LogH4) = N3.frac (74217055997703731822311203055420040890681396) (15663356713155211224265748156049253083326987806875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15663356713155211224265748156049253083326987806875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109643496992086478569860237092344771583288914648125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15663356713155211224265748156049253083326987806875 + (74217055997703731822311203055420040890681396 : Int) * 7) * (109643496992086478569860237092344771583288914648125 : Int) = (15663876232547195150388504334470641023613222576647 : Int) * 7 * 15663356713155211224265748156049253083326987806875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082P06LogY ^ 2) * q11EdgeS001G018082P06LogH4)) = N3.frac (15663876232547195150388504334470641023613222576647) (109643496992086478569860237092344771583288914648125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109643496992086478569860237092344771583288914648125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109643496992086478569860237092344771583288914648125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15663876232547195150388504334470641023613222576647 : Int) * 109643496992086478569860237092344771583288914648125 = (15663876232547195150388504334470641023613222576647 : Int) * 109643496992086478569860237092344771583288914648125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082P06LogY ^ 2) * q11EdgeS001G018082P06LogH4)) = q11EdgeS001G018082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P06LogY ^ 2) 3 2 q11EdgeS001G018082P06LogH4 q11EdgeS001G018082P06LogH3 q11EdgeS001G018082P06LogH4_exact hBridge32
theorem q11EdgeS001G018082P06LogH2_exact : hsum (q11EdgeS001G018082P06LogY ^ 2) 2 4 = q11EdgeS001G018082P06LogH2 := by
  have hBridge1 : q11EdgeS001G018082P06LogY = N3.frac (-7133393131) (1092378234645) := rfl
  have hInt2 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7133393131 : Int) * (-7133393131 : Int) * (1193290207526126678276025 : Int) = (50885297561397983161 : Int) * 1092378234645 * 1092378234645 := rfl
  have hBridge6 : (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogY) = N3.frac (50885297561397983161) (1193290207526126678276025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P06LogY ^ 2) = (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogY) := pow_two q11EdgeS001G018082P06LogY
  have hBridge8 : (q11EdgeS001G018082P06LogY ^ 2) = N3.frac (50885297561397983161) (1193290207526126678276025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P06LogH2 = N3.frac (26168099316918482121925856756474140574510028576978258272829793986437581792) (130836511279577120241543383796912598310923952548465475966195867844498703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P06LogH3 = N3.frac (15663876232547195150388504334470641023613222576647) (109643496992086478569860237092344771583288914648125) := rfl
  have hInt19 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (109643496992086478569860237092344771583288914648125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130836511279577120241543383796912598310923952548465475966195867844498703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (50885297561397983161 : Int) * (15663876232547195150388504334470641023613222576647 : Int) * (130836511279577120241543383796912598310923952548465475966195867844498703125 : Int) = (797061003058073617179997091620912325238067285163079590620417537841167 : Int) * 1193290207526126678276025 * 109643496992086478569860237092344771583288914648125 := rfl
  have hBridge23 : ((q11EdgeS001G018082P06LogY ^ 2) * q11EdgeS001G018082P06LogH3) = N3.frac (797061003058073617179997091620912325238067285163079590620417537841167) (130836511279577120241543383796912598310923952548465475966195867844498703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130836511279577120241543383796912598310923952548465475966195867844498703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130836511279577120241543383796912598310923952548465475966195867844498703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 130836511279577120241543383796912598310923952548465475966195867844498703125 + (797061003058073617179997091620912325238067285163079590620417537841167 : Int) * 5) * (130836511279577120241543383796912598310923952548465475966195867844498703125 : Int) = (26168099316918482121925856756474140574510028576978258272829793986437581792 : Int) * 5 * 130836511279577120241543383796912598310923952548465475966195867844498703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082P06LogY ^ 2) * q11EdgeS001G018082P06LogH3)) = N3.frac (26168099316918482121925856756474140574510028576978258272829793986437581792) (130836511279577120241543383796912598310923952548465475966195867844498703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130836511279577120241543383796912598310923952548465475966195867844498703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130836511279577120241543383796912598310923952548465475966195867844498703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26168099316918482121925856756474140574510028576978258272829793986437581792 : Int) * 130836511279577120241543383796912598310923952548465475966195867844498703125 = (26168099316918482121925856756474140574510028576978258272829793986437581792 : Int) * 130836511279577120241543383796912598310923952548465475966195867844498703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082P06LogY ^ 2) * q11EdgeS001G018082P06LogH3)) = q11EdgeS001G018082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P06LogY ^ 2) 2 3 q11EdgeS001G018082P06LogH3 q11EdgeS001G018082P06LogH2 q11EdgeS001G018082P06LogH3_exact hBridge32
theorem q11EdgeS001G018082P06LogH1_exact : hsum (q11EdgeS001G018082P06LogY ^ 2) 1 5 = q11EdgeS001G018082P06LogH1 := by
  have hBridge1 : q11EdgeS001G018082P06LogY = N3.frac (-7133393131) (1092378234645) := rfl
  have hInt2 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7133393131 : Int) * (-7133393131 : Int) * (1193290207526126678276025 : Int) = (50885297561397983161 : Int) * 1092378234645 * 1092378234645 := rfl
  have hBridge6 : (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogY) = N3.frac (50885297561397983161) (1193290207526126678276025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P06LogY ^ 2) = (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogY) := pow_two q11EdgeS001G018082P06LogY
  have hBridge8 : (q11EdgeS001G018082P06LogY ^ 2) = N3.frac (50885297561397983161) (1193290207526126678276025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P06LogH1 = N3.frac (52043307470454022866348165496372838296319867999759657274517623391020947404344709745909983869563887) (156125927696800995762242781993933333123970958216034175561781951012680156513185134547242223280078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P06LogH2 = N3.frac (26168099316918482121925856756474140574510028576978258272829793986437581792) (130836511279577120241543383796912598310923952548465475966195867844498703125) := rfl
  have hInt19 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130836511279577120241543383796912598310923952548465475966195867844498703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (156125927696800995762242781993933333123970958216034175561781951012680156513185134547242223280078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (50885297561397983161 : Int) * (26168099316918482121925856756474140574510028576978258272829793986437581792 : Int) * (156125927696800995762242781993933333123970958216034175561781951012680156513185134547242223280078125 : Int) = (1331571520357612267238165061727254996215261081598753923639720127561899949664896829242776204512 : Int) * 1193290207526126678276025 * 130836511279577120241543383796912598310923952548465475966195867844498703125 := rfl
  have hBridge23 : ((q11EdgeS001G018082P06LogY ^ 2) * q11EdgeS001G018082P06LogH2) = N3.frac (1331571520357612267238165061727254996215261081598753923639720127561899949664896829242776204512) (156125927696800995762242781993933333123970958216034175561781951012680156513185134547242223280078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (156125927696800995762242781993933333123970958216034175561781951012680156513185134547242223280078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (156125927696800995762242781993933333123970958216034175561781951012680156513185134547242223280078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 156125927696800995762242781993933333123970958216034175561781951012680156513185134547242223280078125 + (1331571520357612267238165061727254996215261081598753923639720127561899949664896829242776204512 : Int) * 3) * (156125927696800995762242781993933333123970958216034175561781951012680156513185134547242223280078125 : Int) = (52043307470454022866348165496372838296319867999759657274517623391020947404344709745909983869563887 : Int) * 3 * 156125927696800995762242781993933333123970958216034175561781951012680156513185134547242223280078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082P06LogY ^ 2) * q11EdgeS001G018082P06LogH2)) = N3.frac (52043307470454022866348165496372838296319867999759657274517623391020947404344709745909983869563887) (156125927696800995762242781993933333123970958216034175561781951012680156513185134547242223280078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (156125927696800995762242781993933333123970958216034175561781951012680156513185134547242223280078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (156125927696800995762242781993933333123970958216034175561781951012680156513185134547242223280078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52043307470454022866348165496372838296319867999759657274517623391020947404344709745909983869563887 : Int) * 156125927696800995762242781993933333123970958216034175561781951012680156513185134547242223280078125 = (52043307470454022866348165496372838296319867999759657274517623391020947404344709745909983869563887 : Int) * 156125927696800995762242781993933333123970958216034175561781951012680156513185134547242223280078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082P06LogY ^ 2) * q11EdgeS001G018082P06LogH2)) = q11EdgeS001G018082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P06LogY ^ 2) 1 4 q11EdgeS001G018082P06LogH2 q11EdgeS001G018082P06LogH1 q11EdgeS001G018082P06LogH2_exact hBridge32
theorem q11EdgeS001G018082P06LogH0_exact : hsum (q11EdgeS001G018082P06LogY ^ 2) 0 6 = q11EdgeS001G018082P06LogH0 := by
  have hBridge1 : q11EdgeS001G018082P06LogY = N3.frac (-7133393131) (1092378234645) := rfl
  have hInt2 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7133393131 : Int) * (-7133393131 : Int) * (1193290207526126678276025 : Int) = (50885297561397983161 : Int) * 1092378234645 * 1092378234645 := rfl
  have hBridge6 : (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogY) = N3.frac (50885297561397983161) (1193290207526126678276025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P06LogY ^ 2) = (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogY) := pow_two q11EdgeS001G018082P06LogY
  have hBridge8 : (q11EdgeS001G018082P06LogY ^ 2) = N3.frac (50885297561397983161) (1193290207526126678276025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P06LogH0 = N3.frac (186306188900711422582342910040527782323589023171828046488688707331779551570444858661474024138984798289869673815256754159932) (186303540661524709202813570429786947402922686001457422765416076477154918546512097084278722136900156516506177167602314453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P06LogH1 = N3.frac (52043307470454022866348165496372838296319867999759657274517623391020947404344709745909983869563887) (156125927696800995762242781993933333123970958216034175561781951012680156513185134547242223280078125) := rfl
  have hInt19 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (156125927696800995762242781993933333123970958216034175561781951012680156513185134547242223280078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (186303540661524709202813570429786947402922686001457422765416076477154918546512097084278722136900156516506177167602314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (50885297561397983161 : Int) * (52043307470454022866348165496372838296319867999759657274517623391020947404344709745909983869563887 : Int) * (186303540661524709202813570429786947402922686001457422765416076477154918546512097084278722136900156516506177167602314453125 : Int) = (2648239186713379529339610740834920666337170370623723272630854624633023932761577195302002084641773363496647654439706807 : Int) * 1193290207526126678276025 * 156125927696800995762242781993933333123970958216034175561781951012680156513185134547242223280078125 := rfl
  have hBridge23 : ((q11EdgeS001G018082P06LogY ^ 2) * q11EdgeS001G018082P06LogH1) = N3.frac (2648239186713379529339610740834920666337170370623723272630854624633023932761577195302002084641773363496647654439706807) (186303540661524709202813570429786947402922686001457422765416076477154918546512097084278722136900156516506177167602314453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186303540661524709202813570429786947402922686001457422765416076477154918546512097084278722136900156516506177167602314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (186303540661524709202813570429786947402922686001457422765416076477154918546512097084278722136900156516506177167602314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 186303540661524709202813570429786947402922686001457422765416076477154918546512097084278722136900156516506177167602314453125 + (2648239186713379529339610740834920666337170370623723272630854624633023932761577195302002084641773363496647654439706807 : Int) * 1) * (186303540661524709202813570429786947402922686001457422765416076477154918546512097084278722136900156516506177167602314453125 : Int) = (186306188900711422582342910040527782323589023171828046488688707331779551570444858661474024138984798289869673815256754159932 : Int) * 1 * 186303540661524709202813570429786947402922686001457422765416076477154918546512097084278722136900156516506177167602314453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082P06LogY ^ 2) * q11EdgeS001G018082P06LogH1)) = N3.frac (186306188900711422582342910040527782323589023171828046488688707331779551570444858661474024138984798289869673815256754159932) (186303540661524709202813570429786947402922686001457422765416076477154918546512097084278722136900156516506177167602314453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (186303540661524709202813570429786947402922686001457422765416076477154918546512097084278722136900156516506177167602314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (186303540661524709202813570429786947402922686001457422765416076477154918546512097084278722136900156516506177167602314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (186306188900711422582342910040527782323589023171828046488688707331779551570444858661474024138984798289869673815256754159932 : Int) * 186303540661524709202813570429786947402922686001457422765416076477154918546512097084278722136900156516506177167602314453125 = (186306188900711422582342910040527782323589023171828046488688707331779551570444858661474024138984798289869673815256754159932 : Int) * 186303540661524709202813570429786947402922686001457422765416076477154918546512097084278722136900156516506177167602314453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082P06LogY ^ 2) * q11EdgeS001G018082P06LogH1)) = q11EdgeS001G018082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P06LogY ^ 2) 0 5 q11EdgeS001G018082P06LogH1 q11EdgeS001G018082P06LogH0 q11EdgeS001G018082P06LogH1_exact hBridge32
theorem q11EdgeS001G018082P06LogP0_exact : (q11EdgeS001G018082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G018082P06LogP0 := by
  have hBridge1 : q11EdgeS001G018082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G018082P06LogP1_exact : (q11EdgeS001G018082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G018082P06LogP1 := by
  have hBridge1 : q11EdgeS001G018082P06LogP1 = N3.frac (50885297561397983161) (1193290207526126678276025) := rfl
  have hBridge2 : q11EdgeS001G018082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082P06LogY = N3.frac (-7133393131) (1092378234645) := rfl
  have hInt4 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7133393131 : Int) * (-7133393131 : Int) * (1193290207526126678276025 : Int) = (50885297561397983161 : Int) * 1092378234645 * 1092378234645 := rfl
  have hBridge8 : (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogY) = N3.frac (50885297561397983161) (1193290207526126678276025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P06LogY ^ 2) = (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogY) := pow_two q11EdgeS001G018082P06LogY
  have hBridge10 : (q11EdgeS001G018082P06LogY ^ 2) = N3.frac (50885297561397983161) (1193290207526126678276025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (50885297561397983161 : Int) * (1193290207526126678276025 : Int) = (50885297561397983161 : Int) * 1 * 1193290207526126678276025 := rfl
  have hBridge15 : (q11EdgeS001G018082P06LogP0 * (q11EdgeS001G018082P06LogY ^ 2)) = N3.frac (50885297561397983161) (1193290207526126678276025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50885297561397983161 : Int) * 1193290207526126678276025 = (50885297561397983161 : Int) * 1193290207526126678276025 := rfl
  have hBridge19 : (q11EdgeS001G018082P06LogP0 * (q11EdgeS001G018082P06LogY ^ 2)) = q11EdgeS001G018082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P06LogY ^ 2) 0 q11EdgeS001G018082P06LogP0 q11EdgeS001G018082P06LogP1 q11EdgeS001G018082P06LogP0_exact hBridge19
theorem q11EdgeS001G018082P06LogP2_exact : (q11EdgeS001G018082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G018082P06LogP2 := by
  have hBridge1 : q11EdgeS001G018082P06LogP2 = N3.frac (2589313507912015531864663131238439551921) (1423941519377746474933249832368113916666089800625) := rfl
  have hBridge2 : q11EdgeS001G018082P06LogP1 = N3.frac (50885297561397983161) (1193290207526126678276025) := rfl
  have hBridge3 : q11EdgeS001G018082P06LogY = N3.frac (-7133393131) (1092378234645) := rfl
  have hInt4 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7133393131 : Int) * (-7133393131 : Int) * (1193290207526126678276025 : Int) = (50885297561397983161 : Int) * 1092378234645 * 1092378234645 := rfl
  have hBridge8 : (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogY) = N3.frac (50885297561397983161) (1193290207526126678276025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P06LogY ^ 2) = (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogY) := pow_two q11EdgeS001G018082P06LogY
  have hBridge10 : (q11EdgeS001G018082P06LogY ^ 2) = N3.frac (50885297561397983161) (1193290207526126678276025) := hBridge9.trans hBridge8
  have hInt11 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1423941519377746474933249832368113916666089800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50885297561397983161 : Int) * (50885297561397983161 : Int) * (1423941519377746474933249832368113916666089800625 : Int) = (2589313507912015531864663131238439551921 : Int) * 1193290207526126678276025 * 1193290207526126678276025 := rfl
  have hBridge15 : (q11EdgeS001G018082P06LogP1 * (q11EdgeS001G018082P06LogY ^ 2)) = N3.frac (2589313507912015531864663131238439551921) (1423941519377746474933249832368113916666089800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1423941519377746474933249832368113916666089800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1423941519377746474933249832368113916666089800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2589313507912015531864663131238439551921 : Int) * 1423941519377746474933249832368113916666089800625 = (2589313507912015531864663131238439551921 : Int) * 1423941519377746474933249832368113916666089800625 := rfl
  have hBridge19 : (q11EdgeS001G018082P06LogP1 * (q11EdgeS001G018082P06LogY ^ 2)) = q11EdgeS001G018082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P06LogY ^ 2) 1 q11EdgeS001G018082P06LogP1 q11EdgeS001G018082P06LogP2 q11EdgeS001G018082P06LogP1_exact hBridge19
theorem q11EdgeS001G018082P06LogP3_exact : (q11EdgeS001G018082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G018082P06LogP3 := by
  have hBridge1 : q11EdgeS001G018082P06LogP3 = N3.frac (131757988329850141320885883065346585897982026182261943202281) (1699175471163339223916147841518345432609401981148902285275271010967515625) := rfl
  have hBridge2 : q11EdgeS001G018082P06LogP2 = N3.frac (2589313507912015531864663131238439551921) (1423941519377746474933249832368113916666089800625) := rfl
  have hBridge3 : q11EdgeS001G018082P06LogY = N3.frac (-7133393131) (1092378234645) := rfl
  have hInt4 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7133393131 : Int) * (-7133393131 : Int) * (1193290207526126678276025 : Int) = (50885297561397983161 : Int) * 1092378234645 * 1092378234645 := rfl
  have hBridge8 : (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogY) = N3.frac (50885297561397983161) (1193290207526126678276025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P06LogY ^ 2) = (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogY) := pow_two q11EdgeS001G018082P06LogY
  have hBridge10 : (q11EdgeS001G018082P06LogY ^ 2) = N3.frac (50885297561397983161) (1193290207526126678276025) := hBridge9.trans hBridge8
  have hInt11 : (1423941519377746474933249832368113916666089800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1699175471163339223916147841518345432609401981148902285275271010967515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2589313507912015531864663131238439551921 : Int) * (50885297561397983161 : Int) * (1699175471163339223916147841518345432609401981148902285275271010967515625 : Int) = (131757988329850141320885883065346585897982026182261943202281 : Int) * 1423941519377746474933249832368113916666089800625 * 1193290207526126678276025 := rfl
  have hBridge15 : (q11EdgeS001G018082P06LogP2 * (q11EdgeS001G018082P06LogY ^ 2)) = N3.frac (131757988329850141320885883065346585897982026182261943202281) (1699175471163339223916147841518345432609401981148902285275271010967515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1699175471163339223916147841518345432609401981148902285275271010967515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1699175471163339223916147841518345432609401981148902285275271010967515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (131757988329850141320885883065346585897982026182261943202281 : Int) * 1699175471163339223916147841518345432609401981148902285275271010967515625 = (131757988329850141320885883065346585897982026182261943202281 : Int) * 1699175471163339223916147841518345432609401981148902285275271010967515625 := rfl
  have hBridge19 : (q11EdgeS001G018082P06LogP2 * (q11EdgeS001G018082P06LogY ^ 2)) = q11EdgeS001G018082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P06LogY ^ 2) 2 q11EdgeS001G018082P06LogP2 q11EdgeS001G018082P06LogP3 q11EdgeS001G018082P06LogP2_exact hBridge19
theorem q11EdgeS001G018082P06LogP4_exact : (q11EdgeS001G018082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G018082P06LogP4 := by
  have hBridge1 : q11EdgeS001G018082P06LogP4 = N3.frac (6704544442255627320333694613803594710076884795530328710195351269222287254790241) (2027609450607805139769386779141991339272350106701742539763401961203638396275131617496652250390625) := rfl
  have hBridge2 : q11EdgeS001G018082P06LogP3 = N3.frac (131757988329850141320885883065346585897982026182261943202281) (1699175471163339223916147841518345432609401981148902285275271010967515625) := rfl
  have hBridge3 : q11EdgeS001G018082P06LogY = N3.frac (-7133393131) (1092378234645) := rfl
  have hInt4 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7133393131 : Int) * (-7133393131 : Int) * (1193290207526126678276025 : Int) = (50885297561397983161 : Int) * 1092378234645 * 1092378234645 := rfl
  have hBridge8 : (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogY) = N3.frac (50885297561397983161) (1193290207526126678276025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P06LogY ^ 2) = (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogY) := pow_two q11EdgeS001G018082P06LogY
  have hBridge10 : (q11EdgeS001G018082P06LogY ^ 2) = N3.frac (50885297561397983161) (1193290207526126678276025) := hBridge9.trans hBridge8
  have hInt11 : (1699175471163339223916147841518345432609401981148902285275271010967515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2027609450607805139769386779141991339272350106701742539763401961203638396275131617496652250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131757988329850141320885883065346585897982026182261943202281 : Int) * (50885297561397983161 : Int) * (2027609450607805139769386779141991339272350106701742539763401961203638396275131617496652250390625 : Int) = (6704544442255627320333694613803594710076884795530328710195351269222287254790241 : Int) * 1699175471163339223916147841518345432609401981148902285275271010967515625 * 1193290207526126678276025 := rfl
  have hBridge15 : (q11EdgeS001G018082P06LogP3 * (q11EdgeS001G018082P06LogY ^ 2)) = N3.frac (6704544442255627320333694613803594710076884795530328710195351269222287254790241) (2027609450607805139769386779141991339272350106701742539763401961203638396275131617496652250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2027609450607805139769386779141991339272350106701742539763401961203638396275131617496652250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2027609450607805139769386779141991339272350106701742539763401961203638396275131617496652250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6704544442255627320333694613803594710076884795530328710195351269222287254790241 : Int) * 2027609450607805139769386779141991339272350106701742539763401961203638396275131617496652250390625 = (6704544442255627320333694613803594710076884795530328710195351269222287254790241 : Int) * 2027609450607805139769386779141991339272350106701742539763401961203638396275131617496652250390625 := rfl
  have hBridge19 : (q11EdgeS001G018082P06LogP3 * (q11EdgeS001G018082P06LogY ^ 2)) = q11EdgeS001G018082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P06LogY ^ 2) 3 q11EdgeS001G018082P06LogP3 q11EdgeS001G018082P06LogP4 q11EdgeS001G018082P06LogP3_exact hBridge19
theorem q11EdgeS001G018082P06LogP5_exact : (q11EdgeS001G018082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G018082P06LogP5 := by
  have hBridge1 : q11EdgeS001G018082P06LogP5 = N3.frac (341162738957794674012094992768883258190918036864356696382389782664747706838649683817213633505131801) (2419526502097723496140435979607622693544450467551395100849559434768245695409248014081541845933768266448132171007822265625) := rfl
  have hBridge2 : q11EdgeS001G018082P06LogP4 = N3.frac (6704544442255627320333694613803594710076884795530328710195351269222287254790241) (2027609450607805139769386779141991339272350106701742539763401961203638396275131617496652250390625) := rfl
  have hBridge3 : q11EdgeS001G018082P06LogY = N3.frac (-7133393131) (1092378234645) := rfl
  have hInt4 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7133393131 : Int) * (-7133393131 : Int) * (1193290207526126678276025 : Int) = (50885297561397983161 : Int) * 1092378234645 * 1092378234645 := rfl
  have hBridge8 : (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogY) = N3.frac (50885297561397983161) (1193290207526126678276025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P06LogY ^ 2) = (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogY) := pow_two q11EdgeS001G018082P06LogY
  have hBridge10 : (q11EdgeS001G018082P06LogY ^ 2) = N3.frac (50885297561397983161) (1193290207526126678276025) := hBridge9.trans hBridge8
  have hInt11 : (2027609450607805139769386779141991339272350106701742539763401961203638396275131617496652250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2419526502097723496140435979607622693544450467551395100849559434768245695409248014081541845933768266448132171007822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6704544442255627320333694613803594710076884795530328710195351269222287254790241 : Int) * (50885297561397983161 : Int) * (2419526502097723496140435979607622693544450467551395100849559434768245695409248014081541845933768266448132171007822265625 : Int) = (341162738957794674012094992768883258190918036864356696382389782664747706838649683817213633505131801 : Int) * 2027609450607805139769386779141991339272350106701742539763401961203638396275131617496652250390625 * 1193290207526126678276025 := rfl
  have hBridge15 : (q11EdgeS001G018082P06LogP4 * (q11EdgeS001G018082P06LogY ^ 2)) = N3.frac (341162738957794674012094992768883258190918036864356696382389782664747706838649683817213633505131801) (2419526502097723496140435979607622693544450467551395100849559434768245695409248014081541845933768266448132171007822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2419526502097723496140435979607622693544450467551395100849559434768245695409248014081541845933768266448132171007822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2419526502097723496140435979607622693544450467551395100849559434768245695409248014081541845933768266448132171007822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (341162738957794674012094992768883258190918036864356696382389782664747706838649683817213633505131801 : Int) * 2419526502097723496140435979607622693544450467551395100849559434768245695409248014081541845933768266448132171007822265625 = (341162738957794674012094992768883258190918036864356696382389782664747706838649683817213633505131801 : Int) * 2419526502097723496140435979607622693544450467551395100849559434768245695409248014081541845933768266448132171007822265625 := rfl
  have hBridge19 : (q11EdgeS001G018082P06LogP4 * (q11EdgeS001G018082P06LogY ^ 2)) = q11EdgeS001G018082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P06LogY ^ 2) 4 q11EdgeS001G018082P06LogP4 q11EdgeS001G018082P06LogP5 q11EdgeS001G018082P06LogP4_exact hBridge19
theorem q11EdgeS001G018082P06LogP6_exact : (q11EdgeS001G018082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G018082P06LogP6 := by
  have hBridge1 : q11EdgeS001G018082P06LogP6 = N3.frac (17360167488728926032712288389995066012170487155139558592064027537439587317916103072112629192951856342483505224883602961) (2887197281803155846487669648304665394202352974628798866845525892754730418791934963033074510415624958565901687177326654150484357505148984619140625) := rfl
  have hBridge2 : q11EdgeS001G018082P06LogP5 = N3.frac (341162738957794674012094992768883258190918036864356696382389782664747706838649683817213633505131801) (2419526502097723496140435979607622693544450467551395100849559434768245695409248014081541845933768266448132171007822265625) := rfl
  have hBridge3 : q11EdgeS001G018082P06LogY = N3.frac (-7133393131) (1092378234645) := rfl
  have hInt4 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7133393131 : Int) * (-7133393131 : Int) * (1193290207526126678276025 : Int) = (50885297561397983161 : Int) * 1092378234645 * 1092378234645 := rfl
  have hBridge8 : (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogY) = N3.frac (50885297561397983161) (1193290207526126678276025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P06LogY ^ 2) = (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogY) := pow_two q11EdgeS001G018082P06LogY
  have hBridge10 : (q11EdgeS001G018082P06LogY ^ 2) = N3.frac (50885297561397983161) (1193290207526126678276025) := hBridge9.trans hBridge8
  have hInt11 : (2419526502097723496140435979607622693544450467551395100849559434768245695409248014081541845933768266448132171007822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2887197281803155846487669648304665394202352974628798866845525892754730418791934963033074510415624958565901687177326654150484357505148984619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (341162738957794674012094992768883258190918036864356696382389782664747706838649683817213633505131801 : Int) * (50885297561397983161 : Int) * (2887197281803155846487669648304665394202352974628798866845525892754730418791934963033074510415624958565901687177326654150484357505148984619140625 : Int) = (17360167488728926032712288389995066012170487155139558592064027537439587317916103072112629192951856342483505224883602961 : Int) * 2419526502097723496140435979607622693544450467551395100849559434768245695409248014081541845933768266448132171007822265625 * 1193290207526126678276025 := rfl
  have hBridge15 : (q11EdgeS001G018082P06LogP5 * (q11EdgeS001G018082P06LogY ^ 2)) = N3.frac (17360167488728926032712288389995066012170487155139558592064027537439587317916103072112629192951856342483505224883602961) (2887197281803155846487669648304665394202352974628798866845525892754730418791934963033074510415624958565901687177326654150484357505148984619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2887197281803155846487669648304665394202352974628798866845525892754730418791934963033074510415624958565901687177326654150484357505148984619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2887197281803155846487669648304665394202352974628798866845525892754730418791934963033074510415624958565901687177326654150484357505148984619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17360167488728926032712288389995066012170487155139558592064027537439587317916103072112629192951856342483505224883602961 : Int) * 2887197281803155846487669648304665394202352974628798866845525892754730418791934963033074510415624958565901687177326654150484357505148984619140625 = (17360167488728926032712288389995066012170487155139558592064027537439587317916103072112629192951856342483505224883602961 : Int) * 2887197281803155846487669648304665394202352974628798866845525892754730418791934963033074510415624958565901687177326654150484357505148984619140625 := rfl
  have hBridge19 : (q11EdgeS001G018082P06LogP5 * (q11EdgeS001G018082P06LogY ^ 2)) = q11EdgeS001G018082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P06LogY ^ 2) 5 q11EdgeS001G018082P06LogP5 q11EdgeS001G018082P06LogP6 q11EdgeS001G018082P06LogP5_exact hBridge19
def q11EdgeS001G018082P06LogPositive : QI := ⟨((747763230155 : Rat) / 1099511627776), ((747763230157 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G018082P06LogPositive_exact : logPos q11EdgeS001G018082P06LogArgument q11EdgeS001G018082P06LogK = q11EdgeS001G018082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G018082P06LogArgument q11EdgeS001G018082P06LogK q11EdgeS001G018082P06LogDown q11EdgeS001G018082P06LogUp q11EdgeS001G018082P06LogY q11EdgeS001G018082P06LogH0 q11EdgeS001G018082P06LogP6 q11EdgeS001G018082P06LogPositive
    q11EdgeS001G018082P06LogDown_exact q11EdgeS001G018082P06LogUp_exact q11EdgeS001G018082P06LogY_exact q11EdgeS001G018082P06LogH0_exact q11EdgeS001G018082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P06LogDown = N3.frac (542622420757) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G018082P06LogUp = N3.frac (1085244841515) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G018082P06LogY = N3.frac (-7133393131) (1092378234645) := rfl
  have hBridge7 : q11EdgeS001G018082P06LogH0 = N3.frac (186306188900711422582342910040527782323589023171828046488688707331779551570444858661474024138984798289869673815256754159932) (186303540661524709202813570429786947402922686001457422765416076477154918546512097084278722136900156516506177167602314453125) := rfl
  have hBridge8 : q11EdgeS001G018082P06LogP6 = N3.frac (17360167488728926032712288389995066012170487155139558592064027537439587317916103072112629192951856342483505224883602961) (2887197281803155846487669648304665394202352974628798866845525892754730418791934963033074510415624958565901687177326654150484357505148984619140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (542622420757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 542622420756 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G018082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1092378234645 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1092378234644 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-7133393131 : Int) * 1 < (0 : Int) * 1092378234645 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7133393130 rfl
  have hBridge16 : q11EdgeS001G018082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G018082P06LogY) = N3.frac (7133393131) (1092378234645) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-7133393131) (1092378234645))
  have hInt18 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (186303540661524709202813570429786947402922686001457422765416076477154918546512097084278722136900156516506177167602314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (203513932855949337313016473333140039527468151247693713377616647581016800594017653935061242271043474988125210617583022549720856103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-7133393131 : Int) * (186306188900711422582342910040527782323589023171828046488688707331779551570444858661474024138984798289869673815256754159932 : Int) * (203513932855949337313016473333140039527468151247693713377616647581016800594017653935061242271043474988125210617583022549720856103515625 : Int) = (-1328995288167123302862123196369651814041753157160918019535560694077785591178871617390024658127962349434376878078963093125814604227092 : Int) * 1092378234645 * 186303540661524709202813570429786947402922686001457422765416076477154918546512097084278722136900156516506177167602314453125 := rfl
  have hBridge22 : (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogH0) = N3.frac (-1328995288167123302862123196369651814041753157160918019535560694077785591178871617390024658127962349434376878078963093125814604227092) (203513932855949337313016473333140039527468151247693713377616647581016800594017653935061242271043474988125210617583022549720856103515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (203513932855949337313016473333140039527468151247693713377616647581016800594017653935061242271043474988125210617583022549720856103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (203513932855949337313016473333140039527468151247693713377616647581016800594017653935061242271043474988125210617583022549720856103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1328995288167123302862123196369651814041753157160918019535560694077785591178871617390024658127962349434376878078963093125814604227092 : Int) * (203513932855949337313016473333140039527468151247693713377616647581016800594017653935061242271043474988125210617583022549720856103515625 : Int) = (-2657990576334246605724246392739303628083506314321836039071121388155571182357743234780049316255924698868753756157926186251629208454184 : Int) * 1 * 203513932855949337313016473333140039527468151247693713377616647581016800594017653935061242271043474988125210617583022549720856103515625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogH0)) = N3.frac (-2657990576334246605724246392739303628083506314321836039071121388155571182357743234780049316255924698868753756157926186251629208454184) (203513932855949337313016473333140039527468151247693713377616647581016800594017653935061242271043474988125210617583022549720856103515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2887197281803155846487669648304665394202352974628798866845525892754730418791934963033074510415624958565901687177326654150484357505148984619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3153911469767973965976011194174998400436189360330171780341491994644050010852815448481723268434568057462620955931395123531410564623161704315971093614501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7133393131 : Int) * (17360167488728926032712288389995066012170487155139558592064027537439587317916103072112629192951856342483505224883602961 : Int) * (3153911469767973965976011194174998400436189360330171780341491994644050010852815448481723268434568057462620955931395123531410564623161704315971093614501953125 : Int) = (123836899517108440882756919300481853015108515473396258607001565147766397501097442888896226743352845647170619651987303636528660891 : Int) * 1092378234645 * 2887197281803155846487669648304665394202352974628798866845525892754730418791934963033074510415624958565901687177326654150484357505148984619140625 := rfl
  have hBridge32 : ((-q11EdgeS001G018082P06LogY) * q11EdgeS001G018082P06LogP6) = N3.frac (123836899517108440882756919300481853015108515473396258607001565147766397501097442888896226743352845647170619651987303636528660891) (3153911469767973965976011194174998400436189360330171780341491994644050010852815448481723268434568057462620955931395123531410564623161704315971093614501953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1092378234645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-7133393131 : Int) * (-7133393131 : Int) * (1193290207526126678276025 : Int) = (50885297561397983161 : Int) * 1092378234645 * 1092378234645 := rfl
  have hBridge37 : (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogY) = N3.frac (50885297561397983161) (1193290207526126678276025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G018082P06LogY ^ 2) = (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogY) := pow_two q11EdgeS001G018082P06LogY
  have hBridge39 : (q11EdgeS001G018082P06LogY ^ 2) = N3.frac (50885297561397983161) (1193290207526126678276025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1193290207526126678276025 - (50885297561397983161 : Int) * 1) * (1193290207526126678276025 : Int) = (1193239322228565280292864 : Int) * 1 * 1193290207526126678276025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G018082P06LogY ^ 2)) = N3.frac (1193239322228565280292864) (1193290207526126678276025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3153911469767973965976011194174998400436189360330171780341491994644050010852815448481723268434568057462620955931395123531410564623161704315971093614501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1193290207526126678276025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3153776977988347143226704451890336434956496623784870790020175508245255761987708730222673044698109314106768152957567257204269659491553790968148787200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1193239322228565280292864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (123836899517108440882756919300481853015108515473396258607001565147766397501097442888896226743352845647170619651987303636528660891 : Int) * 1193290207526126678276025 * (3153776977988347143226704451890336434956496623784870790020175508245255761987708730222673044698109314106768152957567257204269659491553790968148787200000000000 : Int) = (123836899517108440882756919300481853015108515473396258607001565147766397501097442888896226743352845647170619651987303636528660891 : Int) * 3153911469767973965976011194174998400436189360330171780341491994644050010852815448481723268434568057462620955931395123531410564623161704315971093614501953125 * (1193239322228565280292864 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G018082P06LogY) * q11EdgeS001G018082P06LogP6) / ((1 : Rat) - (q11EdgeS001G018082P06LogY ^ 2))) = N3.frac (123836899517108440882756919300481853015108515473396258607001565147766397501097442888896226743352845647170619651987303636528660891) (3153776977988347143226704451890336434956496623784870790020175508245255761987708730222673044698109314106768152957567257204269659491553790968148787200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3153776977988347143226704451890336434956496623784870790020175508245255761987708730222673044698109314106768152957567257204269659491553790968148787200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1576888488994173571613352225945168217478248311892435395010087754122627880993854365111336522349054657053384076478783628602134829745776895484074393600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (123836899517108440882756919300481853015108515473396258607001565147766397501097442888896226743352845647170619651987303636528660891 : Int) * (1576888488994173571613352225945168217478248311892435395010087754122627880993854365111336522349054657053384076478783628602134829745776895484074393600000000000 : Int) = (123836899517108440882756919300481853015108515473396258607001565147766397501097442888896226743352845647170619651987303636528660891 : Int) * 1 * 3153776977988347143226704451890336434956496623784870790020175508245255761987708730222673044698109314106768152957567257204269659491553790968148787200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G018082P06LogY) * q11EdgeS001G018082P06LogP6) / ((1 : Rat) - (q11EdgeS001G018082P06LogY ^ 2)))) = N3.frac (123836899517108440882756919300481853015108515473396258607001565147766397501097442888896226743352845647170619651987303636528660891) (1576888488994173571613352225945168217478248311892435395010087754122627880993854365111336522349054657053384076478783628602134829745776895484074393600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G018082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G018082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G018082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G018082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1085244841515 : Int) * 549755813888 - (542622420757 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G018082P06LogUp - q11EdgeS001G018082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1085244841514 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (542622420757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1085244841514 : Int) = (1 : Int) * 1099511627776 * (542622420757 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G018082P06LogUp - q11EdgeS001G018082P06LogDown) / q11EdgeS001G018082P06LogDown) = N3.frac (1) (1085244841514) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (203513932855949337313016473333140039527468151247693713377616647581016800594017653935061242271043474988125210617583022549720856103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1576888488994173571613352225945168217478248311892435395010087754122627880993854365111336522349054657053384076478783628602134829745776895484074393600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (24284082730510273002845624279555590549165024003143505083155351413488469367305357222714582444175441718622114777773267880472876378084964190454745661440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2657990576334246605724246392739303628083506314321836039071121388155571182357743234780049316255924698868753756157926186251629208454184 : Int) * 1576888488994173571613352225945168217478248311892435395010087754122627880993854365111336522349054657053384076478783628602134829745776895484074393600000000000 - (123836899517108440882756919300481853015108515473396258607001565147766397501097442888896226743352845647170619651987303636528660891 : Int) * 203513932855949337313016473333140039527468151247693713377616647581016800594017653935061242271043474988125210617583022549720856103515625) * (24284082730510273002845624279555590549165024003143505083155351413488469367305357222714582444175441718622114777773267880472876378084964190454745661440000000000 : Int) = (-317161887379499002629082930487803968704547772614979799918038221693109596080660742947359573938743420642468044728468360242206481077891328572619882966165992019 : Int) * 203513932855949337313016473333140039527468151247693713377616647581016800594017653935061242271043474988125210617583022549720856103515625 * 1576888488994173571613352225945168217478248311892435395010087754122627880993854365111336522349054657053384076478783628602134829745776895484074393600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082P06LogY) * q11EdgeS001G018082P06LogP6) / ((1 : Rat) - (q11EdgeS001G018082P06LogY ^ 2))))) = N3.frac (-317161887379499002629082930487803968704547772614979799918038221693109596080660742947359573938743420642468044728468360242206481077891328572619882966165992019) (24284082730510273002845624279555590549165024003143505083155351413488469367305357222714582444175441718622114777773267880472876378084964190454745661440000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G018082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (24284082730510273002845624279555590549165024003143505083155351413488469367305357222714582444175441718622114777773267880472876378084964190454745661440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1185746227075696923967071498025175319783448437653491459138444893236741668325456895640360470907003990167095448133460345726214666898679892112048128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-317161887379499002629082930487803968704547772614979799918038221693109596080660742947359573938743420642468044728468360242206481077891328572619882966165992019 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 24284082730510273002845624279555590549165024003143505083155351413488469367305357222714582444175441718622114777773267880472876378084964190454745661440000000000) * (1185746227075696923967071498025175319783448437653491459138444893236741668325456895640360470907003990167095448133460345726214666898679892112048128000000000000000000000 : Int) = (806410233874909907654643288920958011835162247417022568370174855806483030775810600688838362583672074182450104574604944366761988500142965636955348702038682837502887001 : Int) * 24284082730510273002845624279555590549165024003143505083155351413488469367305357222714582444175441718622114777773267880472876378084964190454745661440000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082P06LogY) * q11EdgeS001G018082P06LogP6) / ((1 : Rat) - (q11EdgeS001G018082P06LogY ^ 2))))) + ((q11EdgeS001G018082P06LogK : Rat) * L2.lo)) = N3.frac (806410233874909907654643288920958011835162247417022568370174855806483030775810600688838362583672074182450104574604944366761988500142965636955348702038682837502887001) (1185746227075696923967071498025175319783448437653491459138444893236741668325456895640360470907003990167095448133460345726214666898679892112048128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (203513932855949337313016473333140039527468151247693713377616647581016800594017653935061242271043474988125210617583022549720856103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1576888488994173571613352225945168217478248311892435395010087754122627880993854365111336522349054657053384076478783628602134829745776895484074393600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (40473471217517121671409373799259317581941706671905841805258919022480782278842262037857637406959069531036857962955446467454793963474940317424576102400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2657990576334246605724246392739303628083506314321836039071121388155571182357743234780049316255924698868753756157926186251629208454184 : Int) * 1576888488994173571613352225945168217478248311892435395010087754122627880993854365111336522349054657053384076478783628602134829745776895484074393600000000000 + (123836899517108440882756919300481853015108515473396258607001565147766397501097442888896226743352845647170619651987303636528660891 : Int) * 203513932855949337313016473333140039527468151247693713377616647581016800594017653935061242271043474988125210617583022549720856103515625) * (40473471217517121671409373799259317581941706671905841805258919022480782278842262037857637406959069531036857962955446467454793963474940317424576102400000000000 : Int) = (-528603145632498337715138211122712439296012989043444475771995248046278865833426629752852278979230629347778006250774294244898058575060405485684884935138727627 : Int) * 203513932855949337313016473333140039527468151247693713377616647581016800594017653935061242271043474988125210617583022549720856103515625 * 1576888488994173571613352225945168217478248311892435395010087754122627880993854365111336522349054657053384076478783628602134829745776895484074393600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P06LogY) * q11EdgeS001G018082P06LogP6) / ((1 : Rat) - (q11EdgeS001G018082P06LogY ^ 2))))) = N3.frac (-528603145632498337715138211122712439296012989043444475771995248046278865833426629752852278979230629347778006250774294244898058575060405485684884935138727627) (40473471217517121671409373799259317581941706671905841805258919022480782278842262037857637406959069531036857962955446467454793963474940317424576102400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (40473471217517121671409373799259317581941706671905841805258919022480782278842262037857637406959069531036857962955446467454793963474940317424576102400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1085244841514 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (40473471217517121671409373799259317581941706671905841805258919022480782278842262037857637406959069531036857962955446467454793963474940317424576102400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-528603145632498337715138211122712439296012989043444475771995248046278865833426629752852278979230629347778006250774294244898058575060405485684884935138727627 : Int) * 1085244841514 + (1 : Int) * 40473471217517121671409373799259317581941706671905841805258919022480782278842262037857637406959069531036857962955446467454793963474940317424576102400000000000) * (40473471217517121671409373799259317581941706671905841805258919022480782278842262037857637406959069531036857962955446467454793963474940317424576102400000000000 : Int) = (-528603145595204015116881473723575233191475705512409894298270401352661321309239977209796953244927322966497387888398112145457800679982790087552763335138727627 : Int) * 40473471217517121671409373799259317581941706671905841805258919022480782278842262037857637406959069531036857962955446467454793963474940317424576102400000000000 * 1085244841514 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P06LogY) * q11EdgeS001G018082P06LogP6) / ((1 : Rat) - (q11EdgeS001G018082P06LogY ^ 2))))) + ((q11EdgeS001G018082P06LogUp - q11EdgeS001G018082P06LogDown) / q11EdgeS001G018082P06LogDown)) = N3.frac (-528603145595204015116881473723575233191475705512409894298270401352661321309239977209796953244927322966497387888398112145457800679982790087552763335138727627) (40473471217517121671409373799259317581941706671905841805258919022480782278842262037857637406959069531036857962955446467454793963474940317424576102400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G018082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (40473471217517121671409373799259317581941706671905841805258919022480782278842262037857637406959069531036857962955446467454793963474940317424576102400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (395248742358565641322357166008391773261149479217830486379481631078913889441818965213453490302334663389031816044486781908738222299559964037349376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-528603145595204015116881473723575233191475705512409894298270401352661321309239977209796953244927322966497387888398112145457800679982790087552763335138727627 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 40473471217517121671409373799259317581941706671905841805258919022480782278842262037857637406959069531036857962955446467454793963474940317424576102400000000000) * (395248742358565641322357166008391773261149479217830486379481631078913889441818965213453490302334663389031816044486781908738222299559964037349376000000000000000000000 : Int) = (268803411292000838254399946062587714586208183604943223536937207874372213194447806154661125277875918999704790627075426355873037759287155902431748742853514715906801293 : Int) * 40473471217517121671409373799259317581941706671905841805258919022480782278842262037857637406959069531036857962955446467454793963474940317424576102400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P06LogY) * q11EdgeS001G018082P06LogP6) / ((1 : Rat) - (q11EdgeS001G018082P06LogY ^ 2))))) + ((q11EdgeS001G018082P06LogUp - q11EdgeS001G018082P06LogDown) / q11EdgeS001G018082P06LogDown)) + ((q11EdgeS001G018082P06LogK : Rat) * L2.hi)) = N3.frac (268803411292000838254399946062587714586208183604943223536937207874372213194447806154661125277875918999704790627075426355873037759287155902431748742853514715906801293) (395248742358565641322357166008391773261149479217830486379481631078913889441818965213453490302334663389031816044486781908738222299559964037349376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1185746227075696923967071498025175319783448437653491459138444893236741668325456895640360470907003990167095448133460345726214666898679892112048128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (747763230155 : Int) * 1185746227075696923967071498025175319783448437653491459138444893236741668325456895640360470907003990167095448133460345726214666898679892112048128000000000000000000000 ≤ (806410233874909907654643288920958011835162247417022568370174855806483030775810600688838362583672074182450104574604944366761988500142965636955348702038682837502887001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799796967291864826977009562771436805890033540951460327362179387706119589006332004929568982918788402251732754999066945060552725152794725907341136381793785568900939776 rfl
  have hInt115 : (806410233874909907654643288920958011835162247417022568370174855806483030775810600688838362583672074182450104574604944366761988500142965636955348702038682837502887001 : Int) * 1099511627776 < ((747763230155 : Int)+1) * 1185746227075696923967071498025175319783448437653491459138444893236741668325456895640360470907003990167095448133460345726214666898679892112048128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 385949259783832096990061935253738513893414896702031131776265505530622079319124890710791487988215587915362693134393400665661941745885166204706991618206214431099060223 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082P06LogY) * q11EdgeS001G018082P06LogP6) / ((1 : Rat) - (q11EdgeS001G018082P06LogY ^ 2))))) + ((q11EdgeS001G018082P06LogK : Rat) * L2.lo))) = N3.frac (747763230155) 1099511627776 := root129_rdn_cert (747763230155 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (395248742358565641322357166008391773261149479217830486379481631078913889441818965213453490302334663389031816044486781908738222299559964037349376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((747763230157 : Int)-1) * 395248742358565641322357166008391773261149479217830486379481631078913889441818965213453490302334663389031816044486781908738222299559964037349376000000000000000000000 < (268803411292000838254399946062587714586208183604943223536937207874372213194447806154661125277875918999704790627075426355873037759287155902431748742853514715906801293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271794986888269375033462662967573513601282585584719435015307734342998894390185127399023095207955178960746775551579295363583481708653870926126956409457289575811514367 rfl
  have hInt119 : (268803411292000838254399946062587714586208183604943223536937207874372213194447806154661125277875918999704790627075426355873037759287155902431748742853514715906801293 : Int) * 1099511627776 ≤ (747763230157 : Int) * 395248742358565641322357166008391773261149479217830486379481631078913889441818965213453490302334663389031816044486781908738222299559964037349376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123453755470296266288894503040818259659866893633111051364173896735914995051633837814430395094379484428285040492907486545154740590906093111222419590542710424188485632 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P06LogY) * q11EdgeS001G018082P06LogP6) / ((1 : Rat) - (q11EdgeS001G018082P06LogY ^ 2))))) + ((q11EdgeS001G018082P06LogUp - q11EdgeS001G018082P06LogDown) / q11EdgeS001G018082P06LogDown)) + ((q11EdgeS001G018082P06LogK : Rat) * L2.hi))) = N3.frac (747763230157) 1099511627776 := root129_rup_cert (747763230157 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G018082P06LogPositive.lo = N3.frac (747763230155) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G018082P06LogPositive.hi = N3.frac (747763230157) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (747763230155 : Int) * 1099511627776 = (747763230155 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082P06LogY) * q11EdgeS001G018082P06LogP6) / ((1 : Rat) - (q11EdgeS001G018082P06LogY ^ 2))))) + ((q11EdgeS001G018082P06LogK : Rat) * L2.lo))) = q11EdgeS001G018082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (747763230157 : Int) * 1099511627776 = (747763230157 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G018082P06LogY * q11EdgeS001G018082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P06LogY) * q11EdgeS001G018082P06LogP6) / ((1 : Rat) - (q11EdgeS001G018082P06LogY ^ 2))))) + ((q11EdgeS001G018082P06LogUp - q11EdgeS001G018082P06LogDown) / q11EdgeS001G018082P06LogDown)) + ((q11EdgeS001G018082P06LogK : Rat) * L2.hi))) = q11EdgeS001G018082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G018082P06LogValue : QI := ⟨((747763230155 : Rat) / 1099511627776), ((747763230157 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G018082P06LogValue_exact : logI q11EdgeS001G018082P06LogArgument = q11EdgeS001G018082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G018082P06LogArgument q11EdgeS001G018082P06LogK q11EdgeS001G018082P06LogPositive q11EdgeS001G018082P06LogValue q11EdgeS001G018082P06LogK_exact q11EdgeS001G018082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P06LogArgument = N3.frac (49550399132083221875283782708731743890364241) (25100897936830131506501887017488256025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25100897936830131506501887017488256025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25100897936830131506501887017488256024999999 rfl
  have hInt7 : (0 : Int) * 25100897936830131506501887017488256025000000 < (49550399132083221875283782708731743890364241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49550399132083221875283782708731743890364240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G018082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082P06LogPositive.lo = N3.frac (747763230155) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G018082P06LogPositive.hi = N3.frac (747763230157) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G018082P06LogValue.lo = N3.frac (747763230155) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G018082P06LogValue.hi = N3.frac (747763230157) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (747763230155 : Int) * 1099511627776 = (747763230155 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G018082P06LogPositive.lo = q11EdgeS001G018082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (747763230157 : Int) * 1099511627776 = (747763230157 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G018082P06LogPositive.hi = q11EdgeS001G018082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G018082P06AtanMagnitude : Rat := ((7020406405224752598921 : Rat) / 514094385850000000000)
def q11EdgeS001G018082P06AtanReduced : Rat := ((514094385850000000000 : Rat) / 7020406405224752598921)
def q11EdgeS001G018082P06AtanRatio : Rat := ((514094385850000000000 : Rat) / 7020406405224752598921)
def q11EdgeS001G018082P06AtanDown : Rat := ((20128918555 : Rat) / 274877906944)
def q11EdgeS001G018082P06AtanUp : Rat := ((80515674221 : Rat) / 1099511627776)
def q11EdgeS001G018082P06AtanIndex : Nat := 0
theorem q11EdgeS001G018082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G018082P06AtanArgument = q11EdgeS001G018082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G018082P06AtanArgument = N3.frac (7020406405224752598921) (514094385850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt5 : (0 : Int) * 514094385850000000000 ≤ (7020406405224752598921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7020406405224752598921 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G018082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G018082P06AtanMagnitude = N3.frac (7020406405224752598921) (514094385850000000000) := rfl
  have hInt8 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7020406405224752598921 : Int) * 514094385850000000000 = (7020406405224752598921 : Int) * 514094385850000000000 := rfl
  have hBridge11 : q11EdgeS001G018082P06AtanArgument = q11EdgeS001G018082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G018082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G018082P06AtanMagnitude = q11EdgeS001G018082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G018082P06AtanMagnitude = N3.frac (7020406405224752598921) (514094385850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt5 : (1 : Int) * 514094385850000000000 < (7020406405224752598921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6506312019374752598920 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G018082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7020406405224752598921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7020406405224752598921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 514094385850000000000 * (7020406405224752598921 : Int) = (514094385850000000000 : Int) * 1 * (7020406405224752598921 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G018082P06AtanMagnitude) = N3.frac (514094385850000000000) (7020406405224752598921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G018082P06AtanReduced = N3.frac (514094385850000000000) (7020406405224752598921) := rfl
  have hInt14 : (7020406405224752598921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7020406405224752598921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (514094385850000000000 : Int) * 7020406405224752598921 = (514094385850000000000 : Int) * 7020406405224752598921 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G018082P06AtanMagnitude) = q11EdgeS001G018082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G018082P06AtanIndex_exact : atIdx q11EdgeS001G018082P06AtanReduced = q11EdgeS001G018082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G018082P06AtanReduced = N3.frac (514094385850000000000) (7020406405224752598921) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7020406405224752598921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7020406405224752598920 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (514094385850000000000 : Int) * 8 < (1 : Int) * 7020406405224752598921 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2907651318424752598920 rfl
  have hBridge13 : q11EdgeS001G018082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G018082P06AtanIndex]
theorem q11EdgeS001G018082P06AtanRatio_exact : (q11EdgeS001G018082P06AtanReduced - (q11EdgeS001G018082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G018082P06AtanReduced * ((q11EdgeS001G018082P06AtanIndex : Rat) / 4)) = q11EdgeS001G018082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G018082P06AtanReduced = N3.frac (514094385850000000000) (7020406405224752598921) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G018082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G018082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G018082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G018082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7020406405224752598921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7020406405224752598921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((514094385850000000000 : Int) * 1 - (0 : Int) * 7020406405224752598921) * (7020406405224752598921 : Int) = (514094385850000000000 : Int) * 7020406405224752598921 * 1 := rfl
  have hBridge16 : (q11EdgeS001G018082P06AtanReduced - ((q11EdgeS001G018082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (514094385850000000000) (7020406405224752598921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7020406405224752598921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (514094385850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7020406405224752598921 * 1 := rfl
  have hBridge22 : (q11EdgeS001G018082P06AtanReduced * ((q11EdgeS001G018082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G018082P06AtanReduced * ((q11EdgeS001G018082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7020406405224752598921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7020406405224752598921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (514094385850000000000 : Int) * 1 * (7020406405224752598921 : Int) = (514094385850000000000 : Int) * 7020406405224752598921 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082P06AtanReduced - ((q11EdgeS001G018082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082P06AtanReduced * ((q11EdgeS001G018082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (514094385850000000000) (7020406405224752598921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G018082P06AtanRatio = N3.frac (514094385850000000000) (7020406405224752598921) := rfl
  have hInt35 : (7020406405224752598921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7020406405224752598921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (514094385850000000000 : Int) * 7020406405224752598921 = (514094385850000000000 : Int) * 7020406405224752598921 := rfl
  have hBridge38 : ((q11EdgeS001G018082P06AtanReduced - ((q11EdgeS001G018082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082P06AtanReduced * ((q11EdgeS001G018082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G018082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G018082P06AtanDown_exact : rdn q11EdgeS001G018082P06AtanRatio = q11EdgeS001G018082P06AtanDown := by
  have hBridge1 : q11EdgeS001G018082P06AtanRatio = N3.frac (514094385850000000000) (7020406405224752598921) := rfl
  have hInt2 : 0 < (7020406405224752598921 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (80515674220 : Int) * 7020406405224752598921 ≤ (514094385850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1359035234778440483380 rfl
  have hInt4 : (514094385850000000000 : Int) * 1099511627776 < ((80515674220 : Int)+1) * 7020406405224752598921 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5661371170446312115540 rfl
  have hBridge5 : (rdn q11EdgeS001G018082P06AtanRatio) = N3.frac (80515674220) 1099511627776 := root129_rdn_cert (80515674220 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082P06AtanDown = N3.frac (20128918555) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80515674220 : Int) * 274877906944 = (20128918555 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G018082P06AtanRatio) = q11EdgeS001G018082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G018082P06AtanUp_exact : rup q11EdgeS001G018082P06AtanRatio = q11EdgeS001G018082P06AtanUp := by
  have hBridge1 : q11EdgeS001G018082P06AtanRatio = N3.frac (514094385850000000000) (7020406405224752598921) := rfl
  have hInt2 : 0 < (7020406405224752598921 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((80515674221 : Int)-1) * 7020406405224752598921 < (514094385850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1359035234778440483379 rfl
  have hInt4 : (514094385850000000000 : Int) * 1099511627776 ≤ (80515674221 : Int) * 7020406405224752598921 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5661371170446312115541 rfl
  have hBridge5 : (rup q11EdgeS001G018082P06AtanRatio) = N3.frac (80515674221) 1099511627776 := root129_rup_cert (80515674221 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082P06AtanUp = N3.frac (80515674221) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80515674221 : Int) * 1099511627776 = (80515674221 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G018082P06AtanRatio) = q11EdgeS001G018082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G018082P06AtanH0 : Rat := ((1703558667165098228414753480492675313273618882690822987906994054977919984712150844818681134017226187669695595426755193 : Rat) / (693 * 2 ^ 380))
def q11EdgeS001G018082P06AtanH1 : Rat := ((7504753520255007445354773508692414840473630886064434591011440256110558558861757625619479355231 : Rat) / (693 * 2 ^ 304))
def q11EdgeS001G018082P06AtanH2 : Rat := ((297791643391765453718175418684043430549881925143070259865522519729337133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G018082P06AtanH3 : Rat := ((562843148141303414224450730578643706421599129679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G018082P06AtanH4 : Rat := ((827489940725313148018271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G018082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082P06AtanP1 : Rat := ((405173362193823288025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G018082P06AtanP2 : Rat := ((164165453431447110523534647080822108400625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G018082P06AtanP3 : Rat := ((66515468722892950260204210976777243826822583121572111465015625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G018082P06AtanP4 : Rat := ((26950296100352629875420874177543699285877214097403713876666101115072378195500390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G018082P06AtanP5 : Rat := ((10919542083098959435583598839904285505387207368749424305480527979647567389986833769552733221109384765625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G018082P06AtanP6 : Rat := ((4424307579426150323490627273284230428338428114329875364399582598262960415150832366364829738159794681780933574708281494140625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G018082P06AtanH6_exact : hsum (-q11EdgeS001G018082P06AtanDown ^ 2) 6 0 = q11EdgeS001G018082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G018082P06AtanDown = N3.frac (20128918555) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20128918555 : Int) * (20128918555 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (405173362193823288025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanDown) = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P06AtanDown ^ 2) = (q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanDown) := pow_two q11EdgeS001G018082P06AtanDown
  have hBridge8 : (q11EdgeS001G018082P06AtanDown ^ 2) = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P06AtanDown ^ 2)) = N3.frac (-405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G018082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G018082P06AtanH5_exact : hsum (-q11EdgeS001G018082P06AtanDown ^ 2) 5 1 = q11EdgeS001G018082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G018082P06AtanDown = N3.frac (20128918555) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20128918555 : Int) * (20128918555 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (405173362193823288025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanDown) = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P06AtanDown ^ 2) = (q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanDown) := pow_two q11EdgeS001G018082P06AtanDown
  have hBridge8 : (q11EdgeS001G018082P06AtanDown ^ 2) = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P06AtanDown ^ 2)) = N3.frac (-405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-405173362193823288025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P06AtanDown ^ 2)) * q11EdgeS001G018082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082P06AtanDown ^ 2)) * q11EdgeS001G018082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082P06AtanDown ^ 2)) * q11EdgeS001G018082P06AtanH6)) = q11EdgeS001G018082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P06AtanDown ^ 2) 5 0 q11EdgeS001G018082P06AtanH6 q11EdgeS001G018082P06AtanH5 q11EdgeS001G018082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_babe7d14f3c18b47 : q11EdgeS001G018082P06AtanH4 = N3.frac (827489940725313148018271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G018082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P06AtanH4_exact : hsum (-q11EdgeS001G018082P06AtanDown ^ 2) 4 2 = q11EdgeS001G018082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G018082P06AtanDown = N3.frac (20128918555) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20128918555 : Int) * (20128918555 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (405173362193823288025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanDown) = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P06AtanDown ^ 2) = (q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanDown) := pow_two q11EdgeS001G018082P06AtanDown
  have hBridge8 : (q11EdgeS001G018082P06AtanDown ^ 2) = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P06AtanDown ^ 2)) = N3.frac (-405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P06AtanH4 = N3.frac (827489940725313148018271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_babe7d14f3c18b47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-405173362193823288025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-405173362193823288025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P06AtanDown ^ 2)) * q11EdgeS001G018082P06AtanH5) = N3.frac (-405173362193823288025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-405173362193823288025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827489940725313148018271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082P06AtanDown ^ 2)) * q11EdgeS001G018082P06AtanH5)) = N3.frac (827489940725313148018271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827489940725313148018271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827489940725313148018271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082P06AtanDown ^ 2)) * q11EdgeS001G018082P06AtanH5)) = q11EdgeS001G018082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P06AtanDown ^ 2) 4 1 q11EdgeS001G018082P06AtanH5 q11EdgeS001G018082P06AtanH4 q11EdgeS001G018082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a0932e304e031987 : q11EdgeS001G018082P06AtanH3 = N3.frac (562843148141303414224450730578643706421599129679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G018082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P06AtanH3_exact : hsum (-q11EdgeS001G018082P06AtanDown ^ 2) 3 3 = q11EdgeS001G018082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G018082P06AtanDown = N3.frac (20128918555) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20128918555 : Int) * (20128918555 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (405173362193823288025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanDown) = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P06AtanDown ^ 2) = (q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanDown) := pow_two q11EdgeS001G018082P06AtanDown
  have hBridge8 : (q11EdgeS001G018082P06AtanDown ^ 2) = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P06AtanDown ^ 2)) = N3.frac (-405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P06AtanH3 = N3.frac (562843148141303414224450730578643706421599129679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a0932e304e031987
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P06AtanH4 = N3.frac (827489940725313148018271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_babe7d14f3c18b47
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-405173362193823288025 : Int) * (827489940725313148018271 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-335276881465242667804359046193766797995504775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P06AtanDown ^ 2)) * q11EdgeS001G018082P06AtanH4) = N3.frac (-335276881465242667804359046193766797995504775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-335276881465242667804359046193766797995504775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562843148141303414224450730578643706421599129679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082P06AtanDown ^ 2)) * q11EdgeS001G018082P06AtanH4)) = N3.frac (562843148141303414224450730578643706421599129679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562843148141303414224450730578643706421599129679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562843148141303414224450730578643706421599129679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082P06AtanDown ^ 2)) * q11EdgeS001G018082P06AtanH4)) = q11EdgeS001G018082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P06AtanDown ^ 2) 3 2 q11EdgeS001G018082P06AtanH4 q11EdgeS001G018082P06AtanH3 q11EdgeS001G018082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fb1509b2a44d0f1a : q11EdgeS001G018082P06AtanH2 = N3.frac (297791643391765453718175418684043430549881925143070259865522519729337133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G018082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P06AtanH2_exact : hsum (-q11EdgeS001G018082P06AtanDown ^ 2) 2 4 = q11EdgeS001G018082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G018082P06AtanDown = N3.frac (20128918555) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20128918555 : Int) * (20128918555 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (405173362193823288025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanDown) = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P06AtanDown ^ 2) = (q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanDown) := pow_two q11EdgeS001G018082P06AtanDown
  have hBridge8 : (q11EdgeS001G018082P06AtanDown ^ 2) = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P06AtanDown ^ 2)) = N3.frac (-405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P06AtanH2 = N3.frac (297791643391765453718175418684043430549881925143070259865522519729337133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fb1509b2a44d0f1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P06AtanH3 = N3.frac (562843148141303414224450730578643706421599129679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a0932e304e031987
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-405173362193823288025 : Int) * (562843148141303414224450730578643706421599129679 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-228049050720168065018488920166046871881346442811921560990862142793975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P06AtanDown ^ 2)) * q11EdgeS001G018082P06AtanH3) = N3.frac (-228049050720168065018488920166046871881346442811921560990862142793975) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-228049050720168065018488920166046871881346442811921560990862142793975 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297791643391765453718175418684043430549881925143070259865522519729337133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082P06AtanDown ^ 2)) * q11EdgeS001G018082P06AtanH3)) = N3.frac (297791643391765453718175418684043430549881925143070259865522519729337133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297791643391765453718175418684043430549881925143070259865522519729337133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297791643391765453718175418684043430549881925143070259865522519729337133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082P06AtanDown ^ 2)) * q11EdgeS001G018082P06AtanH3)) = q11EdgeS001G018082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P06AtanDown ^ 2) 2 3 q11EdgeS001G018082P06AtanH3 q11EdgeS001G018082P06AtanH2 q11EdgeS001G018082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_050bb158b13e04d1 : q11EdgeS001G018082P06AtanH1 = N3.frac (7504753520255007445354773508692414840473630886064434591011440256110558558861757625619479355231) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G018082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P06AtanH1_exact : hsum (-q11EdgeS001G018082P06AtanDown ^ 2) 1 5 = q11EdgeS001G018082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G018082P06AtanDown = N3.frac (20128918555) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20128918555 : Int) * (20128918555 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (405173362193823288025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanDown) = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P06AtanDown ^ 2) = (q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanDown) := pow_two q11EdgeS001G018082P06AtanDown
  have hBridge8 : (q11EdgeS001G018082P06AtanDown ^ 2) = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P06AtanDown ^ 2)) = N3.frac (-405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P06AtanH1 = N3.frac (7504753520255007445354773508692414840473630886064434591011440256110558558861757625619479355231) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_050bb158b13e04d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P06AtanH2 = N3.frac (297791643391765453718175418684043430549881925143070259865522519729337133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fb1509b2a44d0f1a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-405173362193823288025 : Int) * (297791643391765453718175418684043430549881925143070259865522519729337133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-24131448277253129493401755668646842772596296924865791339734844703234725063534840434357346465 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P06AtanDown ^ 2)) * q11EdgeS001G018082P06AtanH2) = N3.frac (-24131448277253129493401755668646842772596296924865791339734844703234725063534840434357346465) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-24131448277253129493401755668646842772596296924865791339734844703234725063534840434357346465 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7504753520255007445354773508692414840473630886064434591011440256110558558861757625619479355231 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082P06AtanDown ^ 2)) * q11EdgeS001G018082P06AtanH2)) = N3.frac (7504753520255007445354773508692414840473630886064434591011440256110558558861757625619479355231) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7504753520255007445354773508692414840473630886064434591011440256110558558861757625619479355231 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7504753520255007445354773508692414840473630886064434591011440256110558558861757625619479355231 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082P06AtanDown ^ 2)) * q11EdgeS001G018082P06AtanH2)) = q11EdgeS001G018082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P06AtanDown ^ 2) 1 4 q11EdgeS001G018082P06AtanH2 q11EdgeS001G018082P06AtanH1 q11EdgeS001G018082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_980f5d6bf3aac28f : q11EdgeS001G018082P06AtanH0 = N3.frac (1703558667165098228414753480492675313273618882690822987906994054977919984712150844818681134017226187669695595426755193) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G018082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P06AtanH0_exact : hsum (-q11EdgeS001G018082P06AtanDown ^ 2) 0 6 = q11EdgeS001G018082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G018082P06AtanDown = N3.frac (20128918555) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20128918555 : Int) * (20128918555 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (405173362193823288025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanDown) = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P06AtanDown ^ 2) = (q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanDown) := pow_two q11EdgeS001G018082P06AtanDown
  have hBridge8 : (q11EdgeS001G018082P06AtanDown ^ 2) = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P06AtanDown ^ 2)) = N3.frac (-405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P06AtanH0 = N3.frac (1703558667165098228414753480492675313273618882690822987906994054977919984712150844818681134017226187669695595426755193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_980f5d6bf3aac28f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P06AtanH1 = N3.frac (7504753520255007445354773508692414840473630886064434591011440256110558558861757625619479355231) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_050bb158b13e04d1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-405173362193823288025 : Int) * (7504753520255007445354773508692414840473630886064434591011440256110558558861757625619479355231 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-3040726216237652467082443844794959658897324461211670898516403093472839515822089788199273147476721022741479403408775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P06AtanDown ^ 2)) * q11EdgeS001G018082P06AtanH1) = N3.frac (-3040726216237652467082443844794959658897324461211670898516403093472839515822089788199273147476721022741479403408775) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-3040726216237652467082443844794959658897324461211670898516403093472839515822089788199273147476721022741479403408775 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1703558667165098228414753480492675313273618882690822987906994054977919984712150844818681134017226187669695595426755193 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082P06AtanDown ^ 2)) * q11EdgeS001G018082P06AtanH1)) = N3.frac (1703558667165098228414753480492675313273618882690822987906994054977919984712150844818681134017226187669695595426755193) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1703558667165098228414753480492675313273618882690822987906994054977919984712150844818681134017226187669695595426755193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1703558667165098228414753480492675313273618882690822987906994054977919984712150844818681134017226187669695595426755193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082P06AtanDown ^ 2)) * q11EdgeS001G018082P06AtanH1)) = q11EdgeS001G018082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P06AtanDown ^ 2) 0 5 q11EdgeS001G018082P06AtanH1 q11EdgeS001G018082P06AtanH0 q11EdgeS001G018082P06AtanH1_exact hBridge33
theorem q11EdgeS001G018082P06AtanP0_exact : (q11EdgeS001G018082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G018082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G018082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b2e8898deb5df7c5 : q11EdgeS001G018082P06AtanP1 = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G018082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P06AtanP1_exact : (q11EdgeS001G018082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G018082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G018082P06AtanP1 = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b2e8898deb5df7c5
  have hBridge2 : q11EdgeS001G018082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082P06AtanDown = N3.frac (20128918555) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20128918555 : Int) * (20128918555 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (405173362193823288025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanDown) = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P06AtanDown ^ 2) = (q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanDown) := pow_two q11EdgeS001G018082P06AtanDown
  have hBridge10 : (q11EdgeS001G018082P06AtanDown ^ 2) = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (405173362193823288025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (405173362193823288025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P06AtanP0 * (q11EdgeS001G018082P06AtanDown ^ 2)) = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (405173362193823288025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (405173362193823288025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P06AtanP0 * (q11EdgeS001G018082P06AtanDown ^ 2)) = q11EdgeS001G018082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P06AtanDown ^ 2) 0 q11EdgeS001G018082P06AtanP0 q11EdgeS001G018082P06AtanP1 q11EdgeS001G018082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5c21459f7ca2f1cf : q11EdgeS001G018082P06AtanP2 = N3.frac (164165453431447110523534647080822108400625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G018082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P06AtanP2_exact : (q11EdgeS001G018082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G018082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G018082P06AtanP2 = N3.frac (164165453431447110523534647080822108400625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5c21459f7ca2f1cf
  have hBridge2 : q11EdgeS001G018082P06AtanP1 = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b2e8898deb5df7c5
  have hBridge3 : q11EdgeS001G018082P06AtanDown = N3.frac (20128918555) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20128918555 : Int) * (20128918555 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (405173362193823288025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanDown) = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P06AtanDown ^ 2) = (q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanDown) := pow_two q11EdgeS001G018082P06AtanDown
  have hBridge10 : (q11EdgeS001G018082P06AtanDown ^ 2) = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (405173362193823288025 : Int) * (405173362193823288025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (164165453431447110523534647080822108400625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P06AtanP1 * (q11EdgeS001G018082P06AtanDown ^ 2)) = N3.frac (164165453431447110523534647080822108400625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (164165453431447110523534647080822108400625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (164165453431447110523534647080822108400625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P06AtanP1 * (q11EdgeS001G018082P06AtanDown ^ 2)) = q11EdgeS001G018082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P06AtanDown ^ 2) 1 q11EdgeS001G018082P06AtanP1 q11EdgeS001G018082P06AtanP2 q11EdgeS001G018082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_462342f2e85661d6 : q11EdgeS001G018082P06AtanP3 = N3.frac (66515468722892950260204210976777243826822583121572111465015625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G018082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P06AtanP3_exact : (q11EdgeS001G018082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G018082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G018082P06AtanP3 = N3.frac (66515468722892950260204210976777243826822583121572111465015625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_462342f2e85661d6
  have hBridge2 : q11EdgeS001G018082P06AtanP2 = N3.frac (164165453431447110523534647080822108400625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5c21459f7ca2f1cf
  have hBridge3 : q11EdgeS001G018082P06AtanDown = N3.frac (20128918555) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20128918555 : Int) * (20128918555 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (405173362193823288025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanDown) = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P06AtanDown ^ 2) = (q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanDown) := pow_two q11EdgeS001G018082P06AtanDown
  have hBridge10 : (q11EdgeS001G018082P06AtanDown ^ 2) = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (164165453431447110523534647080822108400625 : Int) * (405173362193823288025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (66515468722892950260204210976777243826822583121572111465015625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P06AtanP2 * (q11EdgeS001G018082P06AtanDown ^ 2)) = N3.frac (66515468722892950260204210976777243826822583121572111465015625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66515468722892950260204210976777243826822583121572111465015625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (66515468722892950260204210976777243826822583121572111465015625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P06AtanP2 * (q11EdgeS001G018082P06AtanDown ^ 2)) = q11EdgeS001G018082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P06AtanDown ^ 2) 2 q11EdgeS001G018082P06AtanP2 q11EdgeS001G018082P06AtanP3 q11EdgeS001G018082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f75d2ebeefc7bbc0 : q11EdgeS001G018082P06AtanP4 = N3.frac (26950296100352629875420874177543699285877214097403713876666101115072378195500390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G018082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P06AtanP4_exact : (q11EdgeS001G018082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G018082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G018082P06AtanP4 = N3.frac (26950296100352629875420874177543699285877214097403713876666101115072378195500390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f75d2ebeefc7bbc0
  have hBridge2 : q11EdgeS001G018082P06AtanP3 = N3.frac (66515468722892950260204210976777243826822583121572111465015625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_462342f2e85661d6
  have hBridge3 : q11EdgeS001G018082P06AtanDown = N3.frac (20128918555) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20128918555 : Int) * (20128918555 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (405173362193823288025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanDown) = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P06AtanDown ^ 2) = (q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanDown) := pow_two q11EdgeS001G018082P06AtanDown
  have hBridge10 : (q11EdgeS001G018082P06AtanDown ^ 2) = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66515468722892950260204210976777243826822583121572111465015625 : Int) * (405173362193823288025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (26950296100352629875420874177543699285877214097403713876666101115072378195500390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P06AtanP3 * (q11EdgeS001G018082P06AtanDown ^ 2)) = N3.frac (26950296100352629875420874177543699285877214097403713876666101115072378195500390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26950296100352629875420874177543699285877214097403713876666101115072378195500390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (26950296100352629875420874177543699285877214097403713876666101115072378195500390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P06AtanP3 * (q11EdgeS001G018082P06AtanDown ^ 2)) = q11EdgeS001G018082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P06AtanDown ^ 2) 3 q11EdgeS001G018082P06AtanP3 q11EdgeS001G018082P06AtanP4 q11EdgeS001G018082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fc872b5bde0f7983 : q11EdgeS001G018082P06AtanP5 = N3.frac (10919542083098959435583598839904285505387207368749424305480527979647567389986833769552733221109384765625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G018082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P06AtanP5_exact : (q11EdgeS001G018082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G018082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G018082P06AtanP5 = N3.frac (10919542083098959435583598839904285505387207368749424305480527979647567389986833769552733221109384765625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_fc872b5bde0f7983
  have hBridge2 : q11EdgeS001G018082P06AtanP4 = N3.frac (26950296100352629875420874177543699285877214097403713876666101115072378195500390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f75d2ebeefc7bbc0
  have hBridge3 : q11EdgeS001G018082P06AtanDown = N3.frac (20128918555) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20128918555 : Int) * (20128918555 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (405173362193823288025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanDown) = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P06AtanDown ^ 2) = (q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanDown) := pow_two q11EdgeS001G018082P06AtanDown
  have hBridge10 : (q11EdgeS001G018082P06AtanDown ^ 2) = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26950296100352629875420874177543699285877214097403713876666101115072378195500390625 : Int) * (405173362193823288025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (10919542083098959435583598839904285505387207368749424305480527979647567389986833769552733221109384765625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P06AtanP4 * (q11EdgeS001G018082P06AtanDown ^ 2)) = N3.frac (10919542083098959435583598839904285505387207368749424305480527979647567389986833769552733221109384765625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10919542083098959435583598839904285505387207368749424305480527979647567389986833769552733221109384765625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (10919542083098959435583598839904285505387207368749424305480527979647567389986833769552733221109384765625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P06AtanP4 * (q11EdgeS001G018082P06AtanDown ^ 2)) = q11EdgeS001G018082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P06AtanDown ^ 2) 4 q11EdgeS001G018082P06AtanP4 q11EdgeS001G018082P06AtanP5 q11EdgeS001G018082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9aa434444c57408e : q11EdgeS001G018082P06AtanP6 = N3.frac (4424307579426150323490627273284230428338428114329875364399582598262960415150832366364829738159794681780933574708281494140625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G018082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P06AtanP6_exact : (q11EdgeS001G018082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G018082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G018082P06AtanP6 = N3.frac (4424307579426150323490627273284230428338428114329875364399582598262960415150832366364829738159794681780933574708281494140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_9aa434444c57408e
  have hBridge2 : q11EdgeS001G018082P06AtanP5 = N3.frac (10919542083098959435583598839904285505387207368749424305480527979647567389986833769552733221109384765625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_fc872b5bde0f7983
  have hBridge3 : q11EdgeS001G018082P06AtanDown = N3.frac (20128918555) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20128918555 : Int) * (20128918555 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (405173362193823288025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanDown) = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P06AtanDown ^ 2) = (q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanDown) := pow_two q11EdgeS001G018082P06AtanDown
  have hBridge10 : (q11EdgeS001G018082P06AtanDown ^ 2) = N3.frac (405173362193823288025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10919542083098959435583598839904285505387207368749424305480527979647567389986833769552733221109384765625 : Int) * (405173362193823288025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (4424307579426150323490627273284230428338428114329875364399582598262960415150832366364829738159794681780933574708281494140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P06AtanP5 * (q11EdgeS001G018082P06AtanDown ^ 2)) = N3.frac (4424307579426150323490627273284230428338428114329875364399582598262960415150832366364829738159794681780933574708281494140625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4424307579426150323490627273284230428338428114329875364399582598262960415150832366364829738159794681780933574708281494140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (4424307579426150323490627273284230428338428114329875364399582598262960415150832366364829738159794681780933574708281494140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P06AtanP5 * (q11EdgeS001G018082P06AtanDown ^ 2)) = q11EdgeS001G018082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P06AtanDown ^ 2) 5 q11EdgeS001G018082P06AtanP5 q11EdgeS001G018082P06AtanP6 q11EdgeS001G018082P06AtanP5_exact hBridge19
def q11EdgeS001G018082P06AtanSeries : QI := ⟨((33682208492345720226358001004251657598256235587063287562376613968589034841745975384402828130702059609192277403393004580213442766025191017725373729381945 : Rat) / (9009 * 2 ^ 494)), ((33682208492764921423003787796685493761532279752265070501055382301163299368829162315140830939230323360041409527598823767379325448689822948699567583748551 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS001G018082P06AtanShifted : QI := ⟨((33682208492345720226358001004251657598256235587063287562376613968589034841745975384402828130702059609192277403393004580213442766025191017725373729381945 : Rat) / (9009 * 2 ^ 494)), ((33682208492764921423003787796685493761532279752265070501055382301163299368829162315140830939230323360041409527598823767379325448689822948699567583748551 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS001G018082P06AtanPositive : QI := ⟨((65814084728634415401330135519419499208213090484915507739347249546752546949333454544914064877165904652969097259982498687070878747408562186505548981722179985474005102313 : Rat) / (859165191650390625 * 2 ^ 494)), ((65814084728674393543014638232277888861455337226667109006039887667178431051880025476651372375926213641926295756529829276272147572905388338980665529665194177354957197591 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G018082P06AtanValue : QI := ⟨((823368305209 : Rat) / 549755813888), ((411684152605 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_bb7262f7e5242d8e : q11EdgeS001G018082P06AtanSeries.lo = N3.frac (33682208492345720226358001004251657598256235587063287562376613968589034841745975384402828130702059609192277403393004580213442766025191017725373729381945) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G018082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2dc1bc8b10a97611 : q11EdgeS001G018082P06AtanSeries.hi = N3.frac (33682208492764921423003787796685493761532279752265070501055382301163299368829162315140830939230323360041409527598823767379325448689822948699567583748551) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G018082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P06AtanSeries_exact : atser q11EdgeS001G018082P06AtanRatio = q11EdgeS001G018082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G018082P06AtanRatio q11EdgeS001G018082P06AtanDown q11EdgeS001G018082P06AtanUp q11EdgeS001G018082P06AtanH0 q11EdgeS001G018082P06AtanP6 q11EdgeS001G018082P06AtanSeries
    q11EdgeS001G018082P06AtanDown_exact q11EdgeS001G018082P06AtanUp_exact q11EdgeS001G018082P06AtanH0_exact q11EdgeS001G018082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P06AtanDown = N3.frac (20128918555) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G018082P06AtanUp = N3.frac (80515674221) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G018082P06AtanH0 = N3.frac (1703558667165098228414753480492675313273618882690822987906994054977919984712150844818681134017226187669695595426755193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_980f5d6bf3aac28f
  have hBridge7 : q11EdgeS001G018082P06AtanP6 = N3.frac (4424307579426150323490627273284230428338428114329875364399582598262960415150832366364829738159794681780933574708281494140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_9aa434444c57408e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (20128918555 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20128918555 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G018082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (20128918555 : Int) * (1703558667165098228414753480492675313273618882690822987906994054977919984712150844818681134017226187669695595426755193 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (34290793665030614978335359569239842654943784919793675169501633247519743695577729474229676289147785898616447881987385747820306115 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanH0) = N3.frac (34290793665030614978335359569239842654943784919793675169501633247519743695577729474229676289147785898616447881987385747820306115) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20128918555 : Int) * (4424307579426150323490627273284230428338428114329875364399582598262960415150832366364829738159794681780933574708281494140625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (89056526928538173498729739689800001657876983490068289613300144596430414669760092743015579215860482725090554277168006079570350341796875 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanP6) = N3.frac (89056526928538173498729739689800001657876983490068289613300144596430414669760092743015579215860482725090554277168006079570350341796875) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (89056526928538173498729739689800001657876983490068289613300144596430414669760092743015579215860482725090554277168006079570350341796875 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (89056526928538173498729739689800001657876983490068289613300144596430414669760092743015579215860482725090554277168006079570350341796875 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanP6) / (13 : Rat)) = N3.frac (89056526928538173498729739689800001657876983490068289613300144596430414669760092743015579215860482725090554277168006079570350341796875) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((34290793665030614978335359569239842654943784919793675169501633247519743695577729474229676289147785898616447881987385747820306115 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (89056526928538173498729739689800001657876983490068289613300144596430414669760092743015579215860482725090554277168006079570350341796875 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (33682208492345720226358001004251657598256235587063287562376613968589034841745975384402828130702059609192277403393004580213442766025191017725373729381945 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanH0) - ((q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanP6) / (13 : Rat))) = N3.frac (33682208492345720226358001004251657598256235587063287562376613968589034841745975384402828130702059609192277403393004580213442766025191017725373729381945) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((34290793665030614978335359569239842654943784919793675169501633247519743695577729474229676289147785898616447881987385747820306115 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (89056526928538173498729739689800001657876983490068289613300144596430414669760092743015579215860482725090554277168006079570350341796875 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (33682208492345843658704323958160126837675445649865585379875731203238438875746386036957560418190601428785070586022061555721670920881617302230947459850695 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanH0) + ((q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanP6) / (13 : Rat))) = N3.frac (33682208492345843658704323958160126837675445649865585379875731203238438875746386036957560418190601428785070586022061555721670920881617302230947459850695) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((80515674221 : Int) * 274877906944 - (20128918555 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G018082P06AtanUp - q11EdgeS001G018082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((33682208492345843658704323958160126837675445649865585379875731203238438875746386036957560418190601428785070586022061555721670920881617302230947459850695 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (33682208492764921423003787796685493761532279752265070501055382301163299368829162315140830939230323360041409527598823767379325448689822948699567583748551 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanH0) + ((q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G018082P06AtanUp - q11EdgeS001G018082P06AtanDown)) = N3.frac (33682208492764921423003787796685493761532279752265070501055382301163299368829162315140830939230323360041409527598823767379325448689822948699567583748551) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G018082P06AtanSeries.lo = N3.frac (33682208492345720226358001004251657598256235587063287562376613968589034841745975384402828130702059609192277403393004580213442766025191017725373729381945) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bb7262f7e5242d8e
  have hBridge52 : q11EdgeS001G018082P06AtanSeries.hi = N3.frac (33682208492764921423003787796685493761532279752265070501055382301163299368829162315140830939230323360041409527598823767379325448689822948699567583748551) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2dc1bc8b10a97611
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (33682208492345720226358001004251657598256235587063287562376613968589034841745975384402828130702059609192277403393004580213442766025191017725373729381945 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (33682208492345720226358001004251657598256235587063287562376613968589034841745975384402828130702059609192277403393004580213442766025191017725373729381945 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanH0) - ((q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanP6) / (13 : Rat))) = q11EdgeS001G018082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (33682208492764921423003787796685493761532279752265070501055382301163299368829162315140830939230323360041409527598823767379325448689822948699567583748551 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (33682208492764921423003787796685493761532279752265070501055382301163299368829162315140830939230323360041409527598823767379325448689822948699567583748551 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanH0) + ((q11EdgeS001G018082P06AtanDown * q11EdgeS001G018082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G018082P06AtanUp - q11EdgeS001G018082P06AtanDown)) = q11EdgeS001G018082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ae82fcb31d3caadb : q11EdgeS001G018082P06AtanShifted.lo = N3.frac (33682208492345720226358001004251657598256235587063287562376613968589034841745975384402828130702059609192277403393004580213442766025191017725373729381945) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G018082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e4fa675bb8771263 : q11EdgeS001G018082P06AtanShifted.hi = N3.frac (33682208492764921423003787796685493761532279752265070501055382301163299368829162315140830939230323360041409527598823767379325448689822948699567583748551) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G018082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P06AtanShifted_exact : atanS q11EdgeS001G018082P06AtanReduced = q11EdgeS001G018082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G018082P06AtanReduced q11EdgeS001G018082P06AtanRatio q11EdgeS001G018082P06AtanIndex q11EdgeS001G018082P06AtanSeries q11EdgeS001G018082P06AtanShifted
    q11EdgeS001G018082P06AtanIndex_exact q11EdgeS001G018082P06AtanRatio_exact q11EdgeS001G018082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P06AtanSeries.lo = N3.frac (33682208492345720226358001004251657598256235587063287562376613968589034841745975384402828130702059609192277403393004580213442766025191017725373729381945) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bb7262f7e5242d8e
  have hBridge5 : q11EdgeS001G018082P06AtanSeries.hi = N3.frac (33682208492764921423003787796685493761532279752265070501055382301163299368829162315140830939230323360041409527598823767379325448689822948699567583748551) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2dc1bc8b10a97611
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (33682208492345720226358001004251657598256235587063287562376613968589034841745975384402828130702059609192277403393004580213442766025191017725373729381945 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (33682208492345720226358001004251657598256235587063287562376613968589034841745975384402828130702059609192277403393004580213442766025191017725373729381945 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G018082P06AtanSeries.lo) = N3.frac (33682208492345720226358001004251657598256235587063287562376613968589034841745975384402828130702059609192277403393004580213442766025191017725373729381945) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (33682208492764921423003787796685493761532279752265070501055382301163299368829162315140830939230323360041409527598823767379325448689822948699567583748551 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (33682208492764921423003787796685493761532279752265070501055382301163299368829162315140830939230323360041409527598823767379325448689822948699567583748551 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G018082P06AtanSeries.hi) = N3.frac (33682208492764921423003787796685493761532279752265070501055382301163299368829162315140830939230323360041409527598823767379325448689822948699567583748551) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G018082P06AtanShifted.lo = N3.frac (33682208492345720226358001004251657598256235587063287562376613968589034841745975384402828130702059609192277403393004580213442766025191017725373729381945) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ae82fcb31d3caadb
  have hBridge17 : q11EdgeS001G018082P06AtanShifted.hi = N3.frac (33682208492764921423003787796685493761532279752265070501055382301163299368829162315140830939230323360041409527598823767379325448689822948699567583748551) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e4fa675bb8771263
  have hInt18 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (33682208492345720226358001004251657598256235587063287562376613968589034841745975384402828130702059609192277403393004580213442766025191017725373729381945 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (33682208492345720226358001004251657598256235587063287562376613968589034841745975384402828130702059609192277403393004580213442766025191017725373729381945 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G018082P06AtanSeries.lo) = q11EdgeS001G018082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (33682208492764921423003787796685493761532279752265070501055382301163299368829162315140830939230323360041409527598823767379325448689822948699567583748551 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (33682208492764921423003787796685493761532279752265070501055382301163299368829162315140830939230323360041409527598823767379325448689822948699567583748551 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G018082P06AtanSeries.hi) = q11EdgeS001G018082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G018082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e51862deec458fbe : q11EdgeS001G018082P06AtanPositive.lo = N3.frac (65814084728634415401330135519419499208213090484915507739347249546752546949333454544914064877165904652969097259982498687070878747408562186505548981722179985474005102313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G018082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1b2a607d0ba2305 : q11EdgeS001G018082P06AtanPositive.hi = N3.frac (65814084728674393543014638232277888861455337226667109006039887667178431051880025476651372375926213641926295756529829276272147572905388338980665529665194177354957197591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G018082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P06AtanPositive_exact : atanP q11EdgeS001G018082P06AtanMagnitude = q11EdgeS001G018082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G018082P06AtanMagnitude q11EdgeS001G018082P06AtanReduced q11EdgeS001G018082P06AtanShifted q11EdgeS001G018082P06AtanPositive
    q11EdgeS001G018082P06AtanReduced_exact q11EdgeS001G018082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P06AtanMagnitude = N3.frac (7020406405224752598921) (514094385850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt7 : (1 : Int) * 514094385850000000000 < (7020406405224752598921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6506312019374752598920 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G018082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G018082P06AtanShifted.lo = N3.frac (33682208492345720226358001004251657598256235587063287562376613968589034841745975384402828130702059609192277403393004580213442766025191017725373729381945) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ae82fcb31d3caadb
  have hBridge24 : q11EdgeS001G018082P06AtanShifted.hi = N3.frac (33682208492764921423003787796685493761532279752265070501055382301163299368829162315140830939230323360041409527598823767379325448689822948699567583748551) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e4fa675bb8771263
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (33682208492764921423003787796685493761532279752265070501055382301163299368829162315140830939230323360041409527598823767379325448689822948699567583748551 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65814084728634415401330135519419499208213090484915507739347249546752546949333454544914064877165904652969097259982498687070878747408562186505548981722179985474005102313 : Int) * 100000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082P06AtanShifted.hi) = N3.frac (65814084728634415401330135519419499208213090484915507739347249546752546949333454544914064877165904652969097259982498687070878747408562186505548981722179985474005102313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (33682208492345720226358001004251657598256235587063287562376613968589034841745975384402828130702059609192277403393004580213442766025191017725373729381945 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65814084728674393543014638232277888861455337226667109006039887667178431051880025476651372375926213641926295756529829276272147572905388338980665529665194177354957197591 : Int) * 200000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082P06AtanShifted.lo) = N3.frac (65814084728674393543014638232277888861455337226667109006039887667178431051880025476651372375926213641926295756529829276272147572905388338980665529665194177354957197591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G018082P06AtanPositive.lo = N3.frac (65814084728634415401330135519419499208213090484915507739347249546752546949333454544914064877165904652969097259982498687070878747408562186505548981722179985474005102313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e51862deec458fbe
  have hBridge46 : q11EdgeS001G018082P06AtanPositive.hi = N3.frac (65814084728674393543014638232277888861455337226667109006039887667178431051880025476651372375926213641926295756529829276272147572905388338980665529665194177354957197591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c1b2a607d0ba2305
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (65814084728634415401330135519419499208213090484915507739347249546752546949333454544914064877165904652969097259982498687070878747408562186505548981722179985474005102313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65814084728634415401330135519419499208213090484915507739347249546752546949333454544914064877165904652969097259982498687070878747408562186505548981722179985474005102313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082P06AtanShifted.hi) = q11EdgeS001G018082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (65814084728674393543014638232277888861455337226667109006039887667178431051880025476651372375926213641926295756529829276272147572905388338980665529665194177354957197591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65814084728674393543014638232277888861455337226667109006039887667178431051880025476651372375926213641926295756529829276272147572905388338980665529665194177354957197591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082P06AtanShifted.lo) = q11EdgeS001G018082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G018082P06AtanValue_exact : atanI q11EdgeS001G018082P06AtanArgument = q11EdgeS001G018082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G018082P06AtanArgument q11EdgeS001G018082P06AtanMagnitude q11EdgeS001G018082P06AtanPositive q11EdgeS001G018082P06AtanValue
    q11EdgeS001G018082P06AtanMagnitude_exact q11EdgeS001G018082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P06AtanArgument = N3.frac (7020406405224752598921) (514094385850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt7 : (0 : Int) * 514094385850000000000 ≤ (7020406405224752598921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7020406405224752598921 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G018082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082P06AtanPositive.lo = N3.frac (65814084728634415401330135519419499208213090484915507739347249546752546949333454544914064877165904652969097259982498687070878747408562186505548981722179985474005102313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e51862deec458fbe
  have hBridge10 : q11EdgeS001G018082P06AtanPositive.hi = N3.frac (65814084728674393543014638232277888861455337226667109006039887667178431051880025476651372375926213641926295756529829276272147572905388338980665529665194177354957197591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c1b2a607d0ba2305
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1646736610418 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (65814084728634415401330135519419499208213090484915507739347249546752546949333454544914064877165904652969097259982498687070878747408562186505548981722179985474005102313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7654173900849295903814448854843699579322766488329610613735331400926994721476046966830865649458689293049741810644912649312204599206901775792393890971384978296052645888 rfl
  have hInt13 : (65814084728634415401330135519419499208213090484915507739347249546752546949333454544914064877165904652969097259982498687070878747408562186505548981722179985474005102313 : Int) * 1099511627776 < ((1646736610418 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36289314676958163490743065900166667996441484554277772352030520238549527145754060020143880729445996907229759474468762765789499795941079727839431414628615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G018082P06AtanPositive.lo) = N3.frac (1646736610418) 1099511627776 := root129_rdn_cert (1646736610418 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1646736610420 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (65814084728674393543014638232277888861455337226667109006039887667178431051880025476651372375926213641926295756529829276272147572905388338980665529665194177354957197591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7667116962028972957272867514292243078293925641448259313142423716351584855777887569254557779608130824265612485815491240789515033661487236298047188266226466087675887615 rfl
  have hInt17 : (65814084728674393543014638232277888861455337226667109006039887667178431051880025476651372375926213641926295756529829276272147572905388338980665529665194177354957197591 : Int) * 1099511627776 ≤ (1646736610420 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36276371615778486437284647240718124497470325401159123652623427923124937011452219417720188599296555376013888799298184174312189361486494267333778117333773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G018082P06AtanPositive.hi) = N3.frac (1646736610420) 1099511627776 := root129_rup_cert (1646736610420 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G018082P06AtanValue.lo = N3.frac (823368305209) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G018082P06AtanValue.hi = N3.frac (411684152605) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1646736610418 : Int) * 549755813888 = (823368305209 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G018082P06AtanPositive.lo) = q11EdgeS001G018082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1646736610420 : Int) * 274877906944 = (411684152605 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G018082P06AtanPositive.hi) = q11EdgeS001G018082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G018082P06 : EV := ⟨⟨((-423909383989 : Rat) / 549755813888), ((-105977345997 : Rat) / 137438953472)⟩, ⟨((747763230155 : Rat) / 2199023255552), ((747763230157 : Rat) / 2199023255552)⟩, ⟨((823368305209 : Rat) / 549755813888), ((411684152605 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G018082P06AtU_exact : edge q11EdgeS001G018082P06U q11EdgeS001G018082Y = q11EdgeS001G018082P06 := by
  refine q11Edge082_exact q11EdgeS001G018082P06U q11EdgeS001G018082Y q11EdgeS001G018082P06LogArgument q11EdgeS001G018082P06AtanArgument q11EdgeS001G018082P06LogValue q11EdgeS001G018082P06AtanValue q11EdgeS001G018082P06
    q11EdgeS001G018082P06LogArgument_exact q11EdgeS001G018082P06AtanArgument_exact q11EdgeS001G018082P06LogValue_exact q11EdgeS001G018082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P06U = N3.frac (7020406405224752598921) (5010079633781296645000) := rfl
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
  have hInt18 : (0 : Int) * 5010079633781296645000 ≤ (7020406405224752598921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7020406405224752598921 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G018082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002015926756259329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002015926756259328 rfl
  have hInt22 : (0 : Int) * 1002015926756259329 ≤ (102818877170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102818877170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G018082P06LogValue.lo = N3.frac (747763230155) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G018082P06LogValue.hi = N3.frac (747763230157) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (747763230155 : Int) * (2199023255552 : Int) = (747763230155 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P06LogValue.lo) = N3.frac (747763230155) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (747763230157 : Int) * (2199023255552 : Int) = (747763230157 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P06LogValue.hi) = N3.frac (747763230157) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G018082P06AtanValue.lo = N3.frac (823368305209) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G018082P06AtanValue.hi = N3.frac (411684152605) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((747763230155 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1451260025397 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1451260025397) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7020406405224752598921 : Int) * (-1451260025397 : Int) * (11017281626852518864255755223040000 : Int) = (-10188435177943735930203132214796637 : Int) * 5010079633781296645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10188435177943735930203132214796637) (11017281626852518864255755223040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4303625635489265181349904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (102818877170000000 : Int) * (823368305209 : Int) * (4303625635489265181349904384 : Int) = (661389098741837829519765625 : Int) * 1002015926756259329 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G018082Y * q11EdgeS001G018082P06AtanValue.lo) = N3.frac (661389098741837829519765625) (4303625635489265181349904384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4303625635489265181349904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10188435177943735930203132214796637 : Int) * 4303625635489265181349904384 + (661389098741837829519765625 : Int) * 11017281626852518864255755223040000) * (11017281626852518864255755223040000 : Int) = (-8495279085164631086632532214796637 : Int) * 11017281626852518864255755223040000 * 4303625635489265181349904384 := rfl
  have hBridge57 : ((q11EdgeS001G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P06AtanValue.lo)) = N3.frac (-8495279085164631086632532214796637) (11017281626852518864255755223040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((747763230157 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1451260025395 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1451260025395) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2203456325370503772851151044608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7020406405224752598921 : Int) * (-1451260025395 : Int) * (2203456325370503772851151044608000 : Int) = (-2037687035585939023478536541919759 : Int) * 5010079633781296645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P06LogValue.hi) - (1 : Rat))) = N3.frac (-2037687035585939023478536541919759) (2203456325370503772851151044608000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2151812817744632590674952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (102818877170000000 : Int) * (411684152605 : Int) * (2151812817744632590674952192 : Int) = (330694549371320550998828125 : Int) * 1002015926756259329 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G018082Y * q11EdgeS001G018082P06AtanValue.hi) = N3.frac (330694549371320550998828125) (2151812817744632590674952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2203456325370503772851151044608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2151812817744632590674952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2203456325370503772851151044608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2037687035585939023478536541919759 : Int) * 2151812817744632590674952192 + (330694549371320550998828125 : Int) * 2203456325370503772851151044608000) * (2203456325370503772851151044608000 : Int) = (-1699055817029706779255736541919759 : Int) * 2203456325370503772851151044608000 * 2151812817744632590674952192 := rfl
  have hBridge77 : ((q11EdgeS001G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P06AtanValue.hi)) = N3.frac (-1699055817029706779255736541919759) (2203456325370503772851151044608000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11017281626852518864255755223040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-847818767978 : Int) * 11017281626852518864255755223040000 ≤ (-8495279085164631086632532214796637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3986406393451045245902579132530688 rfl
  have hInt80 : (-8495279085164631086632532214796637 : Int) * 1099511627776 < ((-847818767978 : Int)+1) * 11017281626852518864255755223040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7030875233401473618353176090509311 rfl
  have hBridge81 : (rdn ((q11EdgeS001G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P06AtanValue.lo))) = N3.frac (-847818767978) 1099511627776 := root129_rdn_cert (-847818767978 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2203456325370503772851151044608000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-847818767976 : Int)-1) * 2203456325370503772851151044608000 < (-1699055817029706779255736541919759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2133634547035944253891650850390015 rfl
  have hInt84 : (-1699055817029706779255736541919759 : Int) * 1099511627776 ≤ (-847818767976 : Int) * 2203456325370503772851151044608000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69821778334559518959500194217984 rfl
  have hBridge85 : (rup ((q11EdgeS001G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P06AtanValue.hi))) = N3.frac (-847818767976) 1099511627776 := root129_rup_cert (-847818767976 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G018082P06.g.lo = N3.frac (-423909383989) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-847818767978 : Int) * 549755813888 = (-423909383989 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P06AtanValue.lo))) = q11EdgeS001G018082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G018082P06.g.hi = N3.frac (-105977345997) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-847818767976 : Int) * 137438953472 = (-105977345997 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P06AtanValue.hi))) = q11EdgeS001G018082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G018082P06.l.lo = N3.frac (747763230155) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (747763230155 : Int) * 2199023255552 = (747763230155 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P06LogValue.lo) = q11EdgeS001G018082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G018082P06.l.hi = N3.frac (747763230157) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (747763230157 : Int) * 2199023255552 = (747763230157 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P06LogValue.hi) = q11EdgeS001G018082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G018082P06.a.lo = N3.frac (823368305209) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (823368305209 : Int) * 549755813888 = (823368305209 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G018082P06AtanValue.lo = q11EdgeS001G018082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G018082P06.a.hi = N3.frac (411684152605) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (411684152605 : Int) * 274877906944 = (411684152605 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G018082P06AtanValue.hi = q11EdgeS001G018082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G018082P06_exact : edge (q11EdgeS001G018082X - pinnedEdge 6) q11EdgeS001G018082Y = q11EdgeS001G018082P06 := by
  rw [q11EdgeS001G018082P06U_exact]
  exact q11EdgeS001G018082P06AtU_exact

end Li2Lean.P0.Q11Data
end
