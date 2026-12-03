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
def q11EdgeS001G018082P04U : Rat := ((8272926313670076760171 : Rat) / 5010079633781296645000)
def q11EdgeS001G018082P04LogArgument : Rat := ((68705602828977253971568415423567263851949241 : Rat) / 25100897936830131506501887017488256025000000)
def q11EdgeS001G018082P04AtanArgument : Rat := ((8272926313670076760171 : Rat) / 514094385850000000000)
theorem q11EdgeS001G018082P04U_exact : q11EdgeS001G018082X - pinnedEdge 4 = q11EdgeS001G018082P04U := by
  have hBridge1 : q11EdgeS001G018082X = N3.frac (12030486039006049243921) (5010079633781296645000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030486039006049243921 : Int) * 32 - (24 : Int) * 5010079633781296645000) * (5010079633781296645000 : Int) = (8272926313670076760171 : Int) * 5010079633781296645000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G018082X - pinnedEdge 4) = N3.frac (8272926313670076760171) (5010079633781296645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G018082P04U = N3.frac (8272926313670076760171) (5010079633781296645000) := rfl
  have hInt9 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8272926313670076760171 : Int) * 5010079633781296645000 = (8272926313670076760171 : Int) * 5010079633781296645000 := rfl
  have hBridge12 : (q11EdgeS001G018082X - pinnedEdge 4) = q11EdgeS001G018082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G018082P04LogArgument_exact : q11EdgeS001G018082P04U ^ 2 + q11EdgeS001G018082Y ^ 2 = q11EdgeS001G018082P04LogArgument := by
  have hBridge1 : q11EdgeS001G018082P04U = N3.frac (8272926313670076760171) (5010079633781296645000) := rfl
  have hInt2 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8272926313670076760171 : Int) * (8272926313670076760171 : Int) * (25100897936830131506501887017488256025000000 : Int) = (68441309791414765291345915423567263851949241 : Int) * 5010079633781296645000 * 5010079633781296645000 := rfl
  have hBridge6 : (q11EdgeS001G018082P04U * q11EdgeS001G018082P04U) = N3.frac (68441309791414765291345915423567263851949241) (25100897936830131506501887017488256025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P04U ^ 2) = (q11EdgeS001G018082P04U * q11EdgeS001G018082P04U) := pow_two q11EdgeS001G018082P04U
  have hBridge8 : (q11EdgeS001G018082P04U ^ 2) = N3.frac (68441309791414765291345915423567263851949241) (25100897936830131506501887017488256025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68441309791414765291345915423567263851949241 : Int) * 1004035917473205260260075480699530241 + (10571721502499547208900000000000000 : Int) * 25100897936830131506501887017488256025000000) * (25100897936830131506501887017488256025000000 : Int) = (68705602828977253971568415423567263851949241 : Int) * 25100897936830131506501887017488256025000000 * 1004035917473205260260075480699530241 := rfl
  have hBridge21 : ((q11EdgeS001G018082P04U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = N3.frac (68705602828977253971568415423567263851949241) (25100897936830131506501887017488256025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G018082P04LogArgument = N3.frac (68705602828977253971568415423567263851949241) (25100897936830131506501887017488256025000000) := rfl
  have hInt23 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68705602828977253971568415423567263851949241 : Int) * 25100897936830131506501887017488256025000000 = (68705602828977253971568415423567263851949241 : Int) * 25100897936830131506501887017488256025000000 := rfl
  have hBridge26 : ((q11EdgeS001G018082P04U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = q11EdgeS001G018082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G018082P04AtanArgument_exact : q11EdgeS001G018082P04U / q11EdgeS001G018082Y = q11EdgeS001G018082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G018082P04U = N3.frac (8272926313670076760171) (5010079633781296645000) := rfl
  have hBridge2 : q11EdgeS001G018082Y = N3.frac (102818877170000000) (1002015926756259329) := rfl
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102818877170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8272926313670076760171 : Int) * 1002015926756259329 * (514094385850000000000 : Int) = (8272926313670076760171 : Int) * 5010079633781296645000 * (102818877170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G018082P04U / q11EdgeS001G018082Y) = N3.frac (8272926313670076760171) (514094385850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G018082P04AtanArgument = N3.frac (8272926313670076760171) (514094385850000000000) := rfl
  have hInt10 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8272926313670076760171 : Int) * 514094385850000000000 = (8272926313670076760171 : Int) * 514094385850000000000 := rfl
  have hBridge13 : (q11EdgeS001G018082P04U / q11EdgeS001G018082Y) = q11EdgeS001G018082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G018082P04LogK : Int := 2
def q11EdgeS001G018082P04LogDown : Rat := ((752389510067 : Rat) / 1099511627776)
def q11EdgeS001G018082P04LogUp : Rat := ((188097377517 : Rat) / 274877906944)
def q11EdgeS001G018082P04LogY : Rat := ((-347122117709 : Rat) / 1851901137843)
theorem q11EdgeS001G018082P04LogK_exact : logRed q11EdgeS001G018082P04LogArgument = q11EdgeS001G018082P04LogK := by
  have hBridge1 : q11EdgeS001G018082P04LogArgument = N3.frac (68705602828977253971568415423567263851949241) (25100897936830131506501887017488256025000000) := rfl
  have hInt2 : (25100897936830131506501887017488256025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2096851755059214603766867610764555141035639 : Int) * 68705602828977253971568415423567263851949241 + (5739454589907615518867645000225634383566144 : Int) * 25100897936830131506501887017488256025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G018082P04LogArgument.num = (68705602828977253971568415423567263851949241 : Int) ∧ q11EdgeS001G018082P04LogArgument.den = (25100897936830131506501887017488256025000000 : Nat) := N3.canonical hInt2 (-2096851755059214603766867610764555141035639) (5739454589907615518867645000225634383566144) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68705602828977253971568415423567263851949241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68705602828977253971568415423567263851949241 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68705602828977253971568415423567263851949241 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (68705602828977253971568415423567263851949241 : Int) * 1 * (50201795873660263013003774034976512050000000 : Int) = (68705602828977253971568415423567263851949241 : Int) * 25100897936830131506501887017488256025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G018082P04LogArgument / pow2z (1 : Int)) = N3.frac (68705602828977253971568415423567263851949241) (50201795873660263013003774034976512050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50201795873660263013003774034976512050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50201795873660263013003774034976512049999999 rfl
  have hInt41 : (4 : Int) * 50201795873660263013003774034976512050000000 < (68705602828977253971568415423567263851949241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5309624992290709862690150130795743355847722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G018082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G018082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G018082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68705602828977253971568415423567263851949241 : Int) - (Nat.log2 25100897936830131506501887017488256025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G018082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G018082P04LogDown_exact : rdn (q11EdgeS001G018082P04LogArgument / pow2z q11EdgeS001G018082P04LogK) = q11EdgeS001G018082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G018082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G018082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P04LogArgument = N3.frac (68705602828977253971568415423567263851949241) (25100897936830131506501887017488256025000000) := rfl
  have hInt10 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100403591747320526026007548069953024100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68705602828977253971568415423567263851949241 : Int) * 1 * (100403591747320526026007548069953024100000000 : Int) = (68705602828977253971568415423567263851949241 : Int) * 25100897936830131506501887017488256025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P04LogArgument / pow2z q11EdgeS001G018082P04LogK) = N3.frac (68705602828977253971568415423567263851949241) (100403591747320526026007548069953024100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100403591747320526026007548069953024100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (752389510067 : Int) * 100403591747320526026007548069953024100000000 ≤ (68705602828977253971568415423567263851949241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86556018837207673719519544179150227737718016 rfl
  have hInt18 : (68705602828977253971568415423567263851949241 : Int) * 1099511627776 < ((752389510067 : Int)+1) * 100403591747320526026007548069953024100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13847572910112852306488003890802796362281983 rfl
  have hBridge19 : (rdn (q11EdgeS001G018082P04LogArgument / pow2z q11EdgeS001G018082P04LogK)) = N3.frac (752389510067) 1099511627776 := root129_rdn_cert (752389510067 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082P04LogDown = N3.frac (752389510067) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752389510067 : Int) * 1099511627776 = (752389510067 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G018082P04LogArgument / pow2z q11EdgeS001G018082P04LogK)) = q11EdgeS001G018082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082P04LogUp_exact : rup (q11EdgeS001G018082P04LogArgument / pow2z q11EdgeS001G018082P04LogK) = q11EdgeS001G018082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G018082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G018082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P04LogArgument = N3.frac (68705602828977253971568415423567263851949241) (25100897936830131506501887017488256025000000) := rfl
  have hInt10 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100403591747320526026007548069953024100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68705602828977253971568415423567263851949241 : Int) * 1 * (100403591747320526026007548069953024100000000 : Int) = (68705602828977253971568415423567263851949241 : Int) * 25100897936830131506501887017488256025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P04LogArgument / pow2z q11EdgeS001G018082P04LogK) = N3.frac (68705602828977253971568415423567263851949241) (100403591747320526026007548069953024100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100403591747320526026007548069953024100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((752389510068 : Int)-1) * 100403591747320526026007548069953024100000000 < (68705602828977253971568415423567263851949241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86556018837207673719519544179150227737718015 rfl
  have hInt18 : (68705602828977253971568415423567263851949241 : Int) * 1099511627776 ≤ (752389510068 : Int) * 100403591747320526026007548069953024100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13847572910112852306488003890802796362281984 rfl
  have hBridge19 : (rup (q11EdgeS001G018082P04LogArgument / pow2z q11EdgeS001G018082P04LogK)) = N3.frac (752389510068) 1099511627776 := root129_rup_cert (752389510068 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082P04LogUp = N3.frac (188097377517) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752389510068 : Int) * 274877906944 = (188097377517 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G018082P04LogArgument / pow2z q11EdgeS001G018082P04LogK)) = q11EdgeS001G018082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082P04LogY_exact : logCoordinate q11EdgeS001G018082P04LogDown = q11EdgeS001G018082P04LogY := by
  have hBridge1 : q11EdgeS001G018082P04LogDown = N3.frac (752389510067) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((752389510067 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-347122117709 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G018082P04LogDown - (1 : Rat)) = N3.frac (-347122117709) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((752389510067 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1851901137843 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G018082P04LogDown + (1 : Rat)) = N3.frac (1851901137843) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-347122117709 : Int) * 1099511627776 * (1851901137843 : Int) = (-347122117709 : Int) * 1099511627776 * (1851901137843 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G018082P04LogDown - (1 : Rat)) / (q11EdgeS001G018082P04LogDown + (1 : Rat))) = N3.frac (-347122117709) (1851901137843) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G018082P04LogDown = ((q11EdgeS001G018082P04LogDown - (1 : Rat)) / (q11EdgeS001G018082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G018082P04LogDown = N3.frac (-347122117709) (1851901137843) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G018082P04LogY = N3.frac (-347122117709) (1851901137843) := rfl
  have hInt23 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-347122117709 : Int) * 1851901137843 = (-347122117709 : Int) * 1851901137843 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G018082P04LogDown = q11EdgeS001G018082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G018082P04LogH0 : Rat := ((20538160105490339128136983953049361045873851233454025803819747594010652660579521167857005517848030273292356562039302893675532 : Rat) / 20295334113801947607634309618167795767414179908421318074675700289400795844224787297081958698825651555578473671121188414913985)
def q11EdgeS001G018082P04LogH1 : Rat := ((2015257739592504923517621008067432179089382746300621349016980130853487870884078604997595714499042387 : Rat) / 5917804425347854290645166236168642389410202194186934801445995034733551350275828999727382267774338265)
def q11EdgeS001G018082P04LogH2 : Rat := ((354012214799445629872454635511399437830004286972482693087113946269843416672 : Rat) / 1725539920668309489226192820263342078890448360282320608269107603062196071985)
def q11EdgeS001G018082P04LogH3 : Rat := ((14779570868479999461929841759307291888660617723055 : Rat) / 100628131780308916464366274814819032042188119896053)
def q11EdgeS001G018082P04LogH4 : Rat := ((479127900607545760695028 : Rat) / 4191657340865130994846571)
def q11EdgeS001G018082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082P04LogP1 : Rat := ((120493764602780851408681 : Rat) / 3429537824344198086692649)
def q11EdgeS001G018082P04LogP2 : Rat := ((14518747308150363670058106755542363102082159761 : Rat) / 11761729688607535690640213939394432316619390637201)
def q11EdgeS001G018082P04LogP3 : Rat := ((1749418520475528060368526999328434776222287391038123031575575744285241 : Rat) / 40337296846791650397495416577584620026010481149456845388109008902752635449)
def q11EdgeS001G018082P04LogP4 : Rat := ((210794023397923431123776884554487939926661433957732323087462179568706754359677827470327577121 : Rat) / 138338285267871918482614275650695536375822908435538735618218065747018083512941457136484260805114401)
def q11EdgeS001G018082P04LogP5 : Rat := ((25399365434982464895560336438080577535348577386047127040362528456024777007467992629935574087172301838165454516387401 : Rat) / 474436381881084489529113731333792628329162647209848993953457928843135487267592430321396437115404841558977306597638170738249)
def q11EdgeS001G018082P04LogP6 : Rat := ((3060465159782785591402885251688236178503006330470205984604095696425496036107204195088648244187574884458643108608218068380451137669970428081 : Rat) / 1627097516906187621880679737180775066416497967540572481463620705055294204343078759114765194051242004971266428085526148762321251956369994115091431601)
theorem q11EdgeS001G018082P04LogH6_exact : hsum (q11EdgeS001G018082P04LogY ^ 2) 6 0 = q11EdgeS001G018082P04LogH6 := by
  have hBridge1 : q11EdgeS001G018082P04LogY = N3.frac (-347122117709) (1851901137843) := rfl
  have hInt2 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347122117709 : Int) * (-347122117709 : Int) * (3429537824344198086692649 : Int) = (120493764602780851408681 : Int) * 1851901137843 * 1851901137843 := rfl
  have hBridge6 : (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogY) = N3.frac (120493764602780851408681) (3429537824344198086692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P04LogY ^ 2) = (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogY) := pow_two q11EdgeS001G018082P04LogY
  have hBridge8 : (q11EdgeS001G018082P04LogY ^ 2) = N3.frac (120493764602780851408681) (3429537824344198086692649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G018082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G018082P04LogH5_exact : hsum (q11EdgeS001G018082P04LogY ^ 2) 5 1 = q11EdgeS001G018082P04LogH5 := by
  have hBridge1 : q11EdgeS001G018082P04LogY = N3.frac (-347122117709) (1851901137843) := rfl
  have hInt2 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347122117709 : Int) * (-347122117709 : Int) * (3429537824344198086692649 : Int) = (120493764602780851408681 : Int) * 1851901137843 * 1851901137843 := rfl
  have hBridge6 : (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogY) = N3.frac (120493764602780851408681) (3429537824344198086692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P04LogY ^ 2) = (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogY) := pow_two q11EdgeS001G018082P04LogY
  have hBridge8 : (q11EdgeS001G018082P04LogY ^ 2) = N3.frac (120493764602780851408681) (3429537824344198086692649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120493764602780851408681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3429537824344198086692649 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G018082P04LogY ^ 2) * q11EdgeS001G018082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082P04LogY ^ 2) * q11EdgeS001G018082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082P04LogY ^ 2) * q11EdgeS001G018082P04LogH6)) = q11EdgeS001G018082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P04LogY ^ 2) 5 0 q11EdgeS001G018082P04LogH6 q11EdgeS001G018082P04LogH5 q11EdgeS001G018082P04LogH6_exact hBridge32
theorem q11EdgeS001G018082P04LogH4_exact : hsum (q11EdgeS001G018082P04LogY ^ 2) 4 2 = q11EdgeS001G018082P04LogH4 := by
  have hBridge1 : q11EdgeS001G018082P04LogY = N3.frac (-347122117709) (1851901137843) := rfl
  have hInt2 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347122117709 : Int) * (-347122117709 : Int) * (3429537824344198086692649 : Int) = (120493764602780851408681 : Int) * 1851901137843 * 1851901137843 := rfl
  have hBridge6 : (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogY) = N3.frac (120493764602780851408681) (3429537824344198086692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P04LogY ^ 2) = (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogY) := pow_two q11EdgeS001G018082P04LogY
  have hBridge8 : (q11EdgeS001G018082P04LogY ^ 2) = N3.frac (120493764602780851408681) (3429537824344198086692649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P04LogH4 = N3.frac (479127900607545760695028) (4191657340865130994846571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37724916067786178953619139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120493764602780851408681 : Int) * (1 : Int) * (37724916067786178953619139 : Int) = (120493764602780851408681 : Int) * 3429537824344198086692649 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G018082P04LogY ^ 2) * q11EdgeS001G018082P04LogH5) = N3.frac (120493764602780851408681) (37724916067786178953619139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37724916067786178953619139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4191657340865130994846571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37724916067786178953619139 + (120493764602780851408681 : Int) * 9) * (4191657340865130994846571 : Int) = (479127900607545760695028 : Int) * 9 * 37724916067786178953619139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082P04LogY ^ 2) * q11EdgeS001G018082P04LogH5)) = N3.frac (479127900607545760695028) (4191657340865130994846571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4191657340865130994846571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4191657340865130994846571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (479127900607545760695028 : Int) * 4191657340865130994846571 = (479127900607545760695028 : Int) * 4191657340865130994846571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082P04LogY ^ 2) * q11EdgeS001G018082P04LogH5)) = q11EdgeS001G018082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P04LogY ^ 2) 4 1 q11EdgeS001G018082P04LogH5 q11EdgeS001G018082P04LogH4 q11EdgeS001G018082P04LogH5_exact hBridge32
theorem q11EdgeS001G018082P04LogH3_exact : hsum (q11EdgeS001G018082P04LogY ^ 2) 3 3 = q11EdgeS001G018082P04LogH3 := by
  have hBridge1 : q11EdgeS001G018082P04LogY = N3.frac (-347122117709) (1851901137843) := rfl
  have hInt2 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347122117709 : Int) * (-347122117709 : Int) * (3429537824344198086692649 : Int) = (120493764602780851408681 : Int) * 1851901137843 * 1851901137843 := rfl
  have hBridge6 : (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogY) = N3.frac (120493764602780851408681) (3429537824344198086692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P04LogY ^ 2) = (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogY) := pow_two q11EdgeS001G018082P04LogY
  have hBridge8 : (q11EdgeS001G018082P04LogY ^ 2) = N3.frac (120493764602780851408681) (3429537824344198086692649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P04LogH3 = N3.frac (14779570868479999461929841759307291888660617723055) (100628131780308916464366274814819032042188119896053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P04LogH4 = N3.frac (479127900607545760695028) (4191657340865130994846571) := rfl
  have hInt19 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4191657340865130994846571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14375447397186988066338039259259861720312588556579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120493764602780851408681 : Int) * (479127900607545760695028 : Int) * (14375447397186988066338039259259861720312588556579 : Int) = (57731924470430199370257500006775738335432738068 : Int) * 3429537824344198086692649 * 4191657340865130994846571 := rfl
  have hBridge23 : ((q11EdgeS001G018082P04LogY ^ 2) * q11EdgeS001G018082P04LogH4) = N3.frac (57731924470430199370257500006775738335432738068) (14375447397186988066338039259259861720312588556579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14375447397186988066338039259259861720312588556579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100628131780308916464366274814819032042188119896053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14375447397186988066338039259259861720312588556579 + (57731924470430199370257500006775738335432738068 : Int) * 7) * (100628131780308916464366274814819032042188119896053 : Int) = (14779570868479999461929841759307291888660617723055 : Int) * 7 * 14375447397186988066338039259259861720312588556579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082P04LogY ^ 2) * q11EdgeS001G018082P04LogH4)) = N3.frac (14779570868479999461929841759307291888660617723055) (100628131780308916464366274814819032042188119896053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100628131780308916464366274814819032042188119896053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (100628131780308916464366274814819032042188119896053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14779570868479999461929841759307291888660617723055 : Int) * 100628131780308916464366274814819032042188119896053 = (14779570868479999461929841759307291888660617723055 : Int) * 100628131780308916464366274814819032042188119896053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082P04LogY ^ 2) * q11EdgeS001G018082P04LogH4)) = q11EdgeS001G018082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P04LogY ^ 2) 3 2 q11EdgeS001G018082P04LogH4 q11EdgeS001G018082P04LogH3 q11EdgeS001G018082P04LogH4_exact hBridge32
theorem q11EdgeS001G018082P04LogH2_exact : hsum (q11EdgeS001G018082P04LogY ^ 2) 2 4 = q11EdgeS001G018082P04LogH2 := by
  have hBridge1 : q11EdgeS001G018082P04LogY = N3.frac (-347122117709) (1851901137843) := rfl
  have hInt2 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347122117709 : Int) * (-347122117709 : Int) * (3429537824344198086692649 : Int) = (120493764602780851408681 : Int) * 1851901137843 * 1851901137843 := rfl
  have hBridge6 : (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogY) = N3.frac (120493764602780851408681) (3429537824344198086692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P04LogY ^ 2) = (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogY) := pow_two q11EdgeS001G018082P04LogY
  have hBridge8 : (q11EdgeS001G018082P04LogY ^ 2) = N3.frac (120493764602780851408681) (3429537824344198086692649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P04LogH2 = N3.frac (354012214799445629872454635511399437830004286972482693087113946269843416672) (1725539920668309489226192820263342078890448360282320608269107603062196071985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P04LogH3 = N3.frac (14779570868479999461929841759307291888660617723055) (100628131780308916464366274814819032042188119896053) := rfl
  have hInt19 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (100628131780308916464366274814819032042188119896053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (345107984133661897845238564052668415778089672056464121653821520612439214397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120493764602780851408681 : Int) * (14779570868479999461929841759307291888660617723055 : Int) * (345107984133661897845238564052668415778089672056464121653821520612439214397 : Int) = (1780846133156746405443214291746204410382922983203714286658485131480840455 : Int) * 3429537824344198086692649 * 100628131780308916464366274814819032042188119896053 := rfl
  have hBridge23 : ((q11EdgeS001G018082P04LogY ^ 2) * q11EdgeS001G018082P04LogH3) = N3.frac (1780846133156746405443214291746204410382922983203714286658485131480840455) (345107984133661897845238564052668415778089672056464121653821520612439214397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (345107984133661897845238564052668415778089672056464121653821520612439214397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1725539920668309489226192820263342078890448360282320608269107603062196071985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 345107984133661897845238564052668415778089672056464121653821520612439214397 + (1780846133156746405443214291746204410382922983203714286658485131480840455 : Int) * 5) * (1725539920668309489226192820263342078890448360282320608269107603062196071985 : Int) = (354012214799445629872454635511399437830004286972482693087113946269843416672 : Int) * 5 * 345107984133661897845238564052668415778089672056464121653821520612439214397 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082P04LogY ^ 2) * q11EdgeS001G018082P04LogH3)) = N3.frac (354012214799445629872454635511399437830004286972482693087113946269843416672) (1725539920668309489226192820263342078890448360282320608269107603062196071985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1725539920668309489226192820263342078890448360282320608269107603062196071985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1725539920668309489226192820263342078890448360282320608269107603062196071985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (354012214799445629872454635511399437830004286972482693087113946269843416672 : Int) * 1725539920668309489226192820263342078890448360282320608269107603062196071985 = (354012214799445629872454635511399437830004286972482693087113946269843416672 : Int) * 1725539920668309489226192820263342078890448360282320608269107603062196071985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082P04LogY ^ 2) * q11EdgeS001G018082P04LogH3)) = q11EdgeS001G018082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P04LogY ^ 2) 2 3 q11EdgeS001G018082P04LogH3 q11EdgeS001G018082P04LogH2 q11EdgeS001G018082P04LogH3_exact hBridge32
theorem q11EdgeS001G018082P04LogH1_exact : hsum (q11EdgeS001G018082P04LogY ^ 2) 1 5 = q11EdgeS001G018082P04LogH1 := by
  have hBridge1 : q11EdgeS001G018082P04LogY = N3.frac (-347122117709) (1851901137843) := rfl
  have hInt2 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347122117709 : Int) * (-347122117709 : Int) * (3429537824344198086692649 : Int) = (120493764602780851408681 : Int) * 1851901137843 * 1851901137843 := rfl
  have hBridge6 : (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogY) = N3.frac (120493764602780851408681) (3429537824344198086692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P04LogY ^ 2) = (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogY) := pow_two q11EdgeS001G018082P04LogY
  have hBridge8 : (q11EdgeS001G018082P04LogY ^ 2) = N3.frac (120493764602780851408681) (3429537824344198086692649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P04LogH1 = N3.frac (2015257739592504923517621008067432179089382746300621349016980130853487870884078604997595714499042387) (5917804425347854290645166236168642389410202194186934801445995034733551350275828999727382267774338265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P04LogH2 = N3.frac (354012214799445629872454635511399437830004286972482693087113946269843416672) (1725539920668309489226192820263342078890448360282320608269107603062196071985) := rfl
  have hInt19 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1725539920668309489226192820263342078890448360282320608269107603062196071985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5917804425347854290645166236168642389410202194186934801445995034733551350275828999727382267774338265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120493764602780851408681 : Int) * (354012214799445629872454635511399437830004286972482693087113946269843416672 : Int) * (5917804425347854290645166236168642389410202194186934801445995034733551350275828999727382267774338265 : Int) = (42656264476553493302565596011218049285982014904976415201648452608970754125468938421801625240929632 : Int) * 3429537824344198086692649 * 1725539920668309489226192820263342078890448360282320608269107603062196071985 := rfl
  have hBridge23 : ((q11EdgeS001G018082P04LogY ^ 2) * q11EdgeS001G018082P04LogH2) = N3.frac (42656264476553493302565596011218049285982014904976415201648452608970754125468938421801625240929632) (5917804425347854290645166236168642389410202194186934801445995034733551350275828999727382267774338265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5917804425347854290645166236168642389410202194186934801445995034733551350275828999727382267774338265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5917804425347854290645166236168642389410202194186934801445995034733551350275828999727382267774338265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5917804425347854290645166236168642389410202194186934801445995034733551350275828999727382267774338265 + (42656264476553493302565596011218049285982014904976415201648452608970754125468938421801625240929632 : Int) * 3) * (5917804425347854290645166236168642389410202194186934801445995034733551350275828999727382267774338265 : Int) = (2015257739592504923517621008067432179089382746300621349016980130853487870884078604997595714499042387 : Int) * 3 * 5917804425347854290645166236168642389410202194186934801445995034733551350275828999727382267774338265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082P04LogY ^ 2) * q11EdgeS001G018082P04LogH2)) = N3.frac (2015257739592504923517621008067432179089382746300621349016980130853487870884078604997595714499042387) (5917804425347854290645166236168642389410202194186934801445995034733551350275828999727382267774338265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5917804425347854290645166236168642389410202194186934801445995034733551350275828999727382267774338265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5917804425347854290645166236168642389410202194186934801445995034733551350275828999727382267774338265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2015257739592504923517621008067432179089382746300621349016980130853487870884078604997595714499042387 : Int) * 5917804425347854290645166236168642389410202194186934801445995034733551350275828999727382267774338265 = (2015257739592504923517621008067432179089382746300621349016980130853487870884078604997595714499042387 : Int) * 5917804425347854290645166236168642389410202194186934801445995034733551350275828999727382267774338265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082P04LogY ^ 2) * q11EdgeS001G018082P04LogH2)) = q11EdgeS001G018082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P04LogY ^ 2) 1 4 q11EdgeS001G018082P04LogH2 q11EdgeS001G018082P04LogH1 q11EdgeS001G018082P04LogH2_exact hBridge32
theorem q11EdgeS001G018082P04LogH0_exact : hsum (q11EdgeS001G018082P04LogY ^ 2) 0 6 = q11EdgeS001G018082P04LogH0 := by
  have hBridge1 : q11EdgeS001G018082P04LogY = N3.frac (-347122117709) (1851901137843) := rfl
  have hInt2 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347122117709 : Int) * (-347122117709 : Int) * (3429537824344198086692649 : Int) = (120493764602780851408681 : Int) * 1851901137843 * 1851901137843 := rfl
  have hBridge6 : (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogY) = N3.frac (120493764602780851408681) (3429537824344198086692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P04LogY ^ 2) = (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogY) := pow_two q11EdgeS001G018082P04LogY
  have hBridge8 : (q11EdgeS001G018082P04LogY ^ 2) = N3.frac (120493764602780851408681) (3429537824344198086692649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P04LogH0 = N3.frac (20538160105490339128136983953049361045873851233454025803819747594010652660579521167857005517848030273292356562039302893675532) (20295334113801947607634309618167795767414179908421318074675700289400795844224787297081958698825651555578473671121188414913985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P04LogH1 = N3.frac (2015257739592504923517621008067432179089382746300621349016980130853487870884078604997595714499042387) (5917804425347854290645166236168642389410202194186934801445995034733551350275828999727382267774338265) := rfl
  have hInt19 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5917804425347854290645166236168642389410202194186934801445995034733551350275828999727382267774338265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20295334113801947607634309618167795767414179908421318074675700289400795844224787297081958698825651555578473671121188414913985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120493764602780851408681 : Int) * (2015257739592504923517621008067432179089382746300621349016980130853487870884078604997595714499042387 : Int) * (20295334113801947607634309618167795767414179908421318074675700289400795844224787297081958698825651555578473671121188414913985 : Int) = (242825991688391520502674334881565278459671325032707729144047304609856816354733870775046819022378717713882890918114478761547 : Int) * 3429537824344198086692649 * 5917804425347854290645166236168642389410202194186934801445995034733551350275828999727382267774338265 := rfl
  have hBridge23 : ((q11EdgeS001G018082P04LogY ^ 2) * q11EdgeS001G018082P04LogH1) = N3.frac (242825991688391520502674334881565278459671325032707729144047304609856816354733870775046819022378717713882890918114478761547) (20295334113801947607634309618167795767414179908421318074675700289400795844224787297081958698825651555578473671121188414913985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20295334113801947607634309618167795767414179908421318074675700289400795844224787297081958698825651555578473671121188414913985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20295334113801947607634309618167795767414179908421318074675700289400795844224787297081958698825651555578473671121188414913985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20295334113801947607634309618167795767414179908421318074675700289400795844224787297081958698825651555578473671121188414913985 + (242825991688391520502674334881565278459671325032707729144047304609856816354733870775046819022378717713882890918114478761547 : Int) * 1) * (20295334113801947607634309618167795767414179908421318074675700289400795844224787297081958698825651555578473671121188414913985 : Int) = (20538160105490339128136983953049361045873851233454025803819747594010652660579521167857005517848030273292356562039302893675532 : Int) * 1 * 20295334113801947607634309618167795767414179908421318074675700289400795844224787297081958698825651555578473671121188414913985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082P04LogY ^ 2) * q11EdgeS001G018082P04LogH1)) = N3.frac (20538160105490339128136983953049361045873851233454025803819747594010652660579521167857005517848030273292356562039302893675532) (20295334113801947607634309618167795767414179908421318074675700289400795844224787297081958698825651555578473671121188414913985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20295334113801947607634309618167795767414179908421318074675700289400795844224787297081958698825651555578473671121188414913985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20295334113801947607634309618167795767414179908421318074675700289400795844224787297081958698825651555578473671121188414913985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20538160105490339128136983953049361045873851233454025803819747594010652660579521167857005517848030273292356562039302893675532 : Int) * 20295334113801947607634309618167795767414179908421318074675700289400795844224787297081958698825651555578473671121188414913985 = (20538160105490339128136983953049361045873851233454025803819747594010652660579521167857005517848030273292356562039302893675532 : Int) * 20295334113801947607634309618167795767414179908421318074675700289400795844224787297081958698825651555578473671121188414913985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082P04LogY ^ 2) * q11EdgeS001G018082P04LogH1)) = q11EdgeS001G018082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P04LogY ^ 2) 0 5 q11EdgeS001G018082P04LogH1 q11EdgeS001G018082P04LogH0 q11EdgeS001G018082P04LogH1_exact hBridge32
theorem q11EdgeS001G018082P04LogP0_exact : (q11EdgeS001G018082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G018082P04LogP0 := by
  have hBridge1 : q11EdgeS001G018082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G018082P04LogP1_exact : (q11EdgeS001G018082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G018082P04LogP1 := by
  have hBridge1 : q11EdgeS001G018082P04LogP1 = N3.frac (120493764602780851408681) (3429537824344198086692649) := rfl
  have hBridge2 : q11EdgeS001G018082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082P04LogY = N3.frac (-347122117709) (1851901137843) := rfl
  have hInt4 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347122117709 : Int) * (-347122117709 : Int) * (3429537824344198086692649 : Int) = (120493764602780851408681 : Int) * 1851901137843 * 1851901137843 := rfl
  have hBridge8 : (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogY) = N3.frac (120493764602780851408681) (3429537824344198086692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P04LogY ^ 2) = (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogY) := pow_two q11EdgeS001G018082P04LogY
  have hBridge10 : (q11EdgeS001G018082P04LogY ^ 2) = N3.frac (120493764602780851408681) (3429537824344198086692649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (120493764602780851408681 : Int) * (3429537824344198086692649 : Int) = (120493764602780851408681 : Int) * 1 * 3429537824344198086692649 := rfl
  have hBridge15 : (q11EdgeS001G018082P04LogP0 * (q11EdgeS001G018082P04LogY ^ 2)) = N3.frac (120493764602780851408681) (3429537824344198086692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120493764602780851408681 : Int) * 3429537824344198086692649 = (120493764602780851408681 : Int) * 3429537824344198086692649 := rfl
  have hBridge19 : (q11EdgeS001G018082P04LogP0 * (q11EdgeS001G018082P04LogY ^ 2)) = q11EdgeS001G018082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P04LogY ^ 2) 0 q11EdgeS001G018082P04LogP0 q11EdgeS001G018082P04LogP1 q11EdgeS001G018082P04LogP0_exact hBridge19
theorem q11EdgeS001G018082P04LogP2_exact : (q11EdgeS001G018082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G018082P04LogP2 := by
  have hBridge1 : q11EdgeS001G018082P04LogP2 = N3.frac (14518747308150363670058106755542363102082159761) (11761729688607535690640213939394432316619390637201) := rfl
  have hBridge2 : q11EdgeS001G018082P04LogP1 = N3.frac (120493764602780851408681) (3429537824344198086692649) := rfl
  have hBridge3 : q11EdgeS001G018082P04LogY = N3.frac (-347122117709) (1851901137843) := rfl
  have hInt4 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347122117709 : Int) * (-347122117709 : Int) * (3429537824344198086692649 : Int) = (120493764602780851408681 : Int) * 1851901137843 * 1851901137843 := rfl
  have hBridge8 : (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogY) = N3.frac (120493764602780851408681) (3429537824344198086692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P04LogY ^ 2) = (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogY) := pow_two q11EdgeS001G018082P04LogY
  have hBridge10 : (q11EdgeS001G018082P04LogY ^ 2) = N3.frac (120493764602780851408681) (3429537824344198086692649) := hBridge9.trans hBridge8
  have hInt11 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11761729688607535690640213939394432316619390637201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120493764602780851408681 : Int) * (120493764602780851408681 : Int) * (11761729688607535690640213939394432316619390637201 : Int) = (14518747308150363670058106755542363102082159761 : Int) * 3429537824344198086692649 * 3429537824344198086692649 := rfl
  have hBridge15 : (q11EdgeS001G018082P04LogP1 * (q11EdgeS001G018082P04LogY ^ 2)) = N3.frac (14518747308150363670058106755542363102082159761) (11761729688607535690640213939394432316619390637201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11761729688607535690640213939394432316619390637201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11761729688607535690640213939394432316619390637201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14518747308150363670058106755542363102082159761 : Int) * 11761729688607535690640213939394432316619390637201 = (14518747308150363670058106755542363102082159761 : Int) * 11761729688607535690640213939394432316619390637201 := rfl
  have hBridge19 : (q11EdgeS001G018082P04LogP1 * (q11EdgeS001G018082P04LogY ^ 2)) = q11EdgeS001G018082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P04LogY ^ 2) 1 q11EdgeS001G018082P04LogP1 q11EdgeS001G018082P04LogP2 q11EdgeS001G018082P04LogP1_exact hBridge19
theorem q11EdgeS001G018082P04LogP3_exact : (q11EdgeS001G018082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G018082P04LogP3 := by
  have hBridge1 : q11EdgeS001G018082P04LogP3 = N3.frac (1749418520475528060368526999328434776222287391038123031575575744285241) (40337296846791650397495416577584620026010481149456845388109008902752635449) := rfl
  have hBridge2 : q11EdgeS001G018082P04LogP2 = N3.frac (14518747308150363670058106755542363102082159761) (11761729688607535690640213939394432316619390637201) := rfl
  have hBridge3 : q11EdgeS001G018082P04LogY = N3.frac (-347122117709) (1851901137843) := rfl
  have hInt4 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347122117709 : Int) * (-347122117709 : Int) * (3429537824344198086692649 : Int) = (120493764602780851408681 : Int) * 1851901137843 * 1851901137843 := rfl
  have hBridge8 : (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogY) = N3.frac (120493764602780851408681) (3429537824344198086692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P04LogY ^ 2) = (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogY) := pow_two q11EdgeS001G018082P04LogY
  have hBridge10 : (q11EdgeS001G018082P04LogY ^ 2) = N3.frac (120493764602780851408681) (3429537824344198086692649) := hBridge9.trans hBridge8
  have hInt11 : (11761729688607535690640213939394432316619390637201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40337296846791650397495416577584620026010481149456845388109008902752635449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14518747308150363670058106755542363102082159761 : Int) * (120493764602780851408681 : Int) * (40337296846791650397495416577584620026010481149456845388109008902752635449 : Int) = (1749418520475528060368526999328434776222287391038123031575575744285241 : Int) * 11761729688607535690640213939394432316619390637201 * 3429537824344198086692649 := rfl
  have hBridge15 : (q11EdgeS001G018082P04LogP2 * (q11EdgeS001G018082P04LogY ^ 2)) = N3.frac (1749418520475528060368526999328434776222287391038123031575575744285241) (40337296846791650397495416577584620026010481149456845388109008902752635449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40337296846791650397495416577584620026010481149456845388109008902752635449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40337296846791650397495416577584620026010481149456845388109008902752635449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1749418520475528060368526999328434776222287391038123031575575744285241 : Int) * 40337296846791650397495416577584620026010481149456845388109008902752635449 = (1749418520475528060368526999328434776222287391038123031575575744285241 : Int) * 40337296846791650397495416577584620026010481149456845388109008902752635449 := rfl
  have hBridge19 : (q11EdgeS001G018082P04LogP2 * (q11EdgeS001G018082P04LogY ^ 2)) = q11EdgeS001G018082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P04LogY ^ 2) 2 q11EdgeS001G018082P04LogP2 q11EdgeS001G018082P04LogP3 q11EdgeS001G018082P04LogP2_exact hBridge19
theorem q11EdgeS001G018082P04LogP4_exact : (q11EdgeS001G018082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G018082P04LogP4 := by
  have hBridge1 : q11EdgeS001G018082P04LogP4 = N3.frac (210794023397923431123776884554487939926661433957732323087462179568706754359677827470327577121) (138338285267871918482614275650695536375822908435538735618218065747018083512941457136484260805114401) := rfl
  have hBridge2 : q11EdgeS001G018082P04LogP3 = N3.frac (1749418520475528060368526999328434776222287391038123031575575744285241) (40337296846791650397495416577584620026010481149456845388109008902752635449) := rfl
  have hBridge3 : q11EdgeS001G018082P04LogY = N3.frac (-347122117709) (1851901137843) := rfl
  have hInt4 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347122117709 : Int) * (-347122117709 : Int) * (3429537824344198086692649 : Int) = (120493764602780851408681 : Int) * 1851901137843 * 1851901137843 := rfl
  have hBridge8 : (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogY) = N3.frac (120493764602780851408681) (3429537824344198086692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P04LogY ^ 2) = (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogY) := pow_two q11EdgeS001G018082P04LogY
  have hBridge10 : (q11EdgeS001G018082P04LogY ^ 2) = N3.frac (120493764602780851408681) (3429537824344198086692649) := hBridge9.trans hBridge8
  have hInt11 : (40337296846791650397495416577584620026010481149456845388109008902752635449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (138338285267871918482614275650695536375822908435538735618218065747018083512941457136484260805114401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1749418520475528060368526999328434776222287391038123031575575744285241 : Int) * (120493764602780851408681 : Int) * (138338285267871918482614275650695536375822908435538735618218065747018083512941457136484260805114401 : Int) = (210794023397923431123776884554487939926661433957732323087462179568706754359677827470327577121 : Int) * 40337296846791650397495416577584620026010481149456845388109008902752635449 * 3429537824344198086692649 := rfl
  have hBridge15 : (q11EdgeS001G018082P04LogP3 * (q11EdgeS001G018082P04LogY ^ 2)) = N3.frac (210794023397923431123776884554487939926661433957732323087462179568706754359677827470327577121) (138338285267871918482614275650695536375822908435538735618218065747018083512941457136484260805114401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (138338285267871918482614275650695536375822908435538735618218065747018083512941457136484260805114401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (138338285267871918482614275650695536375822908435538735618218065747018083512941457136484260805114401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (210794023397923431123776884554487939926661433957732323087462179568706754359677827470327577121 : Int) * 138338285267871918482614275650695536375822908435538735618218065747018083512941457136484260805114401 = (210794023397923431123776884554487939926661433957732323087462179568706754359677827470327577121 : Int) * 138338285267871918482614275650695536375822908435538735618218065747018083512941457136484260805114401 := rfl
  have hBridge19 : (q11EdgeS001G018082P04LogP3 * (q11EdgeS001G018082P04LogY ^ 2)) = q11EdgeS001G018082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P04LogY ^ 2) 3 q11EdgeS001G018082P04LogP3 q11EdgeS001G018082P04LogP4 q11EdgeS001G018082P04LogP3_exact hBridge19
theorem q11EdgeS001G018082P04LogP5_exact : (q11EdgeS001G018082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G018082P04LogP5 := by
  have hBridge1 : q11EdgeS001G018082P04LogP5 = N3.frac (25399365434982464895560336438080577535348577386047127040362528456024777007467992629935574087172301838165454516387401) (474436381881084489529113731333792628329162647209848993953457928843135487267592430321396437115404841558977306597638170738249) := rfl
  have hBridge2 : q11EdgeS001G018082P04LogP4 = N3.frac (210794023397923431123776884554487939926661433957732323087462179568706754359677827470327577121) (138338285267871918482614275650695536375822908435538735618218065747018083512941457136484260805114401) := rfl
  have hBridge3 : q11EdgeS001G018082P04LogY = N3.frac (-347122117709) (1851901137843) := rfl
  have hInt4 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347122117709 : Int) * (-347122117709 : Int) * (3429537824344198086692649 : Int) = (120493764602780851408681 : Int) * 1851901137843 * 1851901137843 := rfl
  have hBridge8 : (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogY) = N3.frac (120493764602780851408681) (3429537824344198086692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P04LogY ^ 2) = (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogY) := pow_two q11EdgeS001G018082P04LogY
  have hBridge10 : (q11EdgeS001G018082P04LogY ^ 2) = N3.frac (120493764602780851408681) (3429537824344198086692649) := hBridge9.trans hBridge8
  have hInt11 : (138338285267871918482614275650695536375822908435538735618218065747018083512941457136484260805114401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (474436381881084489529113731333792628329162647209848993953457928843135487267592430321396437115404841558977306597638170738249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (210794023397923431123776884554487939926661433957732323087462179568706754359677827470327577121 : Int) * (120493764602780851408681 : Int) * (474436381881084489529113731333792628329162647209848993953457928843135487267592430321396437115404841558977306597638170738249 : Int) = (25399365434982464895560336438080577535348577386047127040362528456024777007467992629935574087172301838165454516387401 : Int) * 138338285267871918482614275650695536375822908435538735618218065747018083512941457136484260805114401 * 3429537824344198086692649 := rfl
  have hBridge15 : (q11EdgeS001G018082P04LogP4 * (q11EdgeS001G018082P04LogY ^ 2)) = N3.frac (25399365434982464895560336438080577535348577386047127040362528456024777007467992629935574087172301838165454516387401) (474436381881084489529113731333792628329162647209848993953457928843135487267592430321396437115404841558977306597638170738249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (474436381881084489529113731333792628329162647209848993953457928843135487267592430321396437115404841558977306597638170738249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (474436381881084489529113731333792628329162647209848993953457928843135487267592430321396437115404841558977306597638170738249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25399365434982464895560336438080577535348577386047127040362528456024777007467992629935574087172301838165454516387401 : Int) * 474436381881084489529113731333792628329162647209848993953457928843135487267592430321396437115404841558977306597638170738249 = (25399365434982464895560336438080577535348577386047127040362528456024777007467992629935574087172301838165454516387401 : Int) * 474436381881084489529113731333792628329162647209848993953457928843135487267592430321396437115404841558977306597638170738249 := rfl
  have hBridge19 : (q11EdgeS001G018082P04LogP4 * (q11EdgeS001G018082P04LogY ^ 2)) = q11EdgeS001G018082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P04LogY ^ 2) 4 q11EdgeS001G018082P04LogP4 q11EdgeS001G018082P04LogP5 q11EdgeS001G018082P04LogP4_exact hBridge19
theorem q11EdgeS001G018082P04LogP6_exact : (q11EdgeS001G018082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G018082P04LogP6 := by
  have hBridge1 : q11EdgeS001G018082P04LogP6 = N3.frac (3060465159782785591402885251688236178503006330470205984604095696425496036107204195088648244187574884458643108608218068380451137669970428081) (1627097516906187621880679737180775066416497967540572481463620705055294204343078759114765194051242004971266428085526148762321251956369994115091431601) := rfl
  have hBridge2 : q11EdgeS001G018082P04LogP5 = N3.frac (25399365434982464895560336438080577535348577386047127040362528456024777007467992629935574087172301838165454516387401) (474436381881084489529113731333792628329162647209848993953457928843135487267592430321396437115404841558977306597638170738249) := rfl
  have hBridge3 : q11EdgeS001G018082P04LogY = N3.frac (-347122117709) (1851901137843) := rfl
  have hInt4 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347122117709 : Int) * (-347122117709 : Int) * (3429537824344198086692649 : Int) = (120493764602780851408681 : Int) * 1851901137843 * 1851901137843 := rfl
  have hBridge8 : (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogY) = N3.frac (120493764602780851408681) (3429537824344198086692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P04LogY ^ 2) = (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogY) := pow_two q11EdgeS001G018082P04LogY
  have hBridge10 : (q11EdgeS001G018082P04LogY ^ 2) = N3.frac (120493764602780851408681) (3429537824344198086692649) := hBridge9.trans hBridge8
  have hInt11 : (474436381881084489529113731333792628329162647209848993953457928843135487267592430321396437115404841558977306597638170738249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1627097516906187621880679737180775066416497967540572481463620705055294204343078759114765194051242004971266428085526148762321251956369994115091431601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25399365434982464895560336438080577535348577386047127040362528456024777007467992629935574087172301838165454516387401 : Int) * (120493764602780851408681 : Int) * (1627097516906187621880679737180775066416497967540572481463620705055294204343078759114765194051242004971266428085526148762321251956369994115091431601 : Int) = (3060465159782785591402885251688236178503006330470205984604095696425496036107204195088648244187574884458643108608218068380451137669970428081 : Int) * 474436381881084489529113731333792628329162647209848993953457928843135487267592430321396437115404841558977306597638170738249 * 3429537824344198086692649 := rfl
  have hBridge15 : (q11EdgeS001G018082P04LogP5 * (q11EdgeS001G018082P04LogY ^ 2)) = N3.frac (3060465159782785591402885251688236178503006330470205984604095696425496036107204195088648244187574884458643108608218068380451137669970428081) (1627097516906187621880679737180775066416497967540572481463620705055294204343078759114765194051242004971266428085526148762321251956369994115091431601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1627097516906187621880679737180775066416497967540572481463620705055294204343078759114765194051242004971266428085526148762321251956369994115091431601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1627097516906187621880679737180775066416497967540572481463620705055294204343078759114765194051242004971266428085526148762321251956369994115091431601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3060465159782785591402885251688236178503006330470205984604095696425496036107204195088648244187574884458643108608218068380451137669970428081 : Int) * 1627097516906187621880679737180775066416497967540572481463620705055294204343078759114765194051242004971266428085526148762321251956369994115091431601 = (3060465159782785591402885251688236178503006330470205984604095696425496036107204195088648244187574884458643108608218068380451137669970428081 : Int) * 1627097516906187621880679737180775066416497967540572481463620705055294204343078759114765194051242004971266428085526148762321251956369994115091431601 := rfl
  have hBridge19 : (q11EdgeS001G018082P04LogP5 * (q11EdgeS001G018082P04LogY ^ 2)) = q11EdgeS001G018082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P04LogY ^ 2) 5 q11EdgeS001G018082P04LogP5 q11EdgeS001G018082P04LogP6 q11EdgeS001G018082P04LogP5_exact hBridge19
def q11EdgeS001G018082P04LogPositive : QI := ⟨((553564044077 : Rat) / 549755813888), ((1107128089763 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G018082P04LogPositive_exact : logPos q11EdgeS001G018082P04LogArgument q11EdgeS001G018082P04LogK = q11EdgeS001G018082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G018082P04LogArgument q11EdgeS001G018082P04LogK q11EdgeS001G018082P04LogDown q11EdgeS001G018082P04LogUp q11EdgeS001G018082P04LogY q11EdgeS001G018082P04LogH0 q11EdgeS001G018082P04LogP6 q11EdgeS001G018082P04LogPositive
    q11EdgeS001G018082P04LogDown_exact q11EdgeS001G018082P04LogUp_exact q11EdgeS001G018082P04LogY_exact q11EdgeS001G018082P04LogH0_exact q11EdgeS001G018082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P04LogDown = N3.frac (752389510067) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G018082P04LogUp = N3.frac (188097377517) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G018082P04LogY = N3.frac (-347122117709) (1851901137843) := rfl
  have hBridge7 : q11EdgeS001G018082P04LogH0 = N3.frac (20538160105490339128136983953049361045873851233454025803819747594010652660579521167857005517848030273292356562039302893675532) (20295334113801947607634309618167795767414179908421318074675700289400795844224787297081958698825651555578473671121188414913985) := rfl
  have hBridge8 : q11EdgeS001G018082P04LogP6 = N3.frac (3060465159782785591402885251688236178503006330470205984604095696425496036107204195088648244187574884458643108608218068380451137669970428081) (1627097516906187621880679737180775066416497967540572481463620705055294204343078759114765194051242004971266428085526148762321251956369994115091431601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (752389510067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752389510066 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G018082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1851901137843 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1851901137842 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-347122117709 : Int) * 1 < (0 : Int) * 1851901137843 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347122117708 rfl
  have hBridge16 : q11EdgeS001G018082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G018082P04LogY) = N3.frac (347122117709) (1851901137843) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-347122117709) (1851901137843))
  have hInt18 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20295334113801947607634309618167795767414179908421318074675700289400795844224787297081958698825651555578473671121188414913985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37584952338253680825327449695330699846573559154258148480329751409164178216589629375730731787982355863651618345626546195125598412473434355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-347122117709 : Int) * (20538160105490339128136983953049361045873851233454025803819747594010652660579521167857005517848030273292356562039302893675532 : Int) * (37584952338253680825327449695330699846573559154258148480329751409164178216589629375730731787982355863651618345626546195125598412473434355 : Int) = (-7129249629664305355999494577626644434453062336624183183713441766146835316245598570983716616646706464899584833498205460142742330557196188 : Int) * 1851901137843 * 20295334113801947607634309618167795767414179908421318074675700289400795844224787297081958698825651555578473671121188414913985 := rfl
  have hBridge22 : (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogH0) = N3.frac (-7129249629664305355999494577626644434453062336624183183713441766146835316245598570983716616646706464899584833498205460142742330557196188) (37584952338253680825327449695330699846573559154258148480329751409164178216589629375730731787982355863651618345626546195125598412473434355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37584952338253680825327449695330699846573559154258148480329751409164178216589629375730731787982355863651618345626546195125598412473434355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37584952338253680825327449695330699846573559154258148480329751409164178216589629375730731787982355863651618345626546195125598412473434355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7129249629664305355999494577626644434453062336624183183713441766146835316245598570983716616646706464899584833498205460142742330557196188 : Int) * (37584952338253680825327449695330699846573559154258148480329751409164178216589629375730731787982355863651618345626546195125598412473434355 : Int) = (-14258499259328610711998989155253288868906124673248366367426883532293670632491197141967433233293412929799169666996410920285484661114392376 : Int) * 1 * 37584952338253680825327449695330699846573559154258148480329751409164178216589629375730731787982355863651618345626546195125598412473434355 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogH0)) = N3.frac (-14258499259328610711998989155253288868906124673248366367426883532293670632491197141967433233293412929799169666996410920285484661114392376) (37584952338253680825327449695330699846573559154258148480329751409164178216589629375730731787982355863651618345626546195125598412473434355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1627097516906187621880679737180775066416497967540572481463620705055294204343078759114765194051242004971266428085526148762321251956369994115091431601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3013223742940088786048073048863351538481356482635683058690093209702473239254070906346398170285267763853644960692292207012272412663901881893641036079871707176643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (347122117709 : Int) * (3060465159782785591402885251688236178503006330470205984604095696425496036107204195088648244187574884458643108608218068380451137669970428081 : Int) * (3013223742940088786048073048863351538481356482635683058690093209702473239254070906346398170285267763853644960692292207012272412663901881893641036079871707176643 : Int) = (1062355147438413592930861512778744009724912898855850995105219148098111365594317848750460355508575544118305187888723543497099570804798438930882000986429 : Int) * 1851901137843 * 1627097516906187621880679737180775066416497967540572481463620705055294204343078759114765194051242004971266428085526148762321251956369994115091431601 := rfl
  have hBridge32 : ((-q11EdgeS001G018082P04LogY) * q11EdgeS001G018082P04LogP6) = N3.frac (1062355147438413592930861512778744009724912898855850995105219148098111365594317848750460355508575544118305187888723543497099570804798438930882000986429) (3013223742940088786048073048863351538481356482635683058690093209702473239254070906346398170285267763853644960692292207012272412663901881893641036079871707176643) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1851901137843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-347122117709 : Int) * (-347122117709 : Int) * (3429537824344198086692649 : Int) = (120493764602780851408681 : Int) * 1851901137843 * 1851901137843 := rfl
  have hBridge37 : (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogY) = N3.frac (120493764602780851408681) (3429537824344198086692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G018082P04LogY ^ 2) = (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogY) := pow_two q11EdgeS001G018082P04LogY
  have hBridge39 : (q11EdgeS001G018082P04LogY ^ 2) = N3.frac (120493764602780851408681) (3429537824344198086692649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3429537824344198086692649 - (120493764602780851408681 : Int) * 1) * (3429537824344198086692649 : Int) = (3309044059741417235283968 : Int) * 1 * 3429537824344198086692649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G018082P04LogY ^ 2)) = N3.frac (3309044059741417235283968) (3429537824344198086692649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3013223742940088786048073048863351538481356482635683058690093209702473239254070906346398170285267763853644960692292207012272412663901881893641036079871707176643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3429537824344198086692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2907356803727438160487163376365410036214104968744034708226474593944861416935447773101040879926876292672783678465553047895680323374497354632098817581512419966976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3309044059741417235283968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1062355147438413592930861512778744009724912898855850995105219148098111365594317848750460355508575544118305187888723543497099570804798438930882000986429 : Int) * 3429537824344198086692649 * (2907356803727438160487163376365410036214104968744034708226474593944861416935447773101040879926876292672783678465553047895680323374497354632098817581512419966976 : Int) = (1062355147438413592930861512778744009724912898855850995105219148098111365594317848750460355508575544118305187888723543497099570804798438930882000986429 : Int) * 3013223742940088786048073048863351538481356482635683058690093209702473239254070906346398170285267763853644960692292207012272412663901881893641036079871707176643 * (3309044059741417235283968 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G018082P04LogY) * q11EdgeS001G018082P04LogP6) / ((1 : Rat) - (q11EdgeS001G018082P04LogY ^ 2))) = N3.frac (1062355147438413592930861512778744009724912898855850995105219148098111365594317848750460355508575544118305187888723543497099570804798438930882000986429) (2907356803727438160487163376365410036214104968744034708226474593944861416935447773101040879926876292672783678465553047895680323374497354632098817581512419966976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2907356803727438160487163376365410036214104968744034708226474593944861416935447773101040879926876292672783678465553047895680323374497354632098817581512419966976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1453678401863719080243581688182705018107052484372017354113237296972430708467723886550520439963438146336391839232776523947840161687248677316049408790756209983488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1062355147438413592930861512778744009724912898855850995105219148098111365594317848750460355508575544118305187888723543497099570804798438930882000986429 : Int) * (1453678401863719080243581688182705018107052484372017354113237296972430708467723886550520439963438146336391839232776523947840161687248677316049408790756209983488 : Int) = (1062355147438413592930861512778744009724912898855850995105219148098111365594317848750460355508575544118305187888723543497099570804798438930882000986429 : Int) * 1 * 2907356803727438160487163376365410036214104968744034708226474593944861416935447773101040879926876292672783678465553047895680323374497354632098817581512419966976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G018082P04LogY) * q11EdgeS001G018082P04LogP6) / ((1 : Rat) - (q11EdgeS001G018082P04LogY ^ 2)))) = N3.frac (1062355147438413592930861512778744009724912898855850995105219148098111365594317848750460355508575544118305187888723543497099570804798438930882000986429) (1453678401863719080243581688182705018107052484372017354113237296972430708467723886550520439963438146336391839232776523947840161687248677316049408790756209983488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G018082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G018082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G018082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G018082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((188097377517 : Int) * 1099511627776 - (752389510067 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G018082P04LogUp - q11EdgeS001G018082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (752389510067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (752389510067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (752389510067 : Int) = (1 : Int) * 1099511627776 * (752389510067 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G018082P04LogUp - q11EdgeS001G018082P04LogDown) / q11EdgeS001G018082P04LogDown) = N3.frac (1) (752389510067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (37584952338253680825327449695330699846573559154258148480329751409164178216589629375730731787982355863651618345626546195125598412473434355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1453678401863719080243581688182705018107052484372017354113237296972430708467723886550520439963438146336391839232776523947840161687248677316049408790756209983488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (559666184717531845893778949950341431971215206483226681333596359334385822760073696321950369385923686339510858104618961719918462249590740766679022384441140843642880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14258499259328610711998989155253288868906124673248366367426883532293670632491197141967433233293412929799169666996410920285484661114392376 : Int) * 1453678401863719080243581688182705018107052484372017354113237296972430708467723886550520439963438146336391839232776523947840161687248677316049408790756209983488 - (1062355147438413592930861512778744009724912898855850995105219148098111365594317848750460355508575544118305187888723543497099570804798438930882000986429 : Int) * 37584952338253680825327449695330699846573559154258148480329751409164178216589629375730731787982355863651618345626546195125598412473434355) * (559666184717531845893778949950341431971215206483226681333596359334385822760073696321950369385923686339510858104618961719918462249590740766679022384441140843642880 : Int) = (-212319010646096046938151959256961285743472467794615970012642438450184564233763409860308508313937474487623094582556826154501911035944050799541902767038064983801021 : Int) * 37584952338253680825327449695330699846573559154258148480329751409164178216589629375730731787982355863651618345626546195125598412473434355 * 1453678401863719080243581688182705018107052484372017354113237296972430708467723886550520439963438146336391839232776523947840161687248677316049408790756209983488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082P04LogY) * q11EdgeS001G018082P04LogP6) / ((1 : Rat) - (q11EdgeS001G018082P04LogY ^ 2))))) = N3.frac (-212319010646096046938151959256961285743472467794615970012642438450184564233763409860308508313937474487623094582556826154501911035944050799541902767038064983801021) (559666184717531845893778949950341431971215206483226681333596359334385822760073696321950369385923686339510858104618961719918462249590740766679022384441140843642880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G018082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (559666184717531845893778949950341431971215206483226681333596359334385822760073696321950369385923686339510858104618961719918462249590740766679022384441140843642880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (53373926612618622388246436114343779751893540046999614842757831510008413578040475494570767344086044916106305895292183086387487626036714626949217070049394688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-212319010646096046938151959256961285743472467794615970012642438450184564233763409860308508313937474487623094582556826154501911035944050799541902767038064983801021 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 559666184717531845893778949950341431971215206483226681333596359334385822760073696321950369385923686339510858104618961719918462249590740766679022384441140843642880) * (53373926612618622388246436114343779751893540046999614842757831510008413578040475494570767344086044916106305895292183086387487626036714626949217070049394688000000000000000000000 : Int) = (53743654760103364380699486783314299732516997825541546152604226113451881329750171653867645897590635694950754054078107598735909099085478697418512757802875738607852255896852275667 : Int) * 559666184717531845893778949950341431971215206483226681333596359334385822760073696321950369385923686339510858104618961719918462249590740766679022384441140843642880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082P04LogY) * q11EdgeS001G018082P04LogP6) / ((1 : Rat) - (q11EdgeS001G018082P04LogY ^ 2))))) + ((q11EdgeS001G018082P04LogK : Rat) * L2.lo)) = N3.frac (53743654760103364380699486783314299732516997825541546152604226113451881329750171653867645897590635694950754054078107598735909099085478697418512757802875738607852255896852275667) (53373926612618622388246436114343779751893540046999614842757831510008413578040475494570767344086044916106305895292183086387487626036714626949217070049394688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (37584952338253680825327449695330699846573559154258148480329751409164178216589629375730731787982355863651618345626546195125598412473434355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1453678401863719080243581688182705018107052484372017354113237296972430708467723886550520439963438146336391839232776523947840161687248677316049408790756209983488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (559666184717531845893778949950341431971215206483226681333596359334385822760073696321950369385923686339510858104618961719918462249590740766679022384441140843642880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14258499259328610711998989155253288868906124673248366367426883532293670632491197141967433233293412929799169666996410920285484661114392376 : Int) * 1453678401863719080243581688182705018107052484372017354113237296972430708467723886550520439963438146336391839232776523947840161687248677316049408790756209983488 + (1062355147438413592930861512778744009724912898855850995105219148098111365594317848750460355508575544118305187888723543497099570804798438930882000986429 : Int) * 37584952338253680825327449695330699846573559154258148480329751409164178216589629375730731787982355863651618345626546195125598412473434355) * (559666184717531845893778949950341431971215206483226681333596359334385822760073696321950369385923686339510858104618961719918462249590740766679022384441140843642880 : Int) = (-212319009828082583410573492700197920903839580306433037893637172219165820198217658352683764776083000746019925611461831480184782543177381279847104790258924224250691 : Int) * 37584952338253680825327449695330699846573559154258148480329751409164178216589629375730731787982355863651618345626546195125598412473434355 * 1453678401863719080243581688182705018107052484372017354113237296972430708467723886550520439963438146336391839232776523947840161687248677316049408790756209983488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P04LogY) * q11EdgeS001G018082P04LogP6) / ((1 : Rat) - (q11EdgeS001G018082P04LogY ^ 2))))) = N3.frac (-212319009828082583410573492700197920903839580306433037893637172219165820198217658352683764776083000746019925611461831480184782543177381279847104790258924224250691) (559666184717531845893778949950341431971215206483226681333596359334385822760073696321950369385923686339510858104618961719918462249590740766679022384441140843642880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (559666184717531845893778949950341431971215206483226681333596359334385822760073696321950369385923686339510858104618961719918462249590740766679022384441140843642880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (752389510067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (559666184717531845893778949950341431971215206483226681333596359334385822760073696321950369385923686339510858104618961719918462249590740766679022384441140843642880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-212319009828082583410573492700197920903839580306433037893637172219165820198217658352683764776083000746019925611461831480184782543177381279847104790258924224250691 : Int) * 752389510067 + (1 : Int) * 559666184717531845893778949950341431971215206483226681333596359334385822760073696321950369385923686339510858104618961719918462249590740766679022384441140843642880) * (559666184717531845893778949950341431971215206483226681333596359334385822760073696321950369385923686339510858104618961719918462249590740766679022384441140843642880 : Int) = (-212319009827338731752317792424963292723670479671444273278964408570254073415813290715581831942601416360901826965274435474610404679580591971356339339398507872650051 : Int) * 559666184717531845893778949950341431971215206483226681333596359334385822760073696321950369385923686339510858104618961719918462249590740766679022384441140843642880 * 752389510067 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P04LogY) * q11EdgeS001G018082P04LogP6) / ((1 : Rat) - (q11EdgeS001G018082P04LogY ^ 2))))) + ((q11EdgeS001G018082P04LogUp - q11EdgeS001G018082P04LogDown) / q11EdgeS001G018082P04LogDown)) = N3.frac (-212319009827338731752317792424963292723670479671444273278964408570254073415813290715581831942601416360901826965274435474610404679580591971356339339398507872650051) (559666184717531845893778949950341431971215206483226681333596359334385822760073696321950369385923686339510858104618961719918462249590740766679022384441140843642880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G018082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (559666184717531845893778949950341431971215206483226681333596359334385822760073696321950369385923686339510858104618961719918462249590740766679022384441140843642880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (53373926612618622388246436114343779751893540046999614842757831510008413578040475494570767344086044916106305895292183086387487626036714626949217070049394688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-212319009827338731752317792424963292723670479671444273278964408570254073415813290715581831942601416360901826965274435474610404679580591971356339339398507872650051 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 559666184717531845893778949950341431971215206483226681333596359334385822760073696321950369385923686339510858104618961719918462249590740766679022384441140843642880) * (53373926612618622388246436114343779751893540046999614842757831510008413578040475494570767344086044916106305895292183086387487626036714626949217070049394688000000000000000000000 : Int) = (53743654838186146667052931760257607295496652712080278642916846304348577819143149546113458124539965597539137571920804556569249560108112893854956120242864694361591426426111221293 : Int) * 559666184717531845893778949950341431971215206483226681333596359334385822760073696321950369385923686339510858104618961719918462249590740766679022384441140843642880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P04LogY) * q11EdgeS001G018082P04LogP6) / ((1 : Rat) - (q11EdgeS001G018082P04LogY ^ 2))))) + ((q11EdgeS001G018082P04LogUp - q11EdgeS001G018082P04LogDown) / q11EdgeS001G018082P04LogDown)) + ((q11EdgeS001G018082P04LogK : Rat) * L2.hi)) = N3.frac (53743654838186146667052931760257607295496652712080278642916846304348577819143149546113458124539965597539137571920804556569249560108112893854956120242864694361591426426111221293) (53373926612618622388246436114343779751893540046999614842757831510008413578040475494570767344086044916106305895292183086387487626036714626949217070049394688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (53373926612618622388246436114343779751893540046999614842757831510008413578040475494570767344086044916106305895292183086387487626036714626949217070049394688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1107128088154 : Int) * 53373926612618622388246436114343779751893540046999614842757831510008413578040475494570767344086044916106305895292183086387487626036714626949217070049394688000000000000000000000 ≤ (53743654760103364380699486783314299732516997825541546152604226113451881329750171653867645897590635694950754054078107598735909099085478697418512757802875738607852255896852275667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12264176000412534732174482101374223172118994128863423011770250012708538626208130406329263009766806479717247278679855637284378417227111037934913420174596064461740373233046126592 rfl
  have hInt115 : (53743654760103364380699486783314299732516997825541546152604226113451881329750171653867645897590635694950754054078107598735909099085478697418512757802875738607852255896852275667 : Int) * 1099511627776 < ((1107128088154 : Int)+1) * 53373926612618622388246436114343779751893540046999614842757831510008413578040475494570767344086044916106305895292183086387487626036714626949217070049394688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41109750612206087656071954012969556579774545918136191830987581497299874951832345088241504334319238436389058616612327449103109208809603589014303649874798623538259626766953873407 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082P04LogY) * q11EdgeS001G018082P04LogP6) / ((1 : Rat) - (q11EdgeS001G018082P04LogY ^ 2))))) + ((q11EdgeS001G018082P04LogK : Rat) * L2.lo))) = N3.frac (1107128088154) 1099511627776 := root129_rdn_cert (1107128088154 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (53373926612618622388246436114343779751893540046999614842757831510008413578040475494570767344086044916106305895292183086387487626036714626949217070049394688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1107128089763 : Int)-1) * 53373926612618622388246436114343779751893540046999614842757831510008413578040475494570767344086044916106305895292183086387487626036714626949217070049394688000000000000000000000 < (53743654838186146667052931760257607295496652712080278642916846304348577819143149546113458124539965597539137571920804556569249560108112893854956120242864694361591426426111221293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39917235857162972296092097677748363196220949448929933065647796032677345584298065108836629586791658792570239670068857148803082653425570868016860637004134147619291113485781434367 rfl
  have hInt119 : (53743654838186146667052931760257607295496652712080278642916846304348577819143149546113458124539965597539137571920804556569249560108112893854956120242864694361591426426111221293 : Int) * 1099511627776 ≤ (1107128089763 : Int) * 53373926612618622388246436114343779751893540046999614842757831510008413578040475494570767344086044916106305895292183086387487626036714626949217070049394688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13456690755455650092154338436595416555672590598069681777110035477331067993742410385734137757294386123536066225223325937584404972611143758932356433045260540380708886514218565632 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P04LogY) * q11EdgeS001G018082P04LogP6) / ((1 : Rat) - (q11EdgeS001G018082P04LogY ^ 2))))) + ((q11EdgeS001G018082P04LogUp - q11EdgeS001G018082P04LogDown) / q11EdgeS001G018082P04LogDown)) + ((q11EdgeS001G018082P04LogK : Rat) * L2.hi))) = N3.frac (1107128089763) 1099511627776 := root129_rup_cert (1107128089763 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G018082P04LogPositive.lo = N3.frac (553564044077) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G018082P04LogPositive.hi = N3.frac (1107128089763) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1107128088154 : Int) * 549755813888 = (553564044077 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082P04LogY) * q11EdgeS001G018082P04LogP6) / ((1 : Rat) - (q11EdgeS001G018082P04LogY ^ 2))))) + ((q11EdgeS001G018082P04LogK : Rat) * L2.lo))) = q11EdgeS001G018082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1107128089763 : Int) * 1099511627776 = (1107128089763 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G018082P04LogY * q11EdgeS001G018082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P04LogY) * q11EdgeS001G018082P04LogP6) / ((1 : Rat) - (q11EdgeS001G018082P04LogY ^ 2))))) + ((q11EdgeS001G018082P04LogUp - q11EdgeS001G018082P04LogDown) / q11EdgeS001G018082P04LogDown)) + ((q11EdgeS001G018082P04LogK : Rat) * L2.hi))) = q11EdgeS001G018082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G018082P04LogValue : QI := ⟨((553564044077 : Rat) / 549755813888), ((1107128089763 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G018082P04LogValue_exact : logI q11EdgeS001G018082P04LogArgument = q11EdgeS001G018082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G018082P04LogArgument q11EdgeS001G018082P04LogK q11EdgeS001G018082P04LogPositive q11EdgeS001G018082P04LogValue q11EdgeS001G018082P04LogK_exact q11EdgeS001G018082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P04LogArgument = N3.frac (68705602828977253971568415423567263851949241) (25100897936830131506501887017488256025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25100897936830131506501887017488256025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25100897936830131506501887017488256024999999 rfl
  have hInt7 : (0 : Int) * 25100897936830131506501887017488256025000000 < (68705602828977253971568415423567263851949241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68705602828977253971568415423567263851949240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G018082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082P04LogPositive.lo = N3.frac (553564044077) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G018082P04LogPositive.hi = N3.frac (1107128089763) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G018082P04LogValue.lo = N3.frac (553564044077) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G018082P04LogValue.hi = N3.frac (1107128089763) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (553564044077 : Int) * 549755813888 = (553564044077 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G018082P04LogPositive.lo = q11EdgeS001G018082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1107128089763 : Int) * 1099511627776 = (1107128089763 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G018082P04LogPositive.hi = q11EdgeS001G018082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G018082P04AtanMagnitude : Rat := ((8272926313670076760171 : Rat) / 514094385850000000000)
def q11EdgeS001G018082P04AtanReduced : Rat := ((514094385850000000000 : Rat) / 8272926313670076760171)
def q11EdgeS001G018082P04AtanRatio : Rat := ((514094385850000000000 : Rat) / 8272926313670076760171)
def q11EdgeS001G018082P04AtanDown : Rat := ((68325612193 : Rat) / 1099511627776)
def q11EdgeS001G018082P04AtanUp : Rat := ((34162806097 : Rat) / 549755813888)
def q11EdgeS001G018082P04AtanIndex : Nat := 0
theorem q11EdgeS001G018082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G018082P04AtanArgument = q11EdgeS001G018082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G018082P04AtanArgument = N3.frac (8272926313670076760171) (514094385850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt5 : (0 : Int) * 514094385850000000000 ≤ (8272926313670076760171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8272926313670076760171 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G018082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G018082P04AtanMagnitude = N3.frac (8272926313670076760171) (514094385850000000000) := rfl
  have hInt8 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8272926313670076760171 : Int) * 514094385850000000000 = (8272926313670076760171 : Int) * 514094385850000000000 := rfl
  have hBridge11 : q11EdgeS001G018082P04AtanArgument = q11EdgeS001G018082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G018082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G018082P04AtanMagnitude = q11EdgeS001G018082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G018082P04AtanMagnitude = N3.frac (8272926313670076760171) (514094385850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt5 : (1 : Int) * 514094385850000000000 < (8272926313670076760171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7758831927820076760170 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G018082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8272926313670076760171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8272926313670076760171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 514094385850000000000 * (8272926313670076760171 : Int) = (514094385850000000000 : Int) * 1 * (8272926313670076760171 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G018082P04AtanMagnitude) = N3.frac (514094385850000000000) (8272926313670076760171) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G018082P04AtanReduced = N3.frac (514094385850000000000) (8272926313670076760171) := rfl
  have hInt14 : (8272926313670076760171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8272926313670076760171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (514094385850000000000 : Int) * 8272926313670076760171 = (514094385850000000000 : Int) * 8272926313670076760171 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G018082P04AtanMagnitude) = q11EdgeS001G018082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G018082P04AtanIndex_exact : atIdx q11EdgeS001G018082P04AtanReduced = q11EdgeS001G018082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G018082P04AtanReduced = N3.frac (514094385850000000000) (8272926313670076760171) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8272926313670076760171 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8272926313670076760170 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (514094385850000000000 : Int) * 8 < (1 : Int) * 8272926313670076760171 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4160171226870076760170 rfl
  have hBridge13 : q11EdgeS001G018082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G018082P04AtanIndex]
theorem q11EdgeS001G018082P04AtanRatio_exact : (q11EdgeS001G018082P04AtanReduced - (q11EdgeS001G018082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G018082P04AtanReduced * ((q11EdgeS001G018082P04AtanIndex : Rat) / 4)) = q11EdgeS001G018082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G018082P04AtanReduced = N3.frac (514094385850000000000) (8272926313670076760171) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G018082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G018082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G018082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G018082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8272926313670076760171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8272926313670076760171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((514094385850000000000 : Int) * 1 - (0 : Int) * 8272926313670076760171) * (8272926313670076760171 : Int) = (514094385850000000000 : Int) * 8272926313670076760171 * 1 := rfl
  have hBridge16 : (q11EdgeS001G018082P04AtanReduced - ((q11EdgeS001G018082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (514094385850000000000) (8272926313670076760171) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8272926313670076760171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (514094385850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8272926313670076760171 * 1 := rfl
  have hBridge22 : (q11EdgeS001G018082P04AtanReduced * ((q11EdgeS001G018082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G018082P04AtanReduced * ((q11EdgeS001G018082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8272926313670076760171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8272926313670076760171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (514094385850000000000 : Int) * 1 * (8272926313670076760171 : Int) = (514094385850000000000 : Int) * 8272926313670076760171 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082P04AtanReduced - ((q11EdgeS001G018082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082P04AtanReduced * ((q11EdgeS001G018082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (514094385850000000000) (8272926313670076760171) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G018082P04AtanRatio = N3.frac (514094385850000000000) (8272926313670076760171) := rfl
  have hInt35 : (8272926313670076760171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8272926313670076760171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (514094385850000000000 : Int) * 8272926313670076760171 = (514094385850000000000 : Int) * 8272926313670076760171 := rfl
  have hBridge38 : ((q11EdgeS001G018082P04AtanReduced - ((q11EdgeS001G018082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082P04AtanReduced * ((q11EdgeS001G018082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G018082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G018082P04AtanDown_exact : rdn q11EdgeS001G018082P04AtanRatio = q11EdgeS001G018082P04AtanDown := by
  have hBridge1 : q11EdgeS001G018082P04AtanRatio = N3.frac (514094385850000000000) (8272926313670076760171) := rfl
  have hInt2 : 0 < (8272926313670076760171 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (68325612193 : Int) * 8272926313670076760171 ≤ (514094385850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7349782105614385634997 rfl
  have hInt4 : (514094385850000000000 : Int) * 1099511627776 < ((68325612193 : Int)+1) * 8272926313670076760171 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 923144208055691125173 rfl
  have hBridge5 : (rdn q11EdgeS001G018082P04AtanRatio) = N3.frac (68325612193) 1099511627776 := root129_rdn_cert (68325612193 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082P04AtanDown = N3.frac (68325612193) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68325612193 : Int) * 1099511627776 = (68325612193 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G018082P04AtanRatio) = q11EdgeS001G018082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G018082P04AtanUp_exact : rup q11EdgeS001G018082P04AtanRatio = q11EdgeS001G018082P04AtanUp := by
  have hBridge1 : q11EdgeS001G018082P04AtanRatio = N3.frac (514094385850000000000) (8272926313670076760171) := rfl
  have hInt2 : 0 < (8272926313670076760171 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((68325612194 : Int)-1) * 8272926313670076760171 < (514094385850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7349782105614385634996 rfl
  have hInt4 : (514094385850000000000 : Int) * 1099511627776 ≤ (68325612194 : Int) * 8272926313670076760171 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 923144208055691125174 rfl
  have hBridge5 : (rup q11EdgeS001G018082P04AtanRatio) = N3.frac (68325612194) 1099511627776 := root129_rup_cert (68325612194 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082P04AtanUp = N3.frac (34162806097) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68325612194 : Int) * 549755813888 = (34162806097 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G018082P04AtanRatio) = q11EdgeS001G018082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G018082P04AtanH0 : Rat := ((8936005219205762687456126622406598337402050708847763344751022277439495564764863266406370761545125076258834211745114365347333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G018082P04AtanH1 : Rat := ((2461364653284615639799107879795782145522714846778790371170292931773019205138421934347617346688477243 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G018082P04AtanH2 : Rat := ((1221057812502094234378731697195138910014229980923589656763453949508277582213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G018082P04AtanH3 : Rat := ((144255467410781245592411259069583377310563903266239 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G018082P04AtanH4 : Rat := ((13256168512226986849344695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G018082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082P04AtanP1 : Rat := ((4668389281548230269249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G018082P04AtanP2 : Rat := ((21793858484074401586264107468058831035024001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G018082P04AtanP3 : Rat := ((101742215350631898476503468299104021018534746451836686417407245249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G018082P04AtanP4 : Rat := ((474972267623861773540055688410922042952626446170257028900334649537360931232342646048001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G018082P04AtanP5 : Rat := ((2217355443207893817585283225485647782590636732658618954268867511062672619695317965944065462097201694008221249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G018082P04AtanP6 : Rat := ((10351478384454357124251904869103286441315466796343203949063994581553445830526009374509102597631070189162252493623618014358833072001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G018082P04AtanH6_exact : hsum (-q11EdgeS001G018082P04AtanDown ^ 2) 6 0 = q11EdgeS001G018082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G018082P04AtanDown = N3.frac (68325612193) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68325612193 : Int) * (68325612193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4668389281548230269249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanDown) = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P04AtanDown ^ 2) = (q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanDown) := pow_two q11EdgeS001G018082P04AtanDown
  have hBridge8 : (q11EdgeS001G018082P04AtanDown ^ 2) = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P04AtanDown ^ 2)) = N3.frac (-4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G018082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G018082P04AtanH5_exact : hsum (-q11EdgeS001G018082P04AtanDown ^ 2) 5 1 = q11EdgeS001G018082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G018082P04AtanDown = N3.frac (68325612193) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68325612193 : Int) * (68325612193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4668389281548230269249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanDown) = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P04AtanDown ^ 2) = (q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanDown) := pow_two q11EdgeS001G018082P04AtanDown
  have hBridge8 : (q11EdgeS001G018082P04AtanDown ^ 2) = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P04AtanDown ^ 2)) = N3.frac (-4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4668389281548230269249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P04AtanDown ^ 2)) * q11EdgeS001G018082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082P04AtanDown ^ 2)) * q11EdgeS001G018082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082P04AtanDown ^ 2)) * q11EdgeS001G018082P04AtanH6)) = q11EdgeS001G018082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P04AtanDown ^ 2) 5 0 q11EdgeS001G018082P04AtanH6 q11EdgeS001G018082P04AtanH5 q11EdgeS001G018082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_02aea831517bec92 : q11EdgeS001G018082P04AtanH4 = N3.frac (13256168512226986849344695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G018082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P04AtanH4_exact : hsum (-q11EdgeS001G018082P04AtanDown ^ 2) 4 2 = q11EdgeS001G018082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G018082P04AtanDown = N3.frac (68325612193) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68325612193 : Int) * (68325612193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4668389281548230269249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanDown) = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P04AtanDown ^ 2) = (q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanDown) := pow_two q11EdgeS001G018082P04AtanDown
  have hBridge8 : (q11EdgeS001G018082P04AtanDown ^ 2) = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P04AtanDown ^ 2)) = N3.frac (-4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P04AtanH4 = N3.frac (13256168512226986849344695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_02aea831517bec92
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4668389281548230269249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4668389281548230269249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P04AtanDown ^ 2)) * q11EdgeS001G018082P04AtanH5) = N3.frac (-4668389281548230269249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4668389281548230269249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13256168512226986849344695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082P04AtanDown ^ 2)) * q11EdgeS001G018082P04AtanH5)) = N3.frac (13256168512226986849344695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13256168512226986849344695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13256168512226986849344695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082P04AtanDown ^ 2)) * q11EdgeS001G018082P04AtanH5)) = q11EdgeS001G018082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P04AtanDown ^ 2) 4 1 q11EdgeS001G018082P04AtanH5 q11EdgeS001G018082P04AtanH4 q11EdgeS001G018082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bdd9d288b0a598fe : q11EdgeS001G018082P04AtanH3 = N3.frac (144255467410781245592411259069583377310563903266239) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G018082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P04AtanH3_exact : hsum (-q11EdgeS001G018082P04AtanDown ^ 2) 3 3 = q11EdgeS001G018082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G018082P04AtanDown = N3.frac (68325612193) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68325612193 : Int) * (68325612193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4668389281548230269249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanDown) = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P04AtanDown ^ 2) = (q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanDown) := pow_two q11EdgeS001G018082P04AtanDown
  have hBridge8 : (q11EdgeS001G018082P04AtanDown ^ 2) = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P04AtanDown ^ 2)) = N3.frac (-4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P04AtanH3 = N3.frac (144255467410781245592411259069583377310563903266239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bdd9d288b0a598fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P04AtanH4 = N3.frac (13256168512226986849344695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_02aea831517bec92
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4668389281548230269249 : Int) * (13256168512226986849344695 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-61884954996877615679077052761234519339059784055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P04AtanDown ^ 2)) * q11EdgeS001G018082P04AtanH4) = N3.frac (-61884954996877615679077052761234519339059784055) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-61884954996877615679077052761234519339059784055 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144255467410781245592411259069583377310563903266239 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082P04AtanDown ^ 2)) * q11EdgeS001G018082P04AtanH4)) = N3.frac (144255467410781245592411259069583377310563903266239) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144255467410781245592411259069583377310563903266239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144255467410781245592411259069583377310563903266239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082P04AtanDown ^ 2)) * q11EdgeS001G018082P04AtanH4)) = q11EdgeS001G018082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P04AtanDown ^ 2) 3 2 q11EdgeS001G018082P04AtanH4 q11EdgeS001G018082P04AtanH3 q11EdgeS001G018082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_60471756ab4ee3ce : q11EdgeS001G018082P04AtanH2 = N3.frac (1221057812502094234378731697195138910014229980923589656763453949508277582213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G018082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P04AtanH2_exact : hsum (-q11EdgeS001G018082P04AtanDown ^ 2) 2 4 = q11EdgeS001G018082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G018082P04AtanDown = N3.frac (68325612193) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68325612193 : Int) * (68325612193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4668389281548230269249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanDown) = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P04AtanDown ^ 2) = (q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanDown) := pow_two q11EdgeS001G018082P04AtanDown
  have hBridge8 : (q11EdgeS001G018082P04AtanDown ^ 2) = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P04AtanDown ^ 2)) = N3.frac (-4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P04AtanH2 = N3.frac (1221057812502094234378731697195138910014229980923589656763453949508277582213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_60471756ab4ee3ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P04AtanH3 = N3.frac (144255467410781245592411259069583377310563903266239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bdd9d288b0a598fe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4668389281548230269249 : Int) * (144255467410781245592411259069583377310563903266239 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-673440677865221204498694163940724290843271922242856242963829597501584511 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P04AtanDown ^ 2)) * q11EdgeS001G018082P04AtanH3) = N3.frac (-673440677865221204498694163940724290843271922242856242963829597501584511) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-673440677865221204498694163940724290843271922242856242963829597501584511 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221057812502094234378731697195138910014229980923589656763453949508277582213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082P04AtanDown ^ 2)) * q11EdgeS001G018082P04AtanH3)) = N3.frac (1221057812502094234378731697195138910014229980923589656763453949508277582213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221057812502094234378731697195138910014229980923589656763453949508277582213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221057812502094234378731697195138910014229980923589656763453949508277582213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082P04AtanDown ^ 2)) * q11EdgeS001G018082P04AtanH3)) = q11EdgeS001G018082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P04AtanDown ^ 2) 2 3 q11EdgeS001G018082P04AtanH3 q11EdgeS001G018082P04AtanH2 q11EdgeS001G018082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_28a84e986c215b34 : q11EdgeS001G018082P04AtanH1 = N3.frac (2461364653284615639799107879795782145522714846778790371170292931773019205138421934347617346688477243) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G018082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P04AtanH1_exact : hsum (-q11EdgeS001G018082P04AtanDown ^ 2) 1 5 = q11EdgeS001G018082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G018082P04AtanDown = N3.frac (68325612193) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68325612193 : Int) * (68325612193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4668389281548230269249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanDown) = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P04AtanDown ^ 2) = (q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanDown) := pow_two q11EdgeS001G018082P04AtanDown
  have hBridge8 : (q11EdgeS001G018082P04AtanDown ^ 2) = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P04AtanDown ^ 2)) = N3.frac (-4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P04AtanH1 = N3.frac (2461364653284615639799107879795782145522714846778790371170292931773019205138421934347617346688477243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_28a84e986c215b34
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P04AtanH2 = N3.frac (1221057812502094234378731697195138910014229980923589656763453949508277582213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_60471756ab4ee3ce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4668389281548230269249 : Int) * (1221057812502094234378731697195138910014229980923589656763453949508277582213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5700373204035505367142190830050546843408876543143578118540125261644578138217900928903863723268037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P04AtanDown ^ 2)) * q11EdgeS001G018082P04AtanH2) = N3.frac (-5700373204035505367142190830050546843408876543143578118540125261644578138217900928903863723268037) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5700373204035505367142190830050546843408876543143578118540125261644578138217900928903863723268037 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461364653284615639799107879795782145522714846778790371170292931773019205138421934347617346688477243 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082P04AtanDown ^ 2)) * q11EdgeS001G018082P04AtanH2)) = N3.frac (2461364653284615639799107879795782145522714846778790371170292931773019205138421934347617346688477243) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461364653284615639799107879795782145522714846778790371170292931773019205138421934347617346688477243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461364653284615639799107879795782145522714846778790371170292931773019205138421934347617346688477243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082P04AtanDown ^ 2)) * q11EdgeS001G018082P04AtanH2)) = q11EdgeS001G018082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P04AtanDown ^ 2) 1 4 q11EdgeS001G018082P04AtanH2 q11EdgeS001G018082P04AtanH1 q11EdgeS001G018082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_80a4cc3a30eff4bb : q11EdgeS001G018082P04AtanH0 = N3.frac (8936005219205762687456126622406598337402050708847763344751022277439495564764863266406370761545125076258834211745114365347333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G018082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P04AtanH0_exact : hsum (-q11EdgeS001G018082P04AtanDown ^ 2) 0 6 = q11EdgeS001G018082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G018082P04AtanDown = N3.frac (68325612193) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68325612193 : Int) * (68325612193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4668389281548230269249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanDown) = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P04AtanDown ^ 2) = (q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanDown) := pow_two q11EdgeS001G018082P04AtanDown
  have hBridge8 : (q11EdgeS001G018082P04AtanDown ^ 2) = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P04AtanDown ^ 2)) = N3.frac (-4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P04AtanH0 = N3.frac (8936005219205762687456126622406598337402050708847763344751022277439495564764863266406370761545125076258834211745114365347333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_80a4cc3a30eff4bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P04AtanH1 = N3.frac (2461364653284615639799107879795782145522714846778790371170292931773019205138421934347617346688477243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_28a84e986c215b34
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4668389281548230269249 : Int) * (2461364653284615639799107879795782145522714846778790371170292931773019205138421934347617346688477243 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-11490608365375575701633308583837807150379863305496127207212392973848445523491472985350387570552509666570279140455699200507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P04AtanDown ^ 2)) * q11EdgeS001G018082P04AtanH1) = N3.frac (-11490608365375575701633308583837807150379863305496127207212392973848445523491472985350387570552509666570279140455699200507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-11490608365375575701633308583837807150379863305496127207212392973848445523491472985350387570552509666570279140455699200507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8936005219205762687456126622406598337402050708847763344751022277439495564764863266406370761545125076258834211745114365347333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082P04AtanDown ^ 2)) * q11EdgeS001G018082P04AtanH1)) = N3.frac (8936005219205762687456126622406598337402050708847763344751022277439495564764863266406370761545125076258834211745114365347333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8936005219205762687456126622406598337402050708847763344751022277439495564764863266406370761545125076258834211745114365347333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8936005219205762687456126622406598337402050708847763344751022277439495564764863266406370761545125076258834211745114365347333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082P04AtanDown ^ 2)) * q11EdgeS001G018082P04AtanH1)) = q11EdgeS001G018082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P04AtanDown ^ 2) 0 5 q11EdgeS001G018082P04AtanH1 q11EdgeS001G018082P04AtanH0 q11EdgeS001G018082P04AtanH1_exact hBridge33
theorem q11EdgeS001G018082P04AtanP0_exact : (q11EdgeS001G018082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G018082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G018082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4ea7f157f3c4a0d6 : q11EdgeS001G018082P04AtanP1 = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G018082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P04AtanP1_exact : (q11EdgeS001G018082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G018082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G018082P04AtanP1 = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4ea7f157f3c4a0d6
  have hBridge2 : q11EdgeS001G018082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082P04AtanDown = N3.frac (68325612193) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68325612193 : Int) * (68325612193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4668389281548230269249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanDown) = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P04AtanDown ^ 2) = (q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanDown) := pow_two q11EdgeS001G018082P04AtanDown
  have hBridge10 : (q11EdgeS001G018082P04AtanDown ^ 2) = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4668389281548230269249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4668389281548230269249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P04AtanP0 * (q11EdgeS001G018082P04AtanDown ^ 2)) = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4668389281548230269249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4668389281548230269249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P04AtanP0 * (q11EdgeS001G018082P04AtanDown ^ 2)) = q11EdgeS001G018082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P04AtanDown ^ 2) 0 q11EdgeS001G018082P04AtanP0 q11EdgeS001G018082P04AtanP1 q11EdgeS001G018082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0c9007ba8550dfad : q11EdgeS001G018082P04AtanP2 = N3.frac (21793858484074401586264107468058831035024001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G018082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P04AtanP2_exact : (q11EdgeS001G018082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G018082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G018082P04AtanP2 = N3.frac (21793858484074401586264107468058831035024001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0c9007ba8550dfad
  have hBridge2 : q11EdgeS001G018082P04AtanP1 = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4ea7f157f3c4a0d6
  have hBridge3 : q11EdgeS001G018082P04AtanDown = N3.frac (68325612193) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68325612193 : Int) * (68325612193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4668389281548230269249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanDown) = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P04AtanDown ^ 2) = (q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanDown) := pow_two q11EdgeS001G018082P04AtanDown
  have hBridge10 : (q11EdgeS001G018082P04AtanDown ^ 2) = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4668389281548230269249 : Int) * (4668389281548230269249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (21793858484074401586264107468058831035024001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P04AtanP1 * (q11EdgeS001G018082P04AtanDown ^ 2)) = N3.frac (21793858484074401586264107468058831035024001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21793858484074401586264107468058831035024001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (21793858484074401586264107468058831035024001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P04AtanP1 * (q11EdgeS001G018082P04AtanDown ^ 2)) = q11EdgeS001G018082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P04AtanDown ^ 2) 1 q11EdgeS001G018082P04AtanP1 q11EdgeS001G018082P04AtanP2 q11EdgeS001G018082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_85c3442fd03f64c8 : q11EdgeS001G018082P04AtanP3 = N3.frac (101742215350631898476503468299104021018534746451836686417407245249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G018082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P04AtanP3_exact : (q11EdgeS001G018082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G018082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G018082P04AtanP3 = N3.frac (101742215350631898476503468299104021018534746451836686417407245249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_85c3442fd03f64c8
  have hBridge2 : q11EdgeS001G018082P04AtanP2 = N3.frac (21793858484074401586264107468058831035024001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0c9007ba8550dfad
  have hBridge3 : q11EdgeS001G018082P04AtanDown = N3.frac (68325612193) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68325612193 : Int) * (68325612193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4668389281548230269249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanDown) = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P04AtanDown ^ 2) = (q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanDown) := pow_two q11EdgeS001G018082P04AtanDown
  have hBridge10 : (q11EdgeS001G018082P04AtanDown ^ 2) = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21793858484074401586264107468058831035024001 : Int) * (4668389281548230269249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (101742215350631898476503468299104021018534746451836686417407245249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P04AtanP2 * (q11EdgeS001G018082P04AtanDown ^ 2)) = N3.frac (101742215350631898476503468299104021018534746451836686417407245249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (101742215350631898476503468299104021018534746451836686417407245249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (101742215350631898476503468299104021018534746451836686417407245249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P04AtanP2 * (q11EdgeS001G018082P04AtanDown ^ 2)) = q11EdgeS001G018082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P04AtanDown ^ 2) 2 q11EdgeS001G018082P04AtanP2 q11EdgeS001G018082P04AtanP3 q11EdgeS001G018082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_81be35fc32cd78cc : q11EdgeS001G018082P04AtanP4 = N3.frac (474972267623861773540055688410922042952626446170257028900334649537360931232342646048001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G018082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P04AtanP4_exact : (q11EdgeS001G018082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G018082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G018082P04AtanP4 = N3.frac (474972267623861773540055688410922042952626446170257028900334649537360931232342646048001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_81be35fc32cd78cc
  have hBridge2 : q11EdgeS001G018082P04AtanP3 = N3.frac (101742215350631898476503468299104021018534746451836686417407245249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_85c3442fd03f64c8
  have hBridge3 : q11EdgeS001G018082P04AtanDown = N3.frac (68325612193) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68325612193 : Int) * (68325612193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4668389281548230269249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanDown) = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P04AtanDown ^ 2) = (q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanDown) := pow_two q11EdgeS001G018082P04AtanDown
  have hBridge10 : (q11EdgeS001G018082P04AtanDown ^ 2) = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (101742215350631898476503468299104021018534746451836686417407245249 : Int) * (4668389281548230269249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (474972267623861773540055688410922042952626446170257028900334649537360931232342646048001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P04AtanP3 * (q11EdgeS001G018082P04AtanDown ^ 2)) = N3.frac (474972267623861773540055688410922042952626446170257028900334649537360931232342646048001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (474972267623861773540055688410922042952626446170257028900334649537360931232342646048001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (474972267623861773540055688410922042952626446170257028900334649537360931232342646048001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P04AtanP3 * (q11EdgeS001G018082P04AtanDown ^ 2)) = q11EdgeS001G018082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P04AtanDown ^ 2) 3 q11EdgeS001G018082P04AtanP3 q11EdgeS001G018082P04AtanP4 q11EdgeS001G018082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_373b218c4d9a158f : q11EdgeS001G018082P04AtanP5 = N3.frac (2217355443207893817585283225485647782590636732658618954268867511062672619695317965944065462097201694008221249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G018082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P04AtanP5_exact : (q11EdgeS001G018082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G018082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G018082P04AtanP5 = N3.frac (2217355443207893817585283225485647782590636732658618954268867511062672619695317965944065462097201694008221249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_373b218c4d9a158f
  have hBridge2 : q11EdgeS001G018082P04AtanP4 = N3.frac (474972267623861773540055688410922042952626446170257028900334649537360931232342646048001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_81be35fc32cd78cc
  have hBridge3 : q11EdgeS001G018082P04AtanDown = N3.frac (68325612193) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68325612193 : Int) * (68325612193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4668389281548230269249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanDown) = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P04AtanDown ^ 2) = (q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanDown) := pow_two q11EdgeS001G018082P04AtanDown
  have hBridge10 : (q11EdgeS001G018082P04AtanDown ^ 2) = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (474972267623861773540055688410922042952626446170257028900334649537360931232342646048001 : Int) * (4668389281548230269249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2217355443207893817585283225485647782590636732658618954268867511062672619695317965944065462097201694008221249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P04AtanP4 * (q11EdgeS001G018082P04AtanDown ^ 2)) = N3.frac (2217355443207893817585283225485647782590636732658618954268867511062672619695317965944065462097201694008221249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2217355443207893817585283225485647782590636732658618954268867511062672619695317965944065462097201694008221249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2217355443207893817585283225485647782590636732658618954268867511062672619695317965944065462097201694008221249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P04AtanP4 * (q11EdgeS001G018082P04AtanDown ^ 2)) = q11EdgeS001G018082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P04AtanDown ^ 2) 4 q11EdgeS001G018082P04AtanP4 q11EdgeS001G018082P04AtanP5 q11EdgeS001G018082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ff5fe365ecd17f4c : q11EdgeS001G018082P04AtanP6 = N3.frac (10351478384454357124251904869103286441315466796343203949063994581553445830526009374509102597631070189162252493623618014358833072001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G018082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P04AtanP6_exact : (q11EdgeS001G018082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G018082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G018082P04AtanP6 = N3.frac (10351478384454357124251904869103286441315466796343203949063994581553445830526009374509102597631070189162252493623618014358833072001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ff5fe365ecd17f4c
  have hBridge2 : q11EdgeS001G018082P04AtanP5 = N3.frac (2217355443207893817585283225485647782590636732658618954268867511062672619695317965944065462097201694008221249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_373b218c4d9a158f
  have hBridge3 : q11EdgeS001G018082P04AtanDown = N3.frac (68325612193) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68325612193 : Int) * (68325612193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4668389281548230269249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanDown) = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P04AtanDown ^ 2) = (q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanDown) := pow_two q11EdgeS001G018082P04AtanDown
  have hBridge10 : (q11EdgeS001G018082P04AtanDown ^ 2) = N3.frac (4668389281548230269249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2217355443207893817585283225485647782590636732658618954268867511062672619695317965944065462097201694008221249 : Int) * (4668389281548230269249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10351478384454357124251904869103286441315466796343203949063994581553445830526009374509102597631070189162252493623618014358833072001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P04AtanP5 * (q11EdgeS001G018082P04AtanDown ^ 2)) = N3.frac (10351478384454357124251904869103286441315466796343203949063994581553445830526009374509102597631070189162252493623618014358833072001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10351478384454357124251904869103286441315466796343203949063994581553445830526009374509102597631070189162252493623618014358833072001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10351478384454357124251904869103286441315466796343203949063994581553445830526009374509102597631070189162252493623618014358833072001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P04AtanP5 * (q11EdgeS001G018082P04AtanDown ^ 2)) = q11EdgeS001G018082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P04AtanDown ^ 2) 5 q11EdgeS001G018082P04AtanP5 q11EdgeS001G018082P04AtanP6 q11EdgeS001G018082P04AtanP5_exact hBridge19
def q11EdgeS001G018082P04AtanSeries : QI := ⟨((9595551724319660399300102623614011817462973338628229602762830564423179143653277999247162552476300383240420250881388887654099280948690304225576188310285577936727 : Rat) / (45045 * 2 ^ 520)), ((9595551724460284464137793696399009795362212097076144170330539290930704304028253361633474537950339389211621017654979361350545997641506958016864498554692900692137 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G018082P04AtanShifted : QI := ⟨((9595551724319660399300102623614011817462973338628229602762830564423179143653277999247162552476300383240420250881388887654099280948690304225576188310285577936727 : Rat) / (45045 * 2 ^ 520)), ((9595551724460284464137793696399009795362212097076144170330539290930704304028253361633474537950339389211621017654979361350545997641506958016864498554692900692137 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G018082P04AtanPositive : QI := ⟨((4449253971064789883123313175638711371009257456320546990457665502906798510487280346664881541523041370497003848596959470784997159970427197622664031019359369964787510527239749307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4449253971067472074316145227855936565261798770678008308688246080933473031757849373205329615238526133606990201790387100728250247921312775624010499184147147165615175718144999749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G018082P04AtanValue : QI := ⟨((414717739881 : Rat) / 274877906944), ((829435479763 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_4b9747da846fc89f : q11EdgeS001G018082P04AtanSeries.lo = N3.frac (9595551724319660399300102623614011817462973338628229602762830564423179143653277999247162552476300383240420250881388887654099280948690304225576188310285577936727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e904a7944ec6b5a : q11EdgeS001G018082P04AtanSeries.hi = N3.frac (9595551724460284464137793696399009795362212097076144170330539290930704304028253361633474537950339389211621017654979361350545997641506958016864498554692900692137) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P04AtanSeries_exact : atser q11EdgeS001G018082P04AtanRatio = q11EdgeS001G018082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G018082P04AtanRatio q11EdgeS001G018082P04AtanDown q11EdgeS001G018082P04AtanUp q11EdgeS001G018082P04AtanH0 q11EdgeS001G018082P04AtanP6 q11EdgeS001G018082P04AtanSeries
    q11EdgeS001G018082P04AtanDown_exact q11EdgeS001G018082P04AtanUp_exact q11EdgeS001G018082P04AtanH0_exact q11EdgeS001G018082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P04AtanDown = N3.frac (68325612193) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G018082P04AtanUp = N3.frac (34162806097) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G018082P04AtanH0 = N3.frac (8936005219205762687456126622406598337402050708847763344751022277439495564764863266406370761545125076258834211745114365347333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_80a4cc3a30eff4bb
  have hBridge7 : q11EdgeS001G018082P04AtanP6 = N3.frac (10351478384454357124251904869103286441315466796343203949063994581553445830526009374509102597631070189162252493623618014358833072001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ff5fe365ecd17f4c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (68325612193 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68325612193 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G018082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (68325612193 : Int) * (8936005219205762687456126622406598337402050708847763344751022277439495564764863266406370761545125076258834211745114365347333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (610558027162076896853916773304456182365651083855653032168898910268634626979667562773152933397906293430140657641977529889155192304831269 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanH0) = N3.frac (610558027162076896853916773304456182365651083855653032168898910268634626979667562773152933397906293430140657641977529889155192304831269) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (68325612193 : Int) * (10351478384454357124251904869103286441315466796343203949063994581553445830526009374509102597631070189162252493623618014358833072001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (707271097720450564780762367327879577051115637099713863554852619118674051319352917722591443834189422232263215433674529754650334021563172508193 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanP6) = N3.frac (707271097720450564780762367327879577051115637099713863554852619118674051319352917722591443834189422232263215433674529754650334021563172508193) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (707271097720450564780762367327879577051115637099713863554852619118674051319352917722591443834189422232263215433674529754650334021563172508193 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (707271097720450564780762367327879577051115637099713863554852619118674051319352917722591443834189422232263215433674529754650334021563172508193 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanP6) / (13 : Rat)) = N3.frac (707271097720450564780762367327879577051115637099713863554852619118674051319352917722591443834189422232263215433674529754650334021563172508193) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((610558027162076896853916773304456182365651083855653032168898910268634626979667562773152933397906293430140657641977529889155192304831269 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (707271097720450564780762367327879577051115637099713863554852619118674051319352917722591443834189422232263215433674529754650334021563172508193 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9595551724319660399300102623614011817462973338628229602762830564423179143653277999247162552476300383240420250881388887654099280948690304225576188310285577936727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanH0) - ((q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanP6) / (13 : Rat))) = N3.frac (9595551724319660399300102623614011817462973338628229602762830564423179143653277999247162552476300383240420250881388887654099280948690304225576188310285577936727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((610558027162076896853916773304456182365651083855653032168898910268634626979667562773152933397906293430140657641977529889155192304831269 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (707271097720450564780762367327879577051115637099713863554852619118674051319352917722591443834189422232263215433674529754650334021563172508193 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9595551724319665300688809826336425748146178920833698566994195665440253578781928491658338195592020200799126021814084957238182236313181503952390957743071059714217 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanH0) + ((q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanP6) / (13 : Rat))) = N3.frac (9595551724319665300688809826336425748146178920833698566994195665440253578781928491658338195592020200799126021814084957238182236313181503952390957743071059714217) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((34162806097 : Int) * 1099511627776 - (68325612193 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G018082P04AtanUp - q11EdgeS001G018082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9595551724319665300688809826336425748146178920833698566994195665440253578781928491658338195592020200799126021814084957238182236313181503952390957743071059714217 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9595551724460284464137793696399009795362212097076144170330539290930704304028253361633474537950339389211621017654979361350545997641506958016864498554692900692137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanH0) + ((q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G018082P04AtanUp - q11EdgeS001G018082P04AtanDown)) = N3.frac (9595551724460284464137793696399009795362212097076144170330539290930704304028253361633474537950339389211621017654979361350545997641506958016864498554692900692137) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G018082P04AtanSeries.lo = N3.frac (9595551724319660399300102623614011817462973338628229602762830564423179143653277999247162552476300383240420250881388887654099280948690304225576188310285577936727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b9747da846fc89f
  have hBridge52 : q11EdgeS001G018082P04AtanSeries.hi = N3.frac (9595551724460284464137793696399009795362212097076144170330539290930704304028253361633474537950339389211621017654979361350545997641506958016864498554692900692137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e904a7944ec6b5a
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9595551724319660399300102623614011817462973338628229602762830564423179143653277999247162552476300383240420250881388887654099280948690304225576188310285577936727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9595551724319660399300102623614011817462973338628229602762830564423179143653277999247162552476300383240420250881388887654099280948690304225576188310285577936727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanH0) - ((q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanP6) / (13 : Rat))) = q11EdgeS001G018082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9595551724460284464137793696399009795362212097076144170330539290930704304028253361633474537950339389211621017654979361350545997641506958016864498554692900692137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9595551724460284464137793696399009795362212097076144170330539290930704304028253361633474537950339389211621017654979361350545997641506958016864498554692900692137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanH0) + ((q11EdgeS001G018082P04AtanDown * q11EdgeS001G018082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G018082P04AtanUp - q11EdgeS001G018082P04AtanDown)) = q11EdgeS001G018082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cb6cb870b7838b32 : q11EdgeS001G018082P04AtanShifted.lo = N3.frac (9595551724319660399300102623614011817462973338628229602762830564423179143653277999247162552476300383240420250881388887654099280948690304225576188310285577936727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d877e171a85fa73c : q11EdgeS001G018082P04AtanShifted.hi = N3.frac (9595551724460284464137793696399009795362212097076144170330539290930704304028253361633474537950339389211621017654979361350545997641506958016864498554692900692137) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P04AtanShifted_exact : atanS q11EdgeS001G018082P04AtanReduced = q11EdgeS001G018082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G018082P04AtanReduced q11EdgeS001G018082P04AtanRatio q11EdgeS001G018082P04AtanIndex q11EdgeS001G018082P04AtanSeries q11EdgeS001G018082P04AtanShifted
    q11EdgeS001G018082P04AtanIndex_exact q11EdgeS001G018082P04AtanRatio_exact q11EdgeS001G018082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P04AtanSeries.lo = N3.frac (9595551724319660399300102623614011817462973338628229602762830564423179143653277999247162552476300383240420250881388887654099280948690304225576188310285577936727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b9747da846fc89f
  have hBridge5 : q11EdgeS001G018082P04AtanSeries.hi = N3.frac (9595551724460284464137793696399009795362212097076144170330539290930704304028253361633474537950339389211621017654979361350545997641506958016864498554692900692137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e904a7944ec6b5a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9595551724319660399300102623614011817462973338628229602762830564423179143653277999247162552476300383240420250881388887654099280948690304225576188310285577936727 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9595551724319660399300102623614011817462973338628229602762830564423179143653277999247162552476300383240420250881388887654099280948690304225576188310285577936727 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G018082P04AtanSeries.lo) = N3.frac (9595551724319660399300102623614011817462973338628229602762830564423179143653277999247162552476300383240420250881388887654099280948690304225576188310285577936727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9595551724460284464137793696399009795362212097076144170330539290930704304028253361633474537950339389211621017654979361350545997641506958016864498554692900692137 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9595551724460284464137793696399009795362212097076144170330539290930704304028253361633474537950339389211621017654979361350545997641506958016864498554692900692137 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G018082P04AtanSeries.hi) = N3.frac (9595551724460284464137793696399009795362212097076144170330539290930704304028253361633474537950339389211621017654979361350545997641506958016864498554692900692137) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G018082P04AtanShifted.lo = N3.frac (9595551724319660399300102623614011817462973338628229602762830564423179143653277999247162552476300383240420250881388887654099280948690304225576188310285577936727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb6cb870b7838b32
  have hBridge17 : q11EdgeS001G018082P04AtanShifted.hi = N3.frac (9595551724460284464137793696399009795362212097076144170330539290930704304028253361633474537950339389211621017654979361350545997641506958016864498554692900692137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d877e171a85fa73c
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (9595551724319660399300102623614011817462973338628229602762830564423179143653277999247162552476300383240420250881388887654099280948690304225576188310285577936727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9595551724319660399300102623614011817462973338628229602762830564423179143653277999247162552476300383240420250881388887654099280948690304225576188310285577936727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G018082P04AtanSeries.lo) = q11EdgeS001G018082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (9595551724460284464137793696399009795362212097076144170330539290930704304028253361633474537950339389211621017654979361350545997641506958016864498554692900692137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9595551724460284464137793696399009795362212097076144170330539290930704304028253361633474537950339389211621017654979361350545997641506958016864498554692900692137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G018082P04AtanSeries.hi) = q11EdgeS001G018082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G018082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e039b7bc6392a680 : q11EdgeS001G018082P04AtanPositive.lo = N3.frac (4449253971064789883123313175638711371009257456320546990457665502906798510487280346664881541523041370497003848596959470784997159970427197622664031019359369964787510527239749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c4940b33777146a4 : q11EdgeS001G018082P04AtanPositive.hi = N3.frac (4449253971067472074316145227855936565261798770678008308688246080933473031757849373205329615238526133606990201790387100728250247921312775624010499184147147165615175718144999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P04AtanPositive_exact : atanP q11EdgeS001G018082P04AtanMagnitude = q11EdgeS001G018082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G018082P04AtanMagnitude q11EdgeS001G018082P04AtanReduced q11EdgeS001G018082P04AtanShifted q11EdgeS001G018082P04AtanPositive
    q11EdgeS001G018082P04AtanReduced_exact q11EdgeS001G018082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P04AtanMagnitude = N3.frac (8272926313670076760171) (514094385850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt7 : (1 : Int) * 514094385850000000000 < (8272926313670076760171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7758831927820076760170 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G018082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G018082P04AtanShifted.lo = N3.frac (9595551724319660399300102623614011817462973338628229602762830564423179143653277999247162552476300383240420250881388887654099280948690304225576188310285577936727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb6cb870b7838b32
  have hBridge24 : q11EdgeS001G018082P04AtanShifted.hi = N3.frac (9595551724460284464137793696399009795362212097076144170330539290930704304028253361633474537950339389211621017654979361350545997641506958016864498554692900692137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d877e171a85fa73c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9595551724460284464137793696399009795362212097076144170330539290930704304028253361633474537950339389211621017654979361350545997641506958016864498554692900692137 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4449253971064789883123313175638711371009257456320546990457665502906798510487280346664881541523041370497003848596959470784997159970427197622664031019359369964787510527239749307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082P04AtanShifted.hi) = N3.frac (4449253971064789883123313175638711371009257456320546990457665502906798510487280346664881541523041370497003848596959470784997159970427197622664031019359369964787510527239749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9595551724319660399300102623614011817462973338628229602762830564423179143653277999247162552476300383240420250881388887654099280948690304225576188310285577936727 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4449253971067472074316145227855936565261798770678008308688246080933473031757849373205329615238526133606990201790387100728250247921312775624010499184147147165615175718144999749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082P04AtanShifted.lo) = N3.frac (4449253971067472074316145227855936565261798770678008308688246080933473031757849373205329615238526133606990201790387100728250247921312775624010499184147147165615175718144999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G018082P04AtanPositive.lo = N3.frac (4449253971064789883123313175638711371009257456320546990457665502906798510487280346664881541523041370497003848596959470784997159970427197622664031019359369964787510527239749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e039b7bc6392a680
  have hBridge46 : q11EdgeS001G018082P04AtanPositive.hi = N3.frac (4449253971067472074316145227855936565261798770678008308688246080933473031757849373205329615238526133606990201790387100728250247921312775624010499184147147165615175718144999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4940b33777146a4
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4449253971064789883123313175638711371009257456320546990457665502906798510487280346664881541523041370497003848596959470784997159970427197622664031019359369964787510527239749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4449253971064789883123313175638711371009257456320546990457665502906798510487280346664881541523041370497003848596959470784997159970427197622664031019359369964787510527239749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082P04AtanShifted.hi) = q11EdgeS001G018082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4449253971067472074316145227855936565261798770678008308688246080933473031757849373205329615238526133606990201790387100728250247921312775624010499184147147165615175718144999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4449253971067472074316145227855936565261798770678008308688246080933473031757849373205329615238526133606990201790387100728250247921312775624010499184147147165615175718144999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082P04AtanShifted.lo) = q11EdgeS001G018082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G018082P04AtanValue_exact : atanI q11EdgeS001G018082P04AtanArgument = q11EdgeS001G018082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G018082P04AtanArgument q11EdgeS001G018082P04AtanMagnitude q11EdgeS001G018082P04AtanPositive q11EdgeS001G018082P04AtanValue
    q11EdgeS001G018082P04AtanMagnitude_exact q11EdgeS001G018082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P04AtanArgument = N3.frac (8272926313670076760171) (514094385850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt7 : (0 : Int) * 514094385850000000000 ≤ (8272926313670076760171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8272926313670076760171 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G018082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082P04AtanPositive.lo = N3.frac (4449253971064789883123313175638711371009257456320546990457665502906798510487280346664881541523041370497003848596959470784997159970427197622664031019359369964787510527239749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e039b7bc6392a680
  have hBridge10 : q11EdgeS001G018082P04AtanPositive.hi = N3.frac (4449253971067472074316145227855936565261798770678008308688246080933473031757849373205329615238526133606990201790387100728250247921312775624010499184147147165615175718144999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4940b33777146a4
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1658870959524 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4449253971064789883123313175638711371009257456320546990457665502906798510487280346664881541523041370497003848596959470784997159970427197622664031019359369964787510527239749307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1753094727198582752319262960847808637241882505263520000242183021140358066183062337758750972689535238535841011675710180741874767819825497092561584516422580160112748749737951232 rfl
  have hInt13 : (4449253971064789883123313175638711371009257456320546990457665502906798510487280346664881541523041370497003848596959470784997159970427197622664031019359369964787510527239749307 : Int) * 1099511627776 < ((1658870959524 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1195902871455051458375619637024175438990090314016677068603314172377448870997908968735587053486871816641392802054808687230329058602362653509182085988846258239887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G018082P04AtanPositive.lo) = N3.frac (1658870959524) 1099511627776 := root129_rdn_cert (1658870959524 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1658870959526 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4449253971067472074316145227855936565261798770678008308688246080933473031757849373205329615238526133606990201790387100728250247921312775624010499184147147165615175718144999749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1753197532982169378372283641545324734872723224643718379036566657971437222257898466580705130499979504210276381705152554386365150380709278105190229682000750265878453218101428223 rfl
  have hInt17 : (4449253971067472074316145227855936565261798770678008308688246080933473031757849373205329615238526133606990201790387100728250247921312775624010499184147147165615175718144999749 : Int) * 1099511627776 ≤ (1658870959526 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1195800065671464832322598956326659341359249594636478689808930535546369714923072839913632895676427550966957432025366313585838676041478872496553440823268088134121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G018082P04AtanPositive.hi) = N3.frac (1658870959526) 1099511627776 := root129_rup_cert (1658870959526 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G018082P04AtanValue.lo = N3.frac (414717739881) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G018082P04AtanValue.hi = N3.frac (829435479763) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1658870959524 : Int) * 274877906944 = (414717739881 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G018082P04AtanPositive.lo) = q11EdgeS001G018082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1658870959526 : Int) * 549755813888 = (829435479763 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G018082P04AtanPositive.hi) = q11EdgeS001G018082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G018082P04 : EV := ⟨⟨((-731279371135 : Rat) / 1099511627776), ((-365639684903 : Rat) / 549755813888)⟩, ⟨((553564044077 : Rat) / 1099511627776), ((1107128089763 : Rat) / 2199023255552)⟩, ⟨((414717739881 : Rat) / 274877906944), ((829435479763 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G018082P04AtU_exact : edge q11EdgeS001G018082P04U q11EdgeS001G018082Y = q11EdgeS001G018082P04 := by
  refine q11Edge082_exact q11EdgeS001G018082P04U q11EdgeS001G018082Y q11EdgeS001G018082P04LogArgument q11EdgeS001G018082P04AtanArgument q11EdgeS001G018082P04LogValue q11EdgeS001G018082P04AtanValue q11EdgeS001G018082P04
    q11EdgeS001G018082P04LogArgument_exact q11EdgeS001G018082P04AtanArgument_exact q11EdgeS001G018082P04LogValue_exact q11EdgeS001G018082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P04U = N3.frac (8272926313670076760171) (5010079633781296645000) := rfl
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
  have hInt18 : (0 : Int) * 5010079633781296645000 ≤ (8272926313670076760171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8272926313670076760171 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G018082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002015926756259329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002015926756259328 rfl
  have hInt22 : (0 : Int) * 1002015926756259329 ≤ (102818877170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102818877170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G018082P04LogValue.lo = N3.frac (553564044077) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G018082P04LogValue.hi = N3.frac (1107128089763) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (553564044077 : Int) * (1099511627776 : Int) = (553564044077 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P04LogValue.lo) = N3.frac (553564044077) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1107128089763 : Int) * (2199023255552 : Int) = (1107128089763 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P04LogValue.hi) = N3.frac (1107128089763) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G018082P04AtanValue.lo = N3.frac (414717739881) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G018082P04AtanValue.hi = N3.frac (829435479763) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((553564044077 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-545947583699 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P04LogValue.lo) - (1 : Rat)) = N3.frac (-545947583699) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5508640813426259432127877611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8272926313670076760171 : Int) * (-545947583699 : Int) * (5508640813426259432127877611520000 : Int) = (-4516584131068053759895211772052529 : Int) * 5010079633781296645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P04LogValue.lo) - (1 : Rat))) = N3.frac (-4516584131068053759895211772052529) (5508640813426259432127877611520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2151812817744632590674952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (102818877170000000 : Int) * (414717739881 : Int) * (2151812817744632590674952192 : Int) = (333131346539410542318515625 : Int) * 1002015926756259329 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G018082Y * q11EdgeS001G018082P04AtanValue.lo) = N3.frac (333131346539410542318515625) (2151812817744632590674952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5508640813426259432127877611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2151812817744632590674952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5508640813426259432127877611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4516584131068053759895211772052529 : Int) * 2151812817744632590674952192 + (333131346539410542318515625 : Int) * 5508640813426259432127877611520000) * (5508640813426259432127877611520000 : Int) = (-3663767883927162771559811772052529 : Int) * 5508640813426259432127877611520000 * 2151812817744632590674952192 := rfl
  have hBridge57 : ((q11EdgeS001G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P04AtanValue.lo)) = N3.frac (-3663767883927162771559811772052529) (5508640813426259432127877611520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1107128089763 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1091895165789 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1091895165789) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8272926313670076760171 : Int) * (-1091895165789 : Int) * (11017281626852518864255755223040000 : Int) = (-9033168248824969081095270036989919 : Int) * 5010079633781296645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P04LogValue.hi) - (1 : Rat))) = N3.frac (-9033168248824969081095270036989919) (11017281626852518864255755223040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4303625635489265181349904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (102818877170000000 : Int) * (829435479763 : Int) * (4303625635489265181349904384 : Int) = (666262693079624357114921875 : Int) * 1002015926756259329 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G018082Y * q11EdgeS001G018082P04AtanValue.hi) = N3.frac (666262693079624357114921875) (4303625635489265181349904384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4303625635489265181349904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9033168248824969081095270036989919 : Int) * 4303625635489265181349904384 + (666262693079624357114921875 : Int) * 11017281626852518864255755223040000) * (11017281626852518864255755223040000 : Int) = (-7327535754541130726881070036989919 : Int) * 11017281626852518864255755223040000 * 4303625635489265181349904384 := rfl
  have hBridge77 : ((q11EdgeS001G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P04AtanValue.hi)) = N3.frac (-7327535754541130726881070036989919) (11017281626852518864255755223040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5508640813426259432127877611520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-731279371135 : Int) * 5508640813426259432127877611520000 ≤ (-3663767883927162771559811772052529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 764095842800274620948206107754496 rfl
  have hInt80 : (-3663767883927162771559811772052529 : Int) * 1099511627776 < ((-731279371135 : Int)+1) * 5508640813426259432127877611520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4744544970625984811179671503765503 rfl
  have hBridge81 : (rdn ((q11EdgeS001G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P04AtanValue.lo))) = N3.frac (-731279371135) 1099511627776 := root129_rdn_cert (-731279371135 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11017281626852518864255755223040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-731279369806 : Int)-1) * 11017281626852518864255755223040000 < (-7327535754541130726881070036989919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8590694526912661646093555760889855 rfl
  have hInt84 : (-7327535754541130726881070036989919 : Int) * 1099511627776 ≤ (-731279369806 : Int) * 11017281626852518864255755223040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2426587099939857218162199462150144 rfl
  have hBridge85 : (rup ((q11EdgeS001G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P04AtanValue.hi))) = N3.frac (-731279369806) 1099511627776 := root129_rup_cert (-731279369806 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G018082P04.g.lo = N3.frac (-731279371135) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-731279371135 : Int) * 1099511627776 = (-731279371135 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P04AtanValue.lo))) = q11EdgeS001G018082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G018082P04.g.hi = N3.frac (-365639684903) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-731279369806 : Int) * 549755813888 = (-365639684903 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P04AtanValue.hi))) = q11EdgeS001G018082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G018082P04.l.lo = N3.frac (553564044077) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (553564044077 : Int) * 1099511627776 = (553564044077 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P04LogValue.lo) = q11EdgeS001G018082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G018082P04.l.hi = N3.frac (1107128089763) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1107128089763 : Int) * 2199023255552 = (1107128089763 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P04LogValue.hi) = q11EdgeS001G018082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G018082P04.a.lo = N3.frac (414717739881) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (414717739881 : Int) * 274877906944 = (414717739881 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G018082P04AtanValue.lo = q11EdgeS001G018082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G018082P04.a.hi = N3.frac (829435479763) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (829435479763 : Int) * 549755813888 = (829435479763 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G018082P04AtanValue.hi = q11EdgeS001G018082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G018082P04_exact : edge (q11EdgeS001G018082X - pinnedEdge 4) q11EdgeS001G018082Y = q11EdgeS001G018082P04 := by
  rw [q11EdgeS001G018082P04U_exact]
  exact q11EdgeS001G018082P04AtU_exact

end Li2Lean.P0.Q11Data
end
