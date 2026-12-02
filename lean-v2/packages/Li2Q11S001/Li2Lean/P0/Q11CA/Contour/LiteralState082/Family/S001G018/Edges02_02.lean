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
def q11EdgeS001G018082P02U : Rat := ((9525446222115400921421 : Rat) / 5010079633781296645000)
def q11EdgeS001G018082P02LogArgument : Rat := ((90998418767975052506165784015588815816659241 : Rat) / 25100897936830131506501887017488256025000000)
def q11EdgeS001G018082P02AtanArgument : Rat := ((9525446222115400921421 : Rat) / 514094385850000000000)
theorem q11EdgeS001G018082P02U_exact : q11EdgeS001G018082X - pinnedEdge 2 = q11EdgeS001G018082P02U := by
  have hBridge1 : q11EdgeS001G018082X = N3.frac (12030486039006049243921) (5010079633781296645000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030486039006049243921 : Int) * 32 - (16 : Int) * 5010079633781296645000) * (5010079633781296645000 : Int) = (9525446222115400921421 : Int) * 5010079633781296645000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G018082X - pinnedEdge 2) = N3.frac (9525446222115400921421) (5010079633781296645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G018082P02U = N3.frac (9525446222115400921421) (5010079633781296645000) := rfl
  have hInt9 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9525446222115400921421 : Int) * 5010079633781296645000 = (9525446222115400921421 : Int) * 5010079633781296645000 := rfl
  have hBridge12 : (q11EdgeS001G018082X - pinnedEdge 2) = q11EdgeS001G018082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G018082P02LogArgument_exact : q11EdgeS001G018082P02U ^ 2 + q11EdgeS001G018082Y ^ 2 = q11EdgeS001G018082P02LogArgument := by
  have hBridge1 : q11EdgeS001G018082P02U = N3.frac (9525446222115400921421) (5010079633781296645000) := rfl
  have hInt2 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9525446222115400921421 : Int) * (9525446222115400921421 : Int) * (25100897936830131506501887017488256025000000 : Int) = (90734125730412563825943284015588815816659241 : Int) * 5010079633781296645000 * 5010079633781296645000 := rfl
  have hBridge6 : (q11EdgeS001G018082P02U * q11EdgeS001G018082P02U) = N3.frac (90734125730412563825943284015588815816659241) (25100897936830131506501887017488256025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P02U ^ 2) = (q11EdgeS001G018082P02U * q11EdgeS001G018082P02U) := pow_two q11EdgeS001G018082P02U
  have hBridge8 : (q11EdgeS001G018082P02U ^ 2) = N3.frac (90734125730412563825943284015588815816659241) (25100897936830131506501887017488256025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((90734125730412563825943284015588815816659241 : Int) * 1004035917473205260260075480699530241 + (10571721502499547208900000000000000 : Int) * 25100897936830131506501887017488256025000000) * (25100897936830131506501887017488256025000000 : Int) = (90998418767975052506165784015588815816659241 : Int) * 25100897936830131506501887017488256025000000 * 1004035917473205260260075480699530241 := rfl
  have hBridge21 : ((q11EdgeS001G018082P02U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = N3.frac (90998418767975052506165784015588815816659241) (25100897936830131506501887017488256025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G018082P02LogArgument = N3.frac (90998418767975052506165784015588815816659241) (25100897936830131506501887017488256025000000) := rfl
  have hInt23 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90998418767975052506165784015588815816659241 : Int) * 25100897936830131506501887017488256025000000 = (90998418767975052506165784015588815816659241 : Int) * 25100897936830131506501887017488256025000000 := rfl
  have hBridge26 : ((q11EdgeS001G018082P02U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = q11EdgeS001G018082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G018082P02AtanArgument_exact : q11EdgeS001G018082P02U / q11EdgeS001G018082Y = q11EdgeS001G018082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G018082P02U = N3.frac (9525446222115400921421) (5010079633781296645000) := rfl
  have hBridge2 : q11EdgeS001G018082Y = N3.frac (102818877170000000) (1002015926756259329) := rfl
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102818877170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9525446222115400921421 : Int) * 1002015926756259329 * (514094385850000000000 : Int) = (9525446222115400921421 : Int) * 5010079633781296645000 * (102818877170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G018082P02U / q11EdgeS001G018082Y) = N3.frac (9525446222115400921421) (514094385850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G018082P02AtanArgument = N3.frac (9525446222115400921421) (514094385850000000000) := rfl
  have hInt10 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9525446222115400921421 : Int) * 514094385850000000000 = (9525446222115400921421 : Int) * 514094385850000000000 := rfl
  have hBridge13 : (q11EdgeS001G018082P02U / q11EdgeS001G018082Y) = q11EdgeS001G018082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G018082P02LogK : Int := 2
def q11EdgeS001G018082P02LogDown : Rat := ((498258168873 : Rat) / 549755813888)
def q11EdgeS001G018082P02LogUp : Rat := ((996516337747 : Rat) / 1099511627776)
def q11EdgeS001G018082P02LogY : Rat := ((-51497645015 : Rat) / 1048013982761)
theorem q11EdgeS001G018082P02LogK_exact : logRed q11EdgeS001G018082P02LogArgument = q11EdgeS001G018082P02LogK := by
  have hBridge1 : q11EdgeS001G018082P02LogArgument = N3.frac (90998418767975052506165784015588815816659241) (25100897936830131506501887017488256025000000) := rfl
  have hInt2 : (25100897936830131506501887017488256025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (31954638317449693915601409259207257054361 : Int) * 90998418767975052506165784015588815816659241 + (-115845320215571674932417186210713781466294 : Int) * 25100897936830131506501887017488256025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G018082P02LogArgument.num = (90998418767975052506165784015588815816659241 : Int) ∧ q11EdgeS001G018082P02LogArgument.den = (25100897936830131506501887017488256025000000 : Nat) := N3.canonical hInt2 (31954638317449693915601409259207257054361) (-115845320215571674932417186210713781466294) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 90998418767975052506165784015588815816659241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (90998418767975052506165784015588815816659241 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 90998418767975052506165784015588815816659241 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (90998418767975052506165784015588815816659241 : Int) * 1 * (100403591747320526026007548069953024100000000 : Int) = (90998418767975052506165784015588815816659241 : Int) * 25100897936830131506501887017488256025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G018082P02LogArgument / pow2z (2 : Int)) = N3.frac (90998418767975052506165784015588815816659241) (100403591747320526026007548069953024100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100403591747320526026007548069953024100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100403591747320526026007548069953024099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (90998418767975052506165784015588815816659241 : Int) * 3 ≤ (4 : Int) * 100403591747320526026007548069953024100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128619110685356946585532840233045648950022277 rfl
  have hBridge42 : (q11EdgeS001G018082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100403591747320526026007548069953024100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100403591747320526026007548069953024099999999 rfl
  have hInt45 : (2 : Int) * 100403591747320526026007548069953024100000000 ≤ (90998418767975052506165784015588815816659241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72188072809284105466482255906860399249977723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G018082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G018082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G018082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 90998418767975052506165784015588815816659241 : Int) - (Nat.log2 25100897936830131506501887017488256025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G018082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G018082P02LogDown_exact : rdn (q11EdgeS001G018082P02LogArgument / pow2z q11EdgeS001G018082P02LogK) = q11EdgeS001G018082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G018082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G018082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P02LogArgument = N3.frac (90998418767975052506165784015588815816659241) (25100897936830131506501887017488256025000000) := rfl
  have hInt10 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100403591747320526026007548069953024100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90998418767975052506165784015588815816659241 : Int) * 1 * (100403591747320526026007548069953024100000000 : Int) = (90998418767975052506165784015588815816659241 : Int) * 25100897936830131506501887017488256025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P02LogArgument / pow2z q11EdgeS001G018082P02LogK) = N3.frac (90998418767975052506165784015588815816659241) (100403591747320526026007548069953024100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100403591747320526026007548069953024100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (996516337746 : Int) * 100403591747320526026007548069953024100000000 ≤ (90998418767975052506165784015588815816659241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33998836562088507072662439285579171622678016 rfl
  have hInt18 : (90998418767975052506165784015588815816659241 : Int) * 1099511627776 < ((996516337746 : Int)+1) * 100403591747320526026007548069953024100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66404755185232018953345108784373852477321983 rfl
  have hBridge19 : (rdn (q11EdgeS001G018082P02LogArgument / pow2z q11EdgeS001G018082P02LogK)) = N3.frac (996516337746) 1099511627776 := root129_rdn_cert (996516337746 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082P02LogDown = N3.frac (498258168873) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (996516337746 : Int) * 549755813888 = (498258168873 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G018082P02LogArgument / pow2z q11EdgeS001G018082P02LogK)) = q11EdgeS001G018082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082P02LogUp_exact : rup (q11EdgeS001G018082P02LogArgument / pow2z q11EdgeS001G018082P02LogK) = q11EdgeS001G018082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G018082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G018082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P02LogArgument = N3.frac (90998418767975052506165784015588815816659241) (25100897936830131506501887017488256025000000) := rfl
  have hInt10 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100403591747320526026007548069953024100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90998418767975052506165784015588815816659241 : Int) * 1 * (100403591747320526026007548069953024100000000 : Int) = (90998418767975052506165784015588815816659241 : Int) * 25100897936830131506501887017488256025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P02LogArgument / pow2z q11EdgeS001G018082P02LogK) = N3.frac (90998418767975052506165784015588815816659241) (100403591747320526026007548069953024100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100403591747320526026007548069953024100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((996516337747 : Int)-1) * 100403591747320526026007548069953024100000000 < (90998418767975052506165784015588815816659241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33998836562088507072662439285579171622678015 rfl
  have hInt18 : (90998418767975052506165784015588815816659241 : Int) * 1099511627776 ≤ (996516337747 : Int) * 100403591747320526026007548069953024100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66404755185232018953345108784373852477321984 rfl
  have hBridge19 : (rup (q11EdgeS001G018082P02LogArgument / pow2z q11EdgeS001G018082P02LogK)) = N3.frac (996516337747) 1099511627776 := root129_rup_cert (996516337747 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082P02LogUp = N3.frac (996516337747) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (996516337747 : Int) * 1099511627776 = (996516337747 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G018082P02LogArgument / pow2z q11EdgeS001G018082P02LogK)) = q11EdgeS001G018082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082P02LogY_exact : logCoordinate q11EdgeS001G018082P02LogDown = q11EdgeS001G018082P02LogY := by
  have hBridge1 : q11EdgeS001G018082P02LogDown = N3.frac (498258168873) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((498258168873 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-51497645015 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G018082P02LogDown - (1 : Rat)) = N3.frac (-51497645015) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((498258168873 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1048013982761 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G018082P02LogDown + (1 : Rat)) = N3.frac (1048013982761) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-51497645015 : Int) * 549755813888 * (1048013982761 : Int) = (-51497645015 : Int) * 549755813888 * (1048013982761 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G018082P02LogDown - (1 : Rat)) / (q11EdgeS001G018082P02LogDown + (1 : Rat))) = N3.frac (-51497645015) (1048013982761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G018082P02LogDown = ((q11EdgeS001G018082P02LogDown - (1 : Rat)) / (q11EdgeS001G018082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G018082P02LogDown = N3.frac (-51497645015) (1048013982761) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G018082P02LogY = N3.frac (-51497645015) (1048013982761) := rfl
  have hInt23 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-51497645015 : Int) * 1048013982761 = (-51497645015 : Int) * 1048013982761 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G018082P02LogDown = q11EdgeS001G018082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G018082P02LogH0 : Rat := ((1108546505906297381891016405940772379517582363265511046875655146562147514856291542488259702360031459909333229956925210769468 : Rat) / 1107653708032531134926085381101267837901415575103935207335104306413965148445117279235473462228349769870034412894196577943493)
def q11EdgeS001G018082P02LogH1 : Rat := ((336649837250203009698258842219379077390561764754211050471815220213167025548455968468615008063617671 : Rat) / 1008485948574571074873798603063729821313758319934966630866514103259019130839243631817455972530540533)
def q11EdgeS001G018082P02LogH2 : Rat := ((919783225849484154391830600211745395341325050071683881119167954327498807648 : Rat) / 4590983179566453615634546744254543359155923867974876171501708232077223143865)
def q11EdgeS001G018082P02LogH3 : Rat := ((119651997276636369001120752379564563717619038974159 : Rat) / 835990886530575615991842252953725331342228707344213)
def q11EdgeS001G018082P02LogH4 : Rat := ((12105534455667128246166356 : Rat) / 108734997498194786913128979)
def q11EdgeS001G018082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082P02LogP1 : Rat := ((2652007442090954350225 : Rat) / 1098333308062573605183121)
def q11EdgeS001G018082P02LogP2 : Rat := ((7033143472905806591366221442724851957550625 : Rat) / 1206336055599676213552441923454149107275943300641)
def q11EdgeS001G018082P02LogP3 : Rat := ((18651948831439619439933219744673520916109026555009586379417640625 : Rat) / 1324959070581949095421225611617472830925230553528102791198184193961680561)
def q11EdgeS001G018082P02LogP4 : Rat := ((49465107110477550214744309383375921749132716606948688705125585711367473066949437890625 : Rat) / 1455246679039785100827992212213174345330098585764742613082992933995698601499630060342649311010881)
def q11EdgeS001G018082P02LogP5 : Rat := ((131181832180812646019474119481095253436790948866907723054408481552245896845684446432658856077520791494140625 : Rat) / 1598345899036841464539805744734874224965967640842619346803902318057669766876071110007898213893722611645071302877628539601)
def q11EdgeS001G018082P02LogP6 : Rat := ((347895195210641785158687850721425991658852705940955767930917055939923806010032902460083244085463373425813932713808517441650390625 : Rat) / 1755516538717382364851961438919318747746572043646926515110790150832155263339386399896190654362842703934678125492535143365332523735974047405274721)
theorem q11EdgeS001G018082P02LogH6_exact : hsum (q11EdgeS001G018082P02LogY ^ 2) 6 0 = q11EdgeS001G018082P02LogH6 := by
  have hBridge1 : q11EdgeS001G018082P02LogY = N3.frac (-51497645015) (1048013982761) := rfl
  have hInt2 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51497645015 : Int) * (-51497645015 : Int) * (1098333308062573605183121 : Int) = (2652007442090954350225 : Int) * 1048013982761 * 1048013982761 := rfl
  have hBridge6 : (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogY) = N3.frac (2652007442090954350225) (1098333308062573605183121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P02LogY ^ 2) = (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogY) := pow_two q11EdgeS001G018082P02LogY
  have hBridge8 : (q11EdgeS001G018082P02LogY ^ 2) = N3.frac (2652007442090954350225) (1098333308062573605183121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G018082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G018082P02LogH5_exact : hsum (q11EdgeS001G018082P02LogY ^ 2) 5 1 = q11EdgeS001G018082P02LogH5 := by
  have hBridge1 : q11EdgeS001G018082P02LogY = N3.frac (-51497645015) (1048013982761) := rfl
  have hInt2 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51497645015 : Int) * (-51497645015 : Int) * (1098333308062573605183121 : Int) = (2652007442090954350225 : Int) * 1048013982761 * 1048013982761 := rfl
  have hBridge6 : (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogY) = N3.frac (2652007442090954350225) (1098333308062573605183121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P02LogY ^ 2) = (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogY) := pow_two q11EdgeS001G018082P02LogY
  have hBridge8 : (q11EdgeS001G018082P02LogY ^ 2) = N3.frac (2652007442090954350225) (1098333308062573605183121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2652007442090954350225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1098333308062573605183121 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G018082P02LogY ^ 2) * q11EdgeS001G018082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082P02LogY ^ 2) * q11EdgeS001G018082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082P02LogY ^ 2) * q11EdgeS001G018082P02LogH6)) = q11EdgeS001G018082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P02LogY ^ 2) 5 0 q11EdgeS001G018082P02LogH6 q11EdgeS001G018082P02LogH5 q11EdgeS001G018082P02LogH6_exact hBridge32
theorem q11EdgeS001G018082P02LogH4_exact : hsum (q11EdgeS001G018082P02LogY ^ 2) 4 2 = q11EdgeS001G018082P02LogH4 := by
  have hBridge1 : q11EdgeS001G018082P02LogY = N3.frac (-51497645015) (1048013982761) := rfl
  have hInt2 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51497645015 : Int) * (-51497645015 : Int) * (1098333308062573605183121 : Int) = (2652007442090954350225 : Int) * 1048013982761 * 1048013982761 := rfl
  have hBridge6 : (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogY) = N3.frac (2652007442090954350225) (1098333308062573605183121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P02LogY ^ 2) = (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogY) := pow_two q11EdgeS001G018082P02LogY
  have hBridge8 : (q11EdgeS001G018082P02LogY ^ 2) = N3.frac (2652007442090954350225) (1098333308062573605183121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P02LogH4 = N3.frac (12105534455667128246166356) (108734997498194786913128979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12081666388688309657014331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2652007442090954350225 : Int) * (1 : Int) * (12081666388688309657014331 : Int) = (2652007442090954350225 : Int) * 1098333308062573605183121 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G018082P02LogY ^ 2) * q11EdgeS001G018082P02LogH5) = N3.frac (2652007442090954350225) (12081666388688309657014331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12081666388688309657014331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108734997498194786913128979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12081666388688309657014331 + (2652007442090954350225 : Int) * 9) * (108734997498194786913128979 : Int) = (12105534455667128246166356 : Int) * 9 * 12081666388688309657014331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082P02LogY ^ 2) * q11EdgeS001G018082P02LogH5)) = N3.frac (12105534455667128246166356) (108734997498194786913128979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108734997498194786913128979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108734997498194786913128979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12105534455667128246166356 : Int) * 108734997498194786913128979 = (12105534455667128246166356 : Int) * 108734997498194786913128979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082P02LogY ^ 2) * q11EdgeS001G018082P02LogH5)) = q11EdgeS001G018082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P02LogY ^ 2) 4 1 q11EdgeS001G018082P02LogH5 q11EdgeS001G018082P02LogH4 q11EdgeS001G018082P02LogH5_exact hBridge32
theorem q11EdgeS001G018082P02LogH3_exact : hsum (q11EdgeS001G018082P02LogY ^ 2) 3 3 = q11EdgeS001G018082P02LogH3 := by
  have hBridge1 : q11EdgeS001G018082P02LogY = N3.frac (-51497645015) (1048013982761) := rfl
  have hInt2 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51497645015 : Int) * (-51497645015 : Int) * (1098333308062573605183121 : Int) = (2652007442090954350225 : Int) * 1048013982761 * 1048013982761 := rfl
  have hBridge6 : (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogY) = N3.frac (2652007442090954350225) (1098333308062573605183121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P02LogY ^ 2) = (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogY) := pow_two q11EdgeS001G018082P02LogY
  have hBridge8 : (q11EdgeS001G018082P02LogY ^ 2) = N3.frac (2652007442090954350225) (1098333308062573605183121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P02LogH3 = N3.frac (119651997276636369001120752379564563717619038974159) (835990886530575615991842252953725331342228707344213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P02LogH4 = N3.frac (12105534455667128246166356) (108734997498194786913128979) := rfl
  have hInt19 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108734997498194786913128979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119427269504367945141691750421960761620318386763459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2652007442090954350225 : Int) * (12105534455667128246166356 : Int) * (119427269504367945141691750421960761620318386763459 : Int) = (32103967466917694204143136800543156757236030100 : Int) * 1098333308062573605183121 * 108734997498194786913128979 := rfl
  have hBridge23 : ((q11EdgeS001G018082P02LogY ^ 2) * q11EdgeS001G018082P02LogH4) = N3.frac (32103967466917694204143136800543156757236030100) (119427269504367945141691750421960761620318386763459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119427269504367945141691750421960761620318386763459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (835990886530575615991842252953725331342228707344213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 119427269504367945141691750421960761620318386763459 + (32103967466917694204143136800543156757236030100 : Int) * 7) * (835990886530575615991842252953725331342228707344213 : Int) = (119651997276636369001120752379564563717619038974159 : Int) * 7 * 119427269504367945141691750421960761620318386763459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082P02LogY ^ 2) * q11EdgeS001G018082P02LogH4)) = N3.frac (119651997276636369001120752379564563717619038974159) (835990886530575615991842252953725331342228707344213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (835990886530575615991842252953725331342228707344213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (835990886530575615991842252953725331342228707344213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119651997276636369001120752379564563717619038974159 : Int) * 835990886530575615991842252953725331342228707344213 = (119651997276636369001120752379564563717619038974159 : Int) * 835990886530575615991842252953725331342228707344213 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082P02LogY ^ 2) * q11EdgeS001G018082P02LogH4)) = q11EdgeS001G018082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P02LogY ^ 2) 3 2 q11EdgeS001G018082P02LogH4 q11EdgeS001G018082P02LogH3 q11EdgeS001G018082P02LogH4_exact hBridge32
theorem q11EdgeS001G018082P02LogH2_exact : hsum (q11EdgeS001G018082P02LogY ^ 2) 2 4 = q11EdgeS001G018082P02LogH2 := by
  have hBridge1 : q11EdgeS001G018082P02LogY = N3.frac (-51497645015) (1048013982761) := rfl
  have hInt2 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51497645015 : Int) * (-51497645015 : Int) * (1098333308062573605183121 : Int) = (2652007442090954350225 : Int) * 1048013982761 * 1048013982761 := rfl
  have hBridge6 : (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogY) = N3.frac (2652007442090954350225) (1098333308062573605183121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P02LogY ^ 2) = (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogY) := pow_two q11EdgeS001G018082P02LogY
  have hBridge8 : (q11EdgeS001G018082P02LogY ^ 2) = N3.frac (2652007442090954350225) (1098333308062573605183121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P02LogH2 = N3.frac (919783225849484154391830600211745395341325050071683881119167954327498807648) (4590983179566453615634546744254543359155923867974876171501708232077223143865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P02LogH3 = N3.frac (119651997276636369001120752379564563717619038974159) (835990886530575615991842252953725331342228707344213) := rfl
  have hInt19 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (835990886530575615991842252953725331342228707344213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (918196635913290723126909348850908671831184773594975234300341646415444628773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2652007442090954350225 : Int) * (119651997276636369001120752379564563717619038974159 : Int) * (918196635913290723126909348850908671831184773594975234300341646415444628773 : Int) = (317317987238686252984250272167344702028055295341729363765261582410835775 : Int) * 1098333308062573605183121 * 835990886530575615991842252953725331342228707344213 := rfl
  have hBridge23 : ((q11EdgeS001G018082P02LogY ^ 2) * q11EdgeS001G018082P02LogH3) = N3.frac (317317987238686252984250272167344702028055295341729363765261582410835775) (918196635913290723126909348850908671831184773594975234300341646415444628773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (918196635913290723126909348850908671831184773594975234300341646415444628773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4590983179566453615634546744254543359155923867974876171501708232077223143865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 918196635913290723126909348850908671831184773594975234300341646415444628773 + (317317987238686252984250272167344702028055295341729363765261582410835775 : Int) * 5) * (4590983179566453615634546744254543359155923867974876171501708232077223143865 : Int) = (919783225849484154391830600211745395341325050071683881119167954327498807648 : Int) * 5 * 918196635913290723126909348850908671831184773594975234300341646415444628773 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082P02LogY ^ 2) * q11EdgeS001G018082P02LogH3)) = N3.frac (919783225849484154391830600211745395341325050071683881119167954327498807648) (4590983179566453615634546744254543359155923867974876171501708232077223143865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4590983179566453615634546744254543359155923867974876171501708232077223143865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4590983179566453615634546744254543359155923867974876171501708232077223143865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (919783225849484154391830600211745395341325050071683881119167954327498807648 : Int) * 4590983179566453615634546744254543359155923867974876171501708232077223143865 = (919783225849484154391830600211745395341325050071683881119167954327498807648 : Int) * 4590983179566453615634546744254543359155923867974876171501708232077223143865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082P02LogY ^ 2) * q11EdgeS001G018082P02LogH3)) = q11EdgeS001G018082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P02LogY ^ 2) 2 3 q11EdgeS001G018082P02LogH3 q11EdgeS001G018082P02LogH2 q11EdgeS001G018082P02LogH3_exact hBridge32
theorem q11EdgeS001G018082P02LogH1_exact : hsum (q11EdgeS001G018082P02LogY ^ 2) 1 5 = q11EdgeS001G018082P02LogH1 := by
  have hBridge1 : q11EdgeS001G018082P02LogY = N3.frac (-51497645015) (1048013982761) := rfl
  have hInt2 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51497645015 : Int) * (-51497645015 : Int) * (1098333308062573605183121 : Int) = (2652007442090954350225 : Int) * 1048013982761 * 1048013982761 := rfl
  have hBridge6 : (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogY) = N3.frac (2652007442090954350225) (1098333308062573605183121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P02LogY ^ 2) = (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogY) := pow_two q11EdgeS001G018082P02LogY
  have hBridge8 : (q11EdgeS001G018082P02LogY ^ 2) = N3.frac (2652007442090954350225) (1098333308062573605183121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P02LogH1 = N3.frac (336649837250203009698258842219379077390561764754211050471815220213167025548455968468615008063617671) (1008485948574571074873798603063729821313758319934966630866514103259019130839243631817455972530540533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P02LogH2 = N3.frac (919783225849484154391830600211745395341325050071683881119167954327498807648) (4590983179566453615634546744254543359155923867974876171501708232077223143865) := rfl
  have hInt19 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4590983179566453615634546744254543359155923867974876171501708232077223143865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1008485948574571074873798603063729821313758319934966630866514103259019130839243631817455972530540533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2652007442090954350225 : Int) * (919783225849484154391830600211745395341325050071683881119167954327498807648 : Int) * (1008485948574571074873798603063729821313758319934966630866514103259019130839243631817455972530540533 : Int) = (487854392012651406992641198135803619308991442555506849643852460160648602041424529463017220104160 : Int) * 1098333308062573605183121 * 4590983179566453615634546744254543359155923867974876171501708232077223143865 := rfl
  have hBridge23 : ((q11EdgeS001G018082P02LogY ^ 2) * q11EdgeS001G018082P02LogH2) = N3.frac (487854392012651406992641198135803619308991442555506849643852460160648602041424529463017220104160) (1008485948574571074873798603063729821313758319934966630866514103259019130839243631817455972530540533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1008485948574571074873798603063729821313758319934966630866514103259019130839243631817455972530540533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1008485948574571074873798603063729821313758319934966630866514103259019130839243631817455972530540533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1008485948574571074873798603063729821313758319934966630866514103259019130839243631817455972530540533 + (487854392012651406992641198135803619308991442555506849643852460160648602041424529463017220104160 : Int) * 3) * (1008485948574571074873798603063729821313758319934966630866514103259019130839243631817455972530540533 : Int) = (336649837250203009698258842219379077390561764754211050471815220213167025548455968468615008063617671 : Int) * 3 * 1008485948574571074873798603063729821313758319934966630866514103259019130839243631817455972530540533 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082P02LogY ^ 2) * q11EdgeS001G018082P02LogH2)) = N3.frac (336649837250203009698258842219379077390561764754211050471815220213167025548455968468615008063617671) (1008485948574571074873798603063729821313758319934966630866514103259019130839243631817455972530540533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1008485948574571074873798603063729821313758319934966630866514103259019130839243631817455972530540533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1008485948574571074873798603063729821313758319934966630866514103259019130839243631817455972530540533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (336649837250203009698258842219379077390561764754211050471815220213167025548455968468615008063617671 : Int) * 1008485948574571074873798603063729821313758319934966630866514103259019130839243631817455972530540533 = (336649837250203009698258842219379077390561764754211050471815220213167025548455968468615008063617671 : Int) * 1008485948574571074873798603063729821313758319934966630866514103259019130839243631817455972530540533 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082P02LogY ^ 2) * q11EdgeS001G018082P02LogH2)) = q11EdgeS001G018082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P02LogY ^ 2) 1 4 q11EdgeS001G018082P02LogH2 q11EdgeS001G018082P02LogH1 q11EdgeS001G018082P02LogH2_exact hBridge32
theorem q11EdgeS001G018082P02LogH0_exact : hsum (q11EdgeS001G018082P02LogY ^ 2) 0 6 = q11EdgeS001G018082P02LogH0 := by
  have hBridge1 : q11EdgeS001G018082P02LogY = N3.frac (-51497645015) (1048013982761) := rfl
  have hInt2 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51497645015 : Int) * (-51497645015 : Int) * (1098333308062573605183121 : Int) = (2652007442090954350225 : Int) * 1048013982761 * 1048013982761 := rfl
  have hBridge6 : (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogY) = N3.frac (2652007442090954350225) (1098333308062573605183121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P02LogY ^ 2) = (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogY) := pow_two q11EdgeS001G018082P02LogY
  have hBridge8 : (q11EdgeS001G018082P02LogY ^ 2) = N3.frac (2652007442090954350225) (1098333308062573605183121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P02LogH0 = N3.frac (1108546505906297381891016405940772379517582363265511046875655146562147514856291542488259702360031459909333229956925210769468) (1107653708032531134926085381101267837901415575103935207335104306413965148445117279235473462228349769870034412894196577943493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P02LogH1 = N3.frac (336649837250203009698258842219379077390561764754211050471815220213167025548455968468615008063617671) (1008485948574571074873798603063729821313758319934966630866514103259019130839243631817455972530540533) := rfl
  have hInt19 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1008485948574571074873798603063729821313758319934966630866514103259019130839243631817455972530540533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1107653708032531134926085381101267837901415575103935207335104306413965148445117279235473462228349769870034412894196577943493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2652007442090954350225 : Int) * (336649837250203009698258842219379077390561764754211050471815220213167025548455968468615008063617671 : Int) * (1107653708032531134926085381101267837901415575103935207335104306413965148445117279235473462228349769870034412894196577943493 : Int) = (892797873766246964931024839504541616166788161575839540550840148182366411174263252786240131681690039298817062728632825975 : Int) * 1098333308062573605183121 * 1008485948574571074873798603063729821313758319934966630866514103259019130839243631817455972530540533 := rfl
  have hBridge23 : ((q11EdgeS001G018082P02LogY ^ 2) * q11EdgeS001G018082P02LogH1) = N3.frac (892797873766246964931024839504541616166788161575839540550840148182366411174263252786240131681690039298817062728632825975) (1107653708032531134926085381101267837901415575103935207335104306413965148445117279235473462228349769870034412894196577943493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1107653708032531134926085381101267837901415575103935207335104306413965148445117279235473462228349769870034412894196577943493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1107653708032531134926085381101267837901415575103935207335104306413965148445117279235473462228349769870034412894196577943493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1107653708032531134926085381101267837901415575103935207335104306413965148445117279235473462228349769870034412894196577943493 + (892797873766246964931024839504541616166788161575839540550840148182366411174263252786240131681690039298817062728632825975 : Int) * 1) * (1107653708032531134926085381101267837901415575103935207335104306413965148445117279235473462228349769870034412894196577943493 : Int) = (1108546505906297381891016405940772379517582363265511046875655146562147514856291542488259702360031459909333229956925210769468 : Int) * 1 * 1107653708032531134926085381101267837901415575103935207335104306413965148445117279235473462228349769870034412894196577943493 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082P02LogY ^ 2) * q11EdgeS001G018082P02LogH1)) = N3.frac (1108546505906297381891016405940772379517582363265511046875655146562147514856291542488259702360031459909333229956925210769468) (1107653708032531134926085381101267837901415575103935207335104306413965148445117279235473462228349769870034412894196577943493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1107653708032531134926085381101267837901415575103935207335104306413965148445117279235473462228349769870034412894196577943493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1107653708032531134926085381101267837901415575103935207335104306413965148445117279235473462228349769870034412894196577943493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1108546505906297381891016405940772379517582363265511046875655146562147514856291542488259702360031459909333229956925210769468 : Int) * 1107653708032531134926085381101267837901415575103935207335104306413965148445117279235473462228349769870034412894196577943493 = (1108546505906297381891016405940772379517582363265511046875655146562147514856291542488259702360031459909333229956925210769468 : Int) * 1107653708032531134926085381101267837901415575103935207335104306413965148445117279235473462228349769870034412894196577943493 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082P02LogY ^ 2) * q11EdgeS001G018082P02LogH1)) = q11EdgeS001G018082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P02LogY ^ 2) 0 5 q11EdgeS001G018082P02LogH1 q11EdgeS001G018082P02LogH0 q11EdgeS001G018082P02LogH1_exact hBridge32
theorem q11EdgeS001G018082P02LogP0_exact : (q11EdgeS001G018082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G018082P02LogP0 := by
  have hBridge1 : q11EdgeS001G018082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G018082P02LogP1_exact : (q11EdgeS001G018082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G018082P02LogP1 := by
  have hBridge1 : q11EdgeS001G018082P02LogP1 = N3.frac (2652007442090954350225) (1098333308062573605183121) := rfl
  have hBridge2 : q11EdgeS001G018082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082P02LogY = N3.frac (-51497645015) (1048013982761) := rfl
  have hInt4 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51497645015 : Int) * (-51497645015 : Int) * (1098333308062573605183121 : Int) = (2652007442090954350225 : Int) * 1048013982761 * 1048013982761 := rfl
  have hBridge8 : (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogY) = N3.frac (2652007442090954350225) (1098333308062573605183121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P02LogY ^ 2) = (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogY) := pow_two q11EdgeS001G018082P02LogY
  have hBridge10 : (q11EdgeS001G018082P02LogY ^ 2) = N3.frac (2652007442090954350225) (1098333308062573605183121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2652007442090954350225 : Int) * (1098333308062573605183121 : Int) = (2652007442090954350225 : Int) * 1 * 1098333308062573605183121 := rfl
  have hBridge15 : (q11EdgeS001G018082P02LogP0 * (q11EdgeS001G018082P02LogY ^ 2)) = N3.frac (2652007442090954350225) (1098333308062573605183121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2652007442090954350225 : Int) * 1098333308062573605183121 = (2652007442090954350225 : Int) * 1098333308062573605183121 := rfl
  have hBridge19 : (q11EdgeS001G018082P02LogP0 * (q11EdgeS001G018082P02LogY ^ 2)) = q11EdgeS001G018082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P02LogY ^ 2) 0 q11EdgeS001G018082P02LogP0 q11EdgeS001G018082P02LogP1 q11EdgeS001G018082P02LogP0_exact hBridge19
theorem q11EdgeS001G018082P02LogP2_exact : (q11EdgeS001G018082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G018082P02LogP2 := by
  have hBridge1 : q11EdgeS001G018082P02LogP2 = N3.frac (7033143472905806591366221442724851957550625) (1206336055599676213552441923454149107275943300641) := rfl
  have hBridge2 : q11EdgeS001G018082P02LogP1 = N3.frac (2652007442090954350225) (1098333308062573605183121) := rfl
  have hBridge3 : q11EdgeS001G018082P02LogY = N3.frac (-51497645015) (1048013982761) := rfl
  have hInt4 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51497645015 : Int) * (-51497645015 : Int) * (1098333308062573605183121 : Int) = (2652007442090954350225 : Int) * 1048013982761 * 1048013982761 := rfl
  have hBridge8 : (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogY) = N3.frac (2652007442090954350225) (1098333308062573605183121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P02LogY ^ 2) = (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogY) := pow_two q11EdgeS001G018082P02LogY
  have hBridge10 : (q11EdgeS001G018082P02LogY ^ 2) = N3.frac (2652007442090954350225) (1098333308062573605183121) := hBridge9.trans hBridge8
  have hInt11 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1206336055599676213552441923454149107275943300641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2652007442090954350225 : Int) * (2652007442090954350225 : Int) * (1206336055599676213552441923454149107275943300641 : Int) = (7033143472905806591366221442724851957550625 : Int) * 1098333308062573605183121 * 1098333308062573605183121 := rfl
  have hBridge15 : (q11EdgeS001G018082P02LogP1 * (q11EdgeS001G018082P02LogY ^ 2)) = N3.frac (7033143472905806591366221442724851957550625) (1206336055599676213552441923454149107275943300641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1206336055599676213552441923454149107275943300641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1206336055599676213552441923454149107275943300641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7033143472905806591366221442724851957550625 : Int) * 1206336055599676213552441923454149107275943300641 = (7033143472905806591366221442724851957550625 : Int) * 1206336055599676213552441923454149107275943300641 := rfl
  have hBridge19 : (q11EdgeS001G018082P02LogP1 * (q11EdgeS001G018082P02LogY ^ 2)) = q11EdgeS001G018082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P02LogY ^ 2) 1 q11EdgeS001G018082P02LogP1 q11EdgeS001G018082P02LogP2 q11EdgeS001G018082P02LogP1_exact hBridge19
theorem q11EdgeS001G018082P02LogP3_exact : (q11EdgeS001G018082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G018082P02LogP3 := by
  have hBridge1 : q11EdgeS001G018082P02LogP3 = N3.frac (18651948831439619439933219744673520916109026555009586379417640625) (1324959070581949095421225611617472830925230553528102791198184193961680561) := rfl
  have hBridge2 : q11EdgeS001G018082P02LogP2 = N3.frac (7033143472905806591366221442724851957550625) (1206336055599676213552441923454149107275943300641) := rfl
  have hBridge3 : q11EdgeS001G018082P02LogY = N3.frac (-51497645015) (1048013982761) := rfl
  have hInt4 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51497645015 : Int) * (-51497645015 : Int) * (1098333308062573605183121 : Int) = (2652007442090954350225 : Int) * 1048013982761 * 1048013982761 := rfl
  have hBridge8 : (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogY) = N3.frac (2652007442090954350225) (1098333308062573605183121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P02LogY ^ 2) = (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogY) := pow_two q11EdgeS001G018082P02LogY
  have hBridge10 : (q11EdgeS001G018082P02LogY ^ 2) = N3.frac (2652007442090954350225) (1098333308062573605183121) := hBridge9.trans hBridge8
  have hInt11 : (1206336055599676213552441923454149107275943300641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1324959070581949095421225611617472830925230553528102791198184193961680561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7033143472905806591366221442724851957550625 : Int) * (2652007442090954350225 : Int) * (1324959070581949095421225611617472830925230553528102791198184193961680561 : Int) = (18651948831439619439933219744673520916109026555009586379417640625 : Int) * 1206336055599676213552441923454149107275943300641 * 1098333308062573605183121 := rfl
  have hBridge15 : (q11EdgeS001G018082P02LogP2 * (q11EdgeS001G018082P02LogY ^ 2)) = N3.frac (18651948831439619439933219744673520916109026555009586379417640625) (1324959070581949095421225611617472830925230553528102791198184193961680561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1324959070581949095421225611617472830925230553528102791198184193961680561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1324959070581949095421225611617472830925230553528102791198184193961680561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18651948831439619439933219744673520916109026555009586379417640625 : Int) * 1324959070581949095421225611617472830925230553528102791198184193961680561 = (18651948831439619439933219744673520916109026555009586379417640625 : Int) * 1324959070581949095421225611617472830925230553528102791198184193961680561 := rfl
  have hBridge19 : (q11EdgeS001G018082P02LogP2 * (q11EdgeS001G018082P02LogY ^ 2)) = q11EdgeS001G018082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P02LogY ^ 2) 2 q11EdgeS001G018082P02LogP2 q11EdgeS001G018082P02LogP3 q11EdgeS001G018082P02LogP2_exact hBridge19
theorem q11EdgeS001G018082P02LogP4_exact : (q11EdgeS001G018082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G018082P02LogP4 := by
  have hBridge1 : q11EdgeS001G018082P02LogP4 = N3.frac (49465107110477550214744309383375921749132716606948688705125585711367473066949437890625) (1455246679039785100827992212213174345330098585764742613082992933995698601499630060342649311010881) := rfl
  have hBridge2 : q11EdgeS001G018082P02LogP3 = N3.frac (18651948831439619439933219744673520916109026555009586379417640625) (1324959070581949095421225611617472830925230553528102791198184193961680561) := rfl
  have hBridge3 : q11EdgeS001G018082P02LogY = N3.frac (-51497645015) (1048013982761) := rfl
  have hInt4 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51497645015 : Int) * (-51497645015 : Int) * (1098333308062573605183121 : Int) = (2652007442090954350225 : Int) * 1048013982761 * 1048013982761 := rfl
  have hBridge8 : (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogY) = N3.frac (2652007442090954350225) (1098333308062573605183121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P02LogY ^ 2) = (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogY) := pow_two q11EdgeS001G018082P02LogY
  have hBridge10 : (q11EdgeS001G018082P02LogY ^ 2) = N3.frac (2652007442090954350225) (1098333308062573605183121) := hBridge9.trans hBridge8
  have hInt11 : (1324959070581949095421225611617472830925230553528102791198184193961680561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1455246679039785100827992212213174345330098585764742613082992933995698601499630060342649311010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18651948831439619439933219744673520916109026555009586379417640625 : Int) * (2652007442090954350225 : Int) * (1455246679039785100827992212213174345330098585764742613082992933995698601499630060342649311010881 : Int) = (49465107110477550214744309383375921749132716606948688705125585711367473066949437890625 : Int) * 1324959070581949095421225611617472830925230553528102791198184193961680561 * 1098333308062573605183121 := rfl
  have hBridge15 : (q11EdgeS001G018082P02LogP3 * (q11EdgeS001G018082P02LogY ^ 2)) = N3.frac (49465107110477550214744309383375921749132716606948688705125585711367473066949437890625) (1455246679039785100827992212213174345330098585764742613082992933995698601499630060342649311010881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1455246679039785100827992212213174345330098585764742613082992933995698601499630060342649311010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1455246679039785100827992212213174345330098585764742613082992933995698601499630060342649311010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49465107110477550214744309383375921749132716606948688705125585711367473066949437890625 : Int) * 1455246679039785100827992212213174345330098585764742613082992933995698601499630060342649311010881 = (49465107110477550214744309383375921749132716606948688705125585711367473066949437890625 : Int) * 1455246679039785100827992212213174345330098585764742613082992933995698601499630060342649311010881 := rfl
  have hBridge19 : (q11EdgeS001G018082P02LogP3 * (q11EdgeS001G018082P02LogY ^ 2)) = q11EdgeS001G018082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P02LogY ^ 2) 3 q11EdgeS001G018082P02LogP3 q11EdgeS001G018082P02LogP4 q11EdgeS001G018082P02LogP3_exact hBridge19
theorem q11EdgeS001G018082P02LogP5_exact : (q11EdgeS001G018082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G018082P02LogP5 := by
  have hBridge1 : q11EdgeS001G018082P02LogP5 = N3.frac (131181832180812646019474119481095253436790948866907723054408481552245896845684446432658856077520791494140625) (1598345899036841464539805744734874224965967640842619346803902318057669766876071110007898213893722611645071302877628539601) := rfl
  have hBridge2 : q11EdgeS001G018082P02LogP4 = N3.frac (49465107110477550214744309383375921749132716606948688705125585711367473066949437890625) (1455246679039785100827992212213174345330098585764742613082992933995698601499630060342649311010881) := rfl
  have hBridge3 : q11EdgeS001G018082P02LogY = N3.frac (-51497645015) (1048013982761) := rfl
  have hInt4 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51497645015 : Int) * (-51497645015 : Int) * (1098333308062573605183121 : Int) = (2652007442090954350225 : Int) * 1048013982761 * 1048013982761 := rfl
  have hBridge8 : (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogY) = N3.frac (2652007442090954350225) (1098333308062573605183121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P02LogY ^ 2) = (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogY) := pow_two q11EdgeS001G018082P02LogY
  have hBridge10 : (q11EdgeS001G018082P02LogY ^ 2) = N3.frac (2652007442090954350225) (1098333308062573605183121) := hBridge9.trans hBridge8
  have hInt11 : (1455246679039785100827992212213174345330098585764742613082992933995698601499630060342649311010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1598345899036841464539805744734874224965967640842619346803902318057669766876071110007898213893722611645071302877628539601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49465107110477550214744309383375921749132716606948688705125585711367473066949437890625 : Int) * (2652007442090954350225 : Int) * (1598345899036841464539805744734874224965967640842619346803902318057669766876071110007898213893722611645071302877628539601 : Int) = (131181832180812646019474119481095253436790948866907723054408481552245896845684446432658856077520791494140625 : Int) * 1455246679039785100827992212213174345330098585764742613082992933995698601499630060342649311010881 * 1098333308062573605183121 := rfl
  have hBridge15 : (q11EdgeS001G018082P02LogP4 * (q11EdgeS001G018082P02LogY ^ 2)) = N3.frac (131181832180812646019474119481095253436790948866907723054408481552245896845684446432658856077520791494140625) (1598345899036841464539805744734874224965967640842619346803902318057669766876071110007898213893722611645071302877628539601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1598345899036841464539805744734874224965967640842619346803902318057669766876071110007898213893722611645071302877628539601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1598345899036841464539805744734874224965967640842619346803902318057669766876071110007898213893722611645071302877628539601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (131181832180812646019474119481095253436790948866907723054408481552245896845684446432658856077520791494140625 : Int) * 1598345899036841464539805744734874224965967640842619346803902318057669766876071110007898213893722611645071302877628539601 = (131181832180812646019474119481095253436790948866907723054408481552245896845684446432658856077520791494140625 : Int) * 1598345899036841464539805744734874224965967640842619346803902318057669766876071110007898213893722611645071302877628539601 := rfl
  have hBridge19 : (q11EdgeS001G018082P02LogP4 * (q11EdgeS001G018082P02LogY ^ 2)) = q11EdgeS001G018082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P02LogY ^ 2) 4 q11EdgeS001G018082P02LogP4 q11EdgeS001G018082P02LogP5 q11EdgeS001G018082P02LogP4_exact hBridge19
theorem q11EdgeS001G018082P02LogP6_exact : (q11EdgeS001G018082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G018082P02LogP6 := by
  have hBridge1 : q11EdgeS001G018082P02LogP6 = N3.frac (347895195210641785158687850721425991658852705940955767930917055939923806010032902460083244085463373425813932713808517441650390625) (1755516538717382364851961438919318747746572043646926515110790150832155263339386399896190654362842703934678125492535143365332523735974047405274721) := rfl
  have hBridge2 : q11EdgeS001G018082P02LogP5 = N3.frac (131181832180812646019474119481095253436790948866907723054408481552245896845684446432658856077520791494140625) (1598345899036841464539805744734874224965967640842619346803902318057669766876071110007898213893722611645071302877628539601) := rfl
  have hBridge3 : q11EdgeS001G018082P02LogY = N3.frac (-51497645015) (1048013982761) := rfl
  have hInt4 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51497645015 : Int) * (-51497645015 : Int) * (1098333308062573605183121 : Int) = (2652007442090954350225 : Int) * 1048013982761 * 1048013982761 := rfl
  have hBridge8 : (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogY) = N3.frac (2652007442090954350225) (1098333308062573605183121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P02LogY ^ 2) = (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogY) := pow_two q11EdgeS001G018082P02LogY
  have hBridge10 : (q11EdgeS001G018082P02LogY ^ 2) = N3.frac (2652007442090954350225) (1098333308062573605183121) := hBridge9.trans hBridge8
  have hInt11 : (1598345899036841464539805744734874224965967640842619346803902318057669766876071110007898213893722611645071302877628539601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1755516538717382364851961438919318747746572043646926515110790150832155263339386399896190654362842703934678125492535143365332523735974047405274721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131181832180812646019474119481095253436790948866907723054408481552245896845684446432658856077520791494140625 : Int) * (2652007442090954350225 : Int) * (1755516538717382364851961438919318747746572043646926515110790150832155263339386399896190654362842703934678125492535143365332523735974047405274721 : Int) = (347895195210641785158687850721425991658852705940955767930917055939923806010032902460083244085463373425813932713808517441650390625 : Int) * 1598345899036841464539805744734874224965967640842619346803902318057669766876071110007898213893722611645071302877628539601 * 1098333308062573605183121 := rfl
  have hBridge15 : (q11EdgeS001G018082P02LogP5 * (q11EdgeS001G018082P02LogY ^ 2)) = N3.frac (347895195210641785158687850721425991658852705940955767930917055939923806010032902460083244085463373425813932713808517441650390625) (1755516538717382364851961438919318747746572043646926515110790150832155263339386399896190654362842703934678125492535143365332523735974047405274721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1755516538717382364851961438919318747746572043646926515110790150832155263339386399896190654362842703934678125492535143365332523735974047405274721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1755516538717382364851961438919318747746572043646926515110790150832155263339386399896190654362842703934678125492535143365332523735974047405274721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (347895195210641785158687850721425991658852705940955767930917055939923806010032902460083244085463373425813932713808517441650390625 : Int) * 1755516538717382364851961438919318747746572043646926515110790150832155263339386399896190654362842703934678125492535143365332523735974047405274721 = (347895195210641785158687850721425991658852705940955767930917055939923806010032902460083244085463373425813932713808517441650390625 : Int) * 1755516538717382364851961438919318747746572043646926515110790150832155263339386399896190654362842703934678125492535143365332523735974047405274721 := rfl
  have hBridge19 : (q11EdgeS001G018082P02LogP5 * (q11EdgeS001G018082P02LogY ^ 2)) = q11EdgeS001G018082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P02LogY ^ 2) 5 q11EdgeS001G018082P02LogP5 q11EdgeS001G018082P02LogP6 q11EdgeS001G018082P02LogP5_exact hBridge19
def q11EdgeS001G018082P02LogPositive : QI := ⟨((88506460497 : Rat) / 68719476736), ((708051683977 : Rat) / 549755813888)⟩
theorem q11EdgeS001G018082P02LogPositive_exact : logPos q11EdgeS001G018082P02LogArgument q11EdgeS001G018082P02LogK = q11EdgeS001G018082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G018082P02LogArgument q11EdgeS001G018082P02LogK q11EdgeS001G018082P02LogDown q11EdgeS001G018082P02LogUp q11EdgeS001G018082P02LogY q11EdgeS001G018082P02LogH0 q11EdgeS001G018082P02LogP6 q11EdgeS001G018082P02LogPositive
    q11EdgeS001G018082P02LogDown_exact q11EdgeS001G018082P02LogUp_exact q11EdgeS001G018082P02LogY_exact q11EdgeS001G018082P02LogH0_exact q11EdgeS001G018082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P02LogDown = N3.frac (498258168873) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G018082P02LogUp = N3.frac (996516337747) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G018082P02LogY = N3.frac (-51497645015) (1048013982761) := rfl
  have hBridge7 : q11EdgeS001G018082P02LogH0 = N3.frac (1108546505906297381891016405940772379517582363265511046875655146562147514856291542488259702360031459909333229956925210769468) (1107653708032531134926085381101267837901415575103935207335104306413965148445117279235473462228349769870034412894196577943493) := rfl
  have hBridge8 : q11EdgeS001G018082P02LogP6 = N3.frac (347895195210641785158687850721425991658852705940955767930917055939923806010032902460083244085463373425813932713808517441650390625) (1755516538717382364851961438919318747746572043646926515110790150832155263339386399896190654362842703934678125492535143365332523735974047405274721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (498258168873 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 498258168872 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G018082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1048013982761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048013982760 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-51497645015 : Int) * 1 < (0 : Int) * 1048013982761 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51497645014 rfl
  have hBridge16 : q11EdgeS001G018082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G018082P02LogY) = N3.frac (51497645015) (1048013982761) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-51497645015) (1048013982761))
  have hInt18 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1107653708032531134926085381101267837901415575103935207335104306413965148445117279235473462228349769870034412894196577943493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1160836574075162812065622209598678227065657884944472453163352965332262132812215946235308708303454740366052562405375288553817065734124173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-51497645015 : Int) * (1108546505906297381891016405940772379517582363265511046875655146562147514856291542488259702360031459909333229956925210769468 : Int) * (1160836574075162812065622209598678227065657884944472453163352965332262132812215946235308708303454740366052562405375288553817065734124173 : Int) = (-57087534443781103425647452290679033115313313494472064084563513583215270356133740594407187957266457846643046761665098245110118064402020 : Int) * 1048013982761 * 1107653708032531134926085381101267837901415575103935207335104306413965148445117279235473462228349769870034412894196577943493 := rfl
  have hBridge22 : (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogH0) = N3.frac (-57087534443781103425647452290679033115313313494472064084563513583215270356133740594407187957266457846643046761665098245110118064402020) (1160836574075162812065622209598678227065657884944472453163352965332262132812215946235308708303454740366052562405375288553817065734124173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1160836574075162812065622209598678227065657884944472453163352965332262132812215946235308708303454740366052562405375288553817065734124173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1160836574075162812065622209598678227065657884944472453163352965332262132812215946235308708303454740366052562405375288553817065734124173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-57087534443781103425647452290679033115313313494472064084563513583215270356133740594407187957266457846643046761665098245110118064402020 : Int) * (1160836574075162812065622209598678227065657884944472453163352965332262132812215946235308708303454740366052562405375288553817065734124173 : Int) = (-114175068887562206851294904581358066230626626988944128169127027166430540712267481188814375914532915693286093523330196490220236128804040 : Int) * 1 * 1160836574075162812065622209598678227065657884944472453163352965332262132812215946235308708303454740366052562405375288553817065734124173 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogH0)) = N3.frac (-114175068887562206851294904581358066230626626988944128169127027166430540712267481188814375914532915693286093523330196490220236128804040) (1160836574075162812065622209598678227065657884944472453163352965332262132812215946235308708303454740366052562405375288553817065734124173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1755516538717382364851961438919318747746572043646926515110790150832155263339386399896190654362842703934678125492535143365332523735974047405274721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1839805879544009150769008927764627672570740061347434584377953435139298955957839113793124204630989542960352387880017520373062263055665728632934978234563084681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51497645015 : Int) * (347895195210641785158687850721425991658852705940955767930917055939923806010032902460083244085463373425813932713808517441650390625 : Int) * (1839805879544009150769008927764627672570740061347434584377953435139298955957839113793124204630989542960352387880017520373062263055665728632934978234563084681 : Int) = (17915783265381758802428002379645307373041947632719521686723087590203093328052397939359487111262791126466950344336806619893547792142333984375 : Int) * 1048013982761 * 1755516538717382364851961438919318747746572043646926515110790150832155263339386399896190654362842703934678125492535143365332523735974047405274721 := rfl
  have hBridge32 : ((-q11EdgeS001G018082P02LogY) * q11EdgeS001G018082P02LogP6) = N3.frac (17915783265381758802428002379645307373041947632719521686723087590203093328052397939359487111262791126466950344336806619893547792142333984375) (1839805879544009150769008927764627672570740061347434584377953435139298955957839113793124204630989542960352387880017520373062263055665728632934978234563084681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1048013982761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-51497645015 : Int) * (-51497645015 : Int) * (1098333308062573605183121 : Int) = (2652007442090954350225 : Int) * 1048013982761 * 1048013982761 := rfl
  have hBridge37 : (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogY) = N3.frac (2652007442090954350225) (1098333308062573605183121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G018082P02LogY ^ 2) = (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogY) := pow_two q11EdgeS001G018082P02LogY
  have hBridge39 : (q11EdgeS001G018082P02LogY ^ 2) = N3.frac (2652007442090954350225) (1098333308062573605183121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1098333308062573605183121 - (2652007442090954350225 : Int) * 1) * (1098333308062573605183121 : Int) = (1095681300620482650832896 : Int) * 1 * 1098333308062573605183121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G018082P02LogY ^ 2)) = N3.frac (1095681300620482650832896) (1098333308062573605183121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1839805879544009150769008927764627672570740061347434584377953435139298955957839113793124204630989542960352387880017520373062263055665728632934978234563084681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1098333308062573605183121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1835363531443722427563710083599983096885782100207953584920680014060053917438853670890604120459387255508293262356648234549816379291955505239997808187283603456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1095681300620482650832896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17915783265381758802428002379645307373041947632719521686723087590203093328052397939359487111262791126466950344336806619893547792142333984375 : Int) * 1098333308062573605183121 * (1835363531443722427563710083599983096885782100207953584920680014060053917438853670890604120459387255508293262356648234549816379291955505239997808187283603456 : Int) = (17915783265381758802428002379645307373041947632719521686723087590203093328052397939359487111262791126466950344336806619893547792142333984375 : Int) * 1839805879544009150769008927764627672570740061347434584377953435139298955957839113793124204630989542960352387880017520373062263055665728632934978234563084681 * (1095681300620482650832896 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G018082P02LogY) * q11EdgeS001G018082P02LogP6) / ((1 : Rat) - (q11EdgeS001G018082P02LogY ^ 2))) = N3.frac (17915783265381758802428002379645307373041947632719521686723087590203093328052397939359487111262791126466950344336806619893547792142333984375) (1835363531443722427563710083599983096885782100207953584920680014060053917438853670890604120459387255508293262356648234549816379291955505239997808187283603456) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1835363531443722427563710083599983096885782100207953584920680014060053917438853670890604120459387255508293262356648234549816379291955505239997808187283603456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (917681765721861213781855041799991548442891050103976792460340007030026958719426835445302060229693627754146631178324117274908189645977752619998904093641801728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (17915783265381758802428002379645307373041947632719521686723087590203093328052397939359487111262791126466950344336806619893547792142333984375 : Int) * (917681765721861213781855041799991548442891050103976792460340007030026958719426835445302060229693627754146631178324117274908189645977752619998904093641801728 : Int) = (17915783265381758802428002379645307373041947632719521686723087590203093328052397939359487111262791126466950344336806619893547792142333984375 : Int) * 1 * 1835363531443722427563710083599983096885782100207953584920680014060053917438853670890604120459387255508293262356648234549816379291955505239997808187283603456 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G018082P02LogY) * q11EdgeS001G018082P02LogP6) / ((1 : Rat) - (q11EdgeS001G018082P02LogY ^ 2)))) = N3.frac (17915783265381758802428002379645307373041947632719521686723087590203093328052397939359487111262791126466950344336806619893547792142333984375) (917681765721861213781855041799991548442891050103976792460340007030026958719426835445302060229693627754146631178324117274908189645977752619998904093641801728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G018082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G018082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G018082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G018082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((996516337747 : Int) * 549755813888 - (498258168873 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G018082P02LogUp - q11EdgeS001G018082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (996516337746 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (498258168873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (996516337746 : Int) = (1 : Int) * 1099511627776 * (498258168873 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G018082P02LogUp - q11EdgeS001G018082P02LogDown) / q11EdgeS001G018082P02LogDown) = N3.frac (1) (996516337746) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1160836574075162812065622209598678227065657884944472453163352965332262132812215946235308708303454740366052562405375288553817065734124173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (917681765721861213781855041799991548442891050103976792460340007030026958719426835445302060229693627754146631178324117274908189645977752619998904093641801728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (211984487881749940383608514655798047690307832574018639058338541623936227464187598987864775913059228011207871802192871090503791808220860855219746845631256199168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-114175068887562206851294904581358066230626626988944128169127027166430540712267481188814375914532915693286093523330196490220236128804040 : Int) * 917681765721861213781855041799991548442891050103976792460340007030026958719426835445302060229693627754146631178324117274908189645977752619998904093641801728 - (17915783265381758802428002379645307373041947632719521686723087590203093328052397939359487111262791126466950344336806619893547792142333984375 : Int) * 1160836574075162812065622209598678227065657884944472453163352965332262132812215946235308708303454740366052562405375288553817065734124173) * (211984487881749940383608514655798047690307832574018639058338541623936227464187598987864775913059228011207871802192871090503791808220860855219746845631256199168 : Int) = (-20849914662859564477892403646218448683670782507017822603623451400168363930653599519844163235882181374940589986183343528272015692201521949608964294986212007265 : Int) * 1160836574075162812065622209598678227065657884944472453163352965332262132812215946235308708303454740366052562405375288553817065734124173 * 917681765721861213781855041799991548442891050103976792460340007030026958719426835445302060229693627754146631178324117274908189645977752619998904093641801728 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082P02LogY) * q11EdgeS001G018082P02LogP6) / ((1 : Rat) - (q11EdgeS001G018082P02LogY ^ 2))))) = N3.frac (-20849914662859564477892403646218448683670782507017822603623451400168363930653599519844163235882181374940589986183343528272015692201521949608964294986212007265) (211984487881749940383608514655798047690307832574018639058338541623936227464187598987864775913059228011207871802192871090503791808220860855219746845631256199168) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G018082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (211984487881749940383608514655798047690307832574018639058338541623936227464187598987864775913059228011207871802192871090503791808220860855219746845631256199168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (101082080784678430740169770553492568822053829466828650979203482448547471744626807683880222279100049977878509427162585778476615814314299037561295912566784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-20849914662859564477892403646218448683670782507017822603623451400168363930653599519844163235882181374940589986183343528272015692201521949608964294986212007265 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 211984487881749940383608514655798047690307832574018639058338541623936227464187598987864775913059228011207871802192871090503791808220860855219746845631256199168) * (101082080784678430740169770553492568822053829466828650979203482448547471744626807683880222279100049977878509427162585778476615814314299037561295912566784000000000000000000000 : Int) = (130187504545449335157080569849078022459167111677263442164946544947153521351685419092557392529794784887570159778769283264670540663679475268010571970672816217120858224267506731 : Int) * 211984487881749940383608514655798047690307832574018639058338541623936227464187598987864775913059228011207871802192871090503791808220860855219746845631256199168 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082P02LogY) * q11EdgeS001G018082P02LogP6) / ((1 : Rat) - (q11EdgeS001G018082P02LogY ^ 2))))) + ((q11EdgeS001G018082P02LogK : Rat) * L2.lo)) = N3.frac (130187504545449335157080569849078022459167111677263442164946544947153521351685419092557392529794784887570159778769283264670540663679475268010571970672816217120858224267506731) (101082080784678430740169770553492568822053829466828650979203482448547471744626807683880222279100049977878509427162585778476615814314299037561295912566784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1160836574075162812065622209598678227065657884944472453163352965332262132812215946235308708303454740366052562405375288553817065734124173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (917681765721861213781855041799991548442891050103976792460340007030026958719426835445302060229693627754146631178324117274908189645977752619998904093641801728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (211984487881749940383608514655798047690307832574018639058338541623936227464187598987864775913059228011207871802192871090503791808220860855219746845631256199168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-114175068887562206851294904581358066230626626988944128169127027166430540712267481188814375914532915693286093523330196490220236128804040 : Int) * 917681765721861213781855041799991548442891050103976792460340007030026958719426835445302060229693627754146631178324117274908189645977752619998904093641801728 + (17915783265381758802428002379645307373041947632719521686723087590203093328052397939359487111262791126466950344336806619893547792142333984375 : Int) * 1160836574075162812065622209598678227065657884944472453163352965332262132812215946235308708303454740366052562405375288553817065734124173) * (211984487881749940383608514655798047690307832574018639058338541623936227464187598987864775913059228011207871802192871090503791808220860855219746845631256199168 : Int) = (-20849914662859556200800535039845881961933683110885816258243645083749344664587132846015045675674333390857544582773843100540956608596863558789884325227911226015 : Int) * 1160836574075162812065622209598678227065657884944472453163352965332262132812215946235308708303454740366052562405375288553817065734124173 * 917681765721861213781855041799991548442891050103976792460340007030026958719426835445302060229693627754146631178324117274908189645977752619998904093641801728 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P02LogY) * q11EdgeS001G018082P02LogP6) / ((1 : Rat) - (q11EdgeS001G018082P02LogY ^ 2))))) = N3.frac (-20849914662859556200800535039845881961933683110885816258243645083749344664587132846015045675674333390857544582773843100540956608596863558789884325227911226015) (211984487881749940383608514655798047690307832574018639058338541623936227464187598987864775913059228011207871802192871090503791808220860855219746845631256199168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (211984487881749940383608514655798047690307832574018639058338541623936227464187598987864775913059228011207871802192871090503791808220860855219746845631256199168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (996516337746 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (211984487881749940383608514655798047690307832574018639058338541623936227464187598987864775913059228011207871802192871090503791808220860855219746845631256199168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-20849914662859556200800535039845881961933683110885816258243645083749344664587132846015045675674333390857544582773843100540956608596863558789884325227911226015 : Int) * 996516337746 + (1 : Int) * 211984487881749940383608514655798047690307832574018639058338541623936227464187598987864775913059228011207871802192871090503791808220860855219746845631256199168) * (211984487881749940383608514655798047690307832574018639058338541623936227464187598987864775913059228011207871802192871090503791808220860855219746845631256199168 : Int) = (-20849914662646830648943318795634799653832666352695981051393040712024139641363380840292264833077198661358778001283139449377304941015201374969308514913754587807 : Int) * 211984487881749940383608514655798047690307832574018639058338541623936227464187598987864775913059228011207871802192871090503791808220860855219746845631256199168 * 996516337746 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P02LogY) * q11EdgeS001G018082P02LogP6) / ((1 : Rat) - (q11EdgeS001G018082P02LogY ^ 2))))) + ((q11EdgeS001G018082P02LogUp - q11EdgeS001G018082P02LogDown) / q11EdgeS001G018082P02LogDown)) = N3.frac (-20849914662646830648943318795634799653832666352695981051393040712024139641363380840292264833077198661358778001283139449377304941015201374969308514913754587807) (211984487881749940383608514655798047690307832574018639058338541623936227464187598987864775913059228011207871802192871090503791808220860855219746845631256199168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G018082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (211984487881749940383608514655798047690307832574018639058338541623936227464187598987864775913059228011207871802192871090503791808220860855219746845631256199168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (101082080784678430740169770553492568822053829466828650979203482448547471744626807683880222279100049977878509427162585778476615814314299037561295912566784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-20849914662646830648943318795634799653832666352695981051393040712024139641363380840292264833077198661358778001283139449377304941015201374969308514913754587807 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 211984487881749940383608514655798047690307832574018639058338541623936227464187598987864775913059228011207871802192871090503791808220860855219746845631256199168) * (101082080784678430740169770553492568822053829466828650979203482448547471744626807683880222279100049977878509427162585778476615814314299037561295912566784000000000000000000000 : Int) = (130187504545550774551732485316505824025579719434657010989529134265091497028892839328572603090466285051391161564393941150659313291887018792190346905293148525493565349784046549 : Int) * 211984487881749940383608514655798047690307832574018639058338541623936227464187598987864775913059228011207871802192871090503791808220860855219746845631256199168 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P02LogY) * q11EdgeS001G018082P02LogP6) / ((1 : Rat) - (q11EdgeS001G018082P02LogY ^ 2))))) + ((q11EdgeS001G018082P02LogUp - q11EdgeS001G018082P02LogDown) / q11EdgeS001G018082P02LogDown)) + ((q11EdgeS001G018082P02LogK : Rat) * L2.hi)) = N3.frac (130187504545550774551732485316505824025579719434657010989529134265091497028892839328572603090466285051391161564393941150659313291887018792190346905293148525493565349784046549) (101082080784678430740169770553492568822053829466828650979203482448547471744626807683880222279100049977878509427162585778476615814314299037561295912566784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (101082080784678430740169770553492568822053829466828650979203482448547471744626807683880222279100049977878509427162585778476615814314299037561295912566784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1416103367952 : Int) * 101082080784678430740169770553492568822053829466828650979203482448547471744626807683880222279100049977878509427162585778476615814314299037561295912566784000000000000000000000 ≤ (130187504545449335157080569849078022459167111677263442164946544947153521351685419092557392529794784887570159778769283264670540663679475268010571970672816217120858224267506731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83128781454061709681541241591340171657191747818434917156721871241427287053552157940880397722751232072498736300908150950555294889214554223754149275339098286483191066846560256 rfl
  have hInt115 : (130187504545449335157080569849078022459167111677263442164946544947153521351685419092557392529794784887570159778769283264670540663679475268010571970672816217120858224267506731 : Int) * 1099511627776 < ((1416103367952 : Int)+1) * 101082080784678430740169770553492568822053829466828650979203482448547471744626807683880222279100049977878509427162585778476615814314299037561295912566784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17953299330616721058628528962152397164862081648393733822481611207120184691074649742999824556348817905379773126254434827921320925099744813807146637227685713516808933153439743 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082P02LogY) * q11EdgeS001G018082P02LogP6) / ((1 : Rat) - (q11EdgeS001G018082P02LogY ^ 2))))) + ((q11EdgeS001G018082P02LogK : Rat) * L2.lo))) = N3.frac (1416103367952) 1099511627776 := root129_rdn_cert (1416103367952 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (101082080784678430740169770553492568822053829466828650979203482448547471744626807683880222279100049977878509427162585778476615814314299037561295912566784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1416103367954 : Int)-1) * 101082080784678430740169770553492568822053829466828650979203482448547471744626807683880222279100049977878509427162585778476615814314299037561295912566784000000000000000000000 < (130187504545550774551732485316505824025579719434657010989529134265091497028892839328572603090466285051391161564393941150659313291887018792190346905293148525493565349784046549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93580494603722923449265479081296527015945675742296050892411621445506380995691613716306928178331519301790416060375980872908512508172208807918406287691119554887831167145345023 rfl
  have hInt119 : (130187504545550774551732485316505824025579719434657010989529134265091497028892839328572603090466285051391161564393941150659313291887018792190346905293148525493565349784046549 : Int) * 1099511627776 ≤ (1416103367954 : Int) * 101082080784678430740169770553492568822053829466828650979203482448547471744626807683880222279100049977878509427162585778476615814314299037561295912566784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7501586180955507290904291472196041806108153724532600086791861003041090748935193967573294100768530676088093366786604905568103306142090229642889624875664445112168832854654976 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P02LogY) * q11EdgeS001G018082P02LogP6) / ((1 : Rat) - (q11EdgeS001G018082P02LogY ^ 2))))) + ((q11EdgeS001G018082P02LogUp - q11EdgeS001G018082P02LogDown) / q11EdgeS001G018082P02LogDown)) + ((q11EdgeS001G018082P02LogK : Rat) * L2.hi))) = N3.frac (1416103367954) 1099511627776 := root129_rup_cert (1416103367954 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G018082P02LogPositive.lo = N3.frac (88506460497) (68719476736) := rfl
  have hBridge122 : q11EdgeS001G018082P02LogPositive.hi = N3.frac (708051683977) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1416103367952 : Int) * 68719476736 = (88506460497 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082P02LogY) * q11EdgeS001G018082P02LogP6) / ((1 : Rat) - (q11EdgeS001G018082P02LogY ^ 2))))) + ((q11EdgeS001G018082P02LogK : Rat) * L2.lo))) = q11EdgeS001G018082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1416103367954 : Int) * 549755813888 = (708051683977 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G018082P02LogY * q11EdgeS001G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P02LogY) * q11EdgeS001G018082P02LogP6) / ((1 : Rat) - (q11EdgeS001G018082P02LogY ^ 2))))) + ((q11EdgeS001G018082P02LogUp - q11EdgeS001G018082P02LogDown) / q11EdgeS001G018082P02LogDown)) + ((q11EdgeS001G018082P02LogK : Rat) * L2.hi))) = q11EdgeS001G018082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G018082P02LogValue : QI := ⟨((88506460497 : Rat) / 68719476736), ((708051683977 : Rat) / 549755813888)⟩
theorem q11EdgeS001G018082P02LogValue_exact : logI q11EdgeS001G018082P02LogArgument = q11EdgeS001G018082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G018082P02LogArgument q11EdgeS001G018082P02LogK q11EdgeS001G018082P02LogPositive q11EdgeS001G018082P02LogValue q11EdgeS001G018082P02LogK_exact q11EdgeS001G018082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P02LogArgument = N3.frac (90998418767975052506165784015588815816659241) (25100897936830131506501887017488256025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25100897936830131506501887017488256025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25100897936830131506501887017488256024999999 rfl
  have hInt7 : (0 : Int) * 25100897936830131506501887017488256025000000 < (90998418767975052506165784015588815816659241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90998418767975052506165784015588815816659240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G018082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082P02LogPositive.lo = N3.frac (88506460497) (68719476736) := rfl
  have hBridge10 : q11EdgeS001G018082P02LogPositive.hi = N3.frac (708051683977) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G018082P02LogValue.lo = N3.frac (88506460497) (68719476736) := rfl
  have hBridge12 : q11EdgeS001G018082P02LogValue.hi = N3.frac (708051683977) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (88506460497 : Int) * 68719476736 = (88506460497 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS001G018082P02LogPositive.lo = q11EdgeS001G018082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (708051683977 : Int) * 549755813888 = (708051683977 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G018082P02LogPositive.hi = q11EdgeS001G018082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G018082P02AtanMagnitude : Rat := ((9525446222115400921421 : Rat) / 514094385850000000000)
def q11EdgeS001G018082P02AtanReduced : Rat := ((514094385850000000000 : Rat) / 9525446222115400921421)
def q11EdgeS001G018082P02AtanRatio : Rat := ((514094385850000000000 : Rat) / 9525446222115400921421)
def q11EdgeS001G018082P02AtanDown : Rat := ((29670670635 : Rat) / 549755813888)
def q11EdgeS001G018082P02AtanUp : Rat := ((59341341271 : Rat) / 1099511627776)
def q11EdgeS001G018082P02AtanIndex : Nat := 0
theorem q11EdgeS001G018082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G018082P02AtanArgument = q11EdgeS001G018082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G018082P02AtanArgument = N3.frac (9525446222115400921421) (514094385850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt5 : (0 : Int) * 514094385850000000000 ≤ (9525446222115400921421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9525446222115400921421 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G018082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G018082P02AtanMagnitude = N3.frac (9525446222115400921421) (514094385850000000000) := rfl
  have hInt8 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9525446222115400921421 : Int) * 514094385850000000000 = (9525446222115400921421 : Int) * 514094385850000000000 := rfl
  have hBridge11 : q11EdgeS001G018082P02AtanArgument = q11EdgeS001G018082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G018082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G018082P02AtanMagnitude = q11EdgeS001G018082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G018082P02AtanMagnitude = N3.frac (9525446222115400921421) (514094385850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt5 : (1 : Int) * 514094385850000000000 < (9525446222115400921421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9011351836265400921420 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G018082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9525446222115400921421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9525446222115400921421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 514094385850000000000 * (9525446222115400921421 : Int) = (514094385850000000000 : Int) * 1 * (9525446222115400921421 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G018082P02AtanMagnitude) = N3.frac (514094385850000000000) (9525446222115400921421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G018082P02AtanReduced = N3.frac (514094385850000000000) (9525446222115400921421) := rfl
  have hInt14 : (9525446222115400921421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9525446222115400921421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (514094385850000000000 : Int) * 9525446222115400921421 = (514094385850000000000 : Int) * 9525446222115400921421 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G018082P02AtanMagnitude) = q11EdgeS001G018082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G018082P02AtanIndex_exact : atIdx q11EdgeS001G018082P02AtanReduced = q11EdgeS001G018082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G018082P02AtanReduced = N3.frac (514094385850000000000) (9525446222115400921421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9525446222115400921421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9525446222115400921420 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (514094385850000000000 : Int) * 8 < (1 : Int) * 9525446222115400921421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5412691135315400921420 rfl
  have hBridge13 : q11EdgeS001G018082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G018082P02AtanIndex]
theorem q11EdgeS001G018082P02AtanRatio_exact : (q11EdgeS001G018082P02AtanReduced - (q11EdgeS001G018082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G018082P02AtanReduced * ((q11EdgeS001G018082P02AtanIndex : Rat) / 4)) = q11EdgeS001G018082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G018082P02AtanReduced = N3.frac (514094385850000000000) (9525446222115400921421) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G018082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G018082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G018082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G018082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9525446222115400921421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9525446222115400921421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((514094385850000000000 : Int) * 1 - (0 : Int) * 9525446222115400921421) * (9525446222115400921421 : Int) = (514094385850000000000 : Int) * 9525446222115400921421 * 1 := rfl
  have hBridge16 : (q11EdgeS001G018082P02AtanReduced - ((q11EdgeS001G018082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (514094385850000000000) (9525446222115400921421) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9525446222115400921421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (514094385850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9525446222115400921421 * 1 := rfl
  have hBridge22 : (q11EdgeS001G018082P02AtanReduced * ((q11EdgeS001G018082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G018082P02AtanReduced * ((q11EdgeS001G018082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9525446222115400921421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9525446222115400921421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (514094385850000000000 : Int) * 1 * (9525446222115400921421 : Int) = (514094385850000000000 : Int) * 9525446222115400921421 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082P02AtanReduced - ((q11EdgeS001G018082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082P02AtanReduced * ((q11EdgeS001G018082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (514094385850000000000) (9525446222115400921421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G018082P02AtanRatio = N3.frac (514094385850000000000) (9525446222115400921421) := rfl
  have hInt35 : (9525446222115400921421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9525446222115400921421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (514094385850000000000 : Int) * 9525446222115400921421 = (514094385850000000000 : Int) * 9525446222115400921421 := rfl
  have hBridge38 : ((q11EdgeS001G018082P02AtanReduced - ((q11EdgeS001G018082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082P02AtanReduced * ((q11EdgeS001G018082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G018082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G018082P02AtanDown_exact : rdn q11EdgeS001G018082P02AtanRatio = q11EdgeS001G018082P02AtanDown := by
  have hBridge1 : q11EdgeS001G018082P02AtanRatio = N3.frac (514094385850000000000) (9525446222115400921421) := rfl
  have hInt2 : 0 < (9525446222115400921421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (59341341270 : Int) * 9525446222115400921421 ≤ (514094385850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 854293968683985655330 rfl
  have hInt4 : (514094385850000000000 : Int) * 1099511627776 < ((59341341270 : Int)+1) * 9525446222115400921421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8671152253431415266090 rfl
  have hBridge5 : (rdn q11EdgeS001G018082P02AtanRatio) = N3.frac (59341341270) 1099511627776 := root129_rdn_cert (59341341270 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082P02AtanDown = N3.frac (29670670635) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59341341270 : Int) * 549755813888 = (29670670635 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G018082P02AtanRatio) = q11EdgeS001G018082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G018082P02AtanUp_exact : rup q11EdgeS001G018082P02AtanRatio = q11EdgeS001G018082P02AtanUp := by
  have hBridge1 : q11EdgeS001G018082P02AtanRatio = N3.frac (514094385850000000000) (9525446222115400921421) := rfl
  have hInt2 : 0 < (9525446222115400921421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((59341341271 : Int)-1) * 9525446222115400921421 < (514094385850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 854293968683985655329 rfl
  have hInt4 : (514094385850000000000 : Int) * 1099511627776 ≤ (59341341271 : Int) * 9525446222115400921421 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8671152253431415266091 rfl
  have hBridge5 : (rup q11EdgeS001G018082P02AtanRatio) = N3.frac (59341341271) 1099511627776 := root129_rup_cert (59341341271 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082P02AtanUp = N3.frac (59341341271) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59341341271 : Int) * 1099511627776 = (59341341271 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G018082P02AtanRatio) = q11EdgeS001G018082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G018082P02AtanH0 : Rat := ((193984884315935169350020134818016899936876281677068521615334230213360294377165568469582803987296964273453302790823019473 : Rat) / (77 * 2 ^ 390))
def q11EdgeS001G018082P02AtanH1 : Rat := ((641344347189160849207989087281970617914616338185407846872257706837470422275930594350019990824437 : Rat) / (231 * 2 ^ 312))
def q11EdgeS001G018082P02AtanH2 : Rat := ((2121325076652076186884218347338129053221292277849328900969249312019088293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G018082P02AtanH3 : Rat := ((1002511432075790557488128155106178099934001184471 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G018082P02AtanH4 : Rat := ((3316622865676854368712959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G018082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082P02AtanP1 : Rat := ((880348695930651303225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G018082P02AtanP2 : Rat := ((775013826426798346454467930944390895400625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G018082P02AtanP3 : Rat := ((682282411423056064910842546118370280393188412742791314729515625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G018082P02AtanP4 : Rat := ((600646431152707515014458280447300400848765972608267166311511292228094229779250390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G018082P02AtanP5 : Rat := ((528778302380685790489383741159181777575860670329062694614605420327552197954572928367120964473746572265625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G018082P02AtanP6 : Rat := ((465509288937260345090060738871887754393607798101662377919915696061099773560675306170959897114769853483477335886755547119140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G018082P02AtanH6_exact : hsum (-q11EdgeS001G018082P02AtanDown ^ 2) 6 0 = q11EdgeS001G018082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G018082P02AtanDown = N3.frac (29670670635) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29670670635 : Int) * (29670670635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (880348695930651303225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanDown) = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P02AtanDown ^ 2) = (q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanDown) := pow_two q11EdgeS001G018082P02AtanDown
  have hBridge8 : (q11EdgeS001G018082P02AtanDown ^ 2) = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P02AtanDown ^ 2)) = N3.frac (-880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G018082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G018082P02AtanH5_exact : hsum (-q11EdgeS001G018082P02AtanDown ^ 2) 5 1 = q11EdgeS001G018082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G018082P02AtanDown = N3.frac (29670670635) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29670670635 : Int) * (29670670635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (880348695930651303225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanDown) = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P02AtanDown ^ 2) = (q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanDown) := pow_two q11EdgeS001G018082P02AtanDown
  have hBridge8 : (q11EdgeS001G018082P02AtanDown ^ 2) = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P02AtanDown ^ 2)) = N3.frac (-880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-880348695930651303225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P02AtanDown ^ 2)) * q11EdgeS001G018082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082P02AtanDown ^ 2)) * q11EdgeS001G018082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082P02AtanDown ^ 2)) * q11EdgeS001G018082P02AtanH6)) = q11EdgeS001G018082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P02AtanDown ^ 2) 5 0 q11EdgeS001G018082P02AtanH6 q11EdgeS001G018082P02AtanH5 q11EdgeS001G018082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2391518f3af2b609 : q11EdgeS001G018082P02AtanH4 = N3.frac (3316622865676854368712959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G018082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P02AtanH4_exact : hsum (-q11EdgeS001G018082P02AtanDown ^ 2) 4 2 = q11EdgeS001G018082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G018082P02AtanDown = N3.frac (29670670635) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29670670635 : Int) * (29670670635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (880348695930651303225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanDown) = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P02AtanDown ^ 2) = (q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanDown) := pow_two q11EdgeS001G018082P02AtanDown
  have hBridge8 : (q11EdgeS001G018082P02AtanDown ^ 2) = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P02AtanDown ^ 2)) = N3.frac (-880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P02AtanH4 = N3.frac (3316622865676854368712959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2391518f3af2b609
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-880348695930651303225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-880348695930651303225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P02AtanDown ^ 2)) * q11EdgeS001G018082P02AtanH5) = N3.frac (-880348695930651303225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-880348695930651303225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3316622865676854368712959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082P02AtanDown ^ 2)) * q11EdgeS001G018082P02AtanH5)) = N3.frac (3316622865676854368712959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3316622865676854368712959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3316622865676854368712959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082P02AtanDown ^ 2)) * q11EdgeS001G018082P02AtanH5)) = q11EdgeS001G018082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P02AtanDown ^ 2) 4 1 q11EdgeS001G018082P02AtanH5 q11EdgeS001G018082P02AtanH4 q11EdgeS001G018082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_925b2d85c63498ec : q11EdgeS001G018082P02AtanH3 = N3.frac (1002511432075790557488128155106178099934001184471) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G018082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P02AtanH3_exact : hsum (-q11EdgeS001G018082P02AtanDown ^ 2) 3 3 = q11EdgeS001G018082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G018082P02AtanDown = N3.frac (29670670635) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29670670635 : Int) * (29670670635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (880348695930651303225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanDown) = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P02AtanDown ^ 2) = (q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanDown) := pow_two q11EdgeS001G018082P02AtanDown
  have hBridge8 : (q11EdgeS001G018082P02AtanDown ^ 2) = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P02AtanDown ^ 2)) = N3.frac (-880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P02AtanH3 = N3.frac (1002511432075790557488128155106178099934001184471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_925b2d85c63498ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P02AtanH4 = N3.frac (3316622865676854368712959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2391518f3af2b609
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-880348695930651303225 : Int) * (3316622865676854368712959 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-324420512743599825272166769466639439921776975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P02AtanDown ^ 2)) * q11EdgeS001G018082P02AtanH4) = N3.frac (-324420512743599825272166769466639439921776975) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-324420512743599825272166769466639439921776975 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002511432075790557488128155106178099934001184471 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082P02AtanDown ^ 2)) * q11EdgeS001G018082P02AtanH4)) = N3.frac (1002511432075790557488128155106178099934001184471) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002511432075790557488128155106178099934001184471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002511432075790557488128155106178099934001184471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082P02AtanDown ^ 2)) * q11EdgeS001G018082P02AtanH4)) = q11EdgeS001G018082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P02AtanDown ^ 2) 3 2 q11EdgeS001G018082P02AtanH4 q11EdgeS001G018082P02AtanH3 q11EdgeS001G018082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ccda38b52a54803c : q11EdgeS001G018082P02AtanH2 = N3.frac (2121325076652076186884218347338129053221292277849328900969249312019088293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G018082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P02AtanH2_exact : hsum (-q11EdgeS001G018082P02AtanDown ^ 2) 2 4 = q11EdgeS001G018082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G018082P02AtanDown = N3.frac (29670670635) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29670670635 : Int) * (29670670635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (880348695930651303225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanDown) = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P02AtanDown ^ 2) = (q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanDown) := pow_two q11EdgeS001G018082P02AtanDown
  have hBridge8 : (q11EdgeS001G018082P02AtanDown ^ 2) = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P02AtanDown ^ 2)) = N3.frac (-880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P02AtanH2 = N3.frac (2121325076652076186884218347338129053221292277849328900969249312019088293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ccda38b52a54803c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P02AtanH3 = N3.frac (1002511432075790557488128155106178099934001184471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_925b2d85c63498ec
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-880348695930651303225 : Int) * (1002511432075790557488128155106178099934001184471 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-882559631883491929137291648638957226729857115830031604161629782218975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P02AtanDown ^ 2)) * q11EdgeS001G018082P02AtanH3) = N3.frac (-882559631883491929137291648638957226729857115830031604161629782218975) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-882559631883491929137291648638957226729857115830031604161629782218975 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2121325076652076186884218347338129053221292277849328900969249312019088293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082P02AtanDown ^ 2)) * q11EdgeS001G018082P02AtanH3)) = N3.frac (2121325076652076186884218347338129053221292277849328900969249312019088293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2121325076652076186884218347338129053221292277849328900969249312019088293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2121325076652076186884218347338129053221292277849328900969249312019088293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082P02AtanDown ^ 2)) * q11EdgeS001G018082P02AtanH3)) = q11EdgeS001G018082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P02AtanDown ^ 2) 2 3 q11EdgeS001G018082P02AtanH3 q11EdgeS001G018082P02AtanH2 q11EdgeS001G018082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1bbdfcdd086c2394 : q11EdgeS001G018082P02AtanH1 = N3.frac (641344347189160849207989087281970617914616338185407846872257706837470422275930594350019990824437) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G018082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P02AtanH1_exact : hsum (-q11EdgeS001G018082P02AtanDown ^ 2) 1 5 = q11EdgeS001G018082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G018082P02AtanDown = N3.frac (29670670635) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29670670635 : Int) * (29670670635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (880348695930651303225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanDown) = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P02AtanDown ^ 2) = (q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanDown) := pow_two q11EdgeS001G018082P02AtanDown
  have hBridge8 : (q11EdgeS001G018082P02AtanDown ^ 2) = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P02AtanDown ^ 2)) = N3.frac (-880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P02AtanH1 = N3.frac (641344347189160849207989087281970617914616338185407846872257706837470422275930594350019990824437) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1bbdfcdd086c2394
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P02AtanH2 = N3.frac (2121325076652076186884218347338129053221292277849328900969249312019088293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ccda38b52a54803c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-880348695930651303225 : Int) * (2121325076652076186884218347338129053221292277849328900969249312019088293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-373501152975128837462845092279993018576127143226373029458633921768868206342565362191358128985 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P02AtanDown ^ 2)) * q11EdgeS001G018082P02AtanH2) = N3.frac (-373501152975128837462845092279993018576127143226373029458633921768868206342565362191358128985) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-373501152975128837462845092279993018576127143226373029458633921768868206342565362191358128985 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (641344347189160849207989087281970617914616338185407846872257706837470422275930594350019990824437 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082P02AtanDown ^ 2)) * q11EdgeS001G018082P02AtanH2)) = N3.frac (641344347189160849207989087281970617914616338185407846872257706837470422275930594350019990824437) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (641344347189160849207989087281970617914616338185407846872257706837470422275930594350019990824437 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (641344347189160849207989087281970617914616338185407846872257706837470422275930594350019990824437 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082P02AtanDown ^ 2)) * q11EdgeS001G018082P02AtanH2)) = q11EdgeS001G018082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P02AtanDown ^ 2) 1 4 q11EdgeS001G018082P02AtanH2 q11EdgeS001G018082P02AtanH1 q11EdgeS001G018082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_23b64e8c20670d51 : q11EdgeS001G018082P02AtanH0 = N3.frac (193984884315935169350020134818016899936876281677068521615334230213360294377165568469582803987296964273453302790823019473) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G018082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P02AtanH0_exact : hsum (-q11EdgeS001G018082P02AtanDown ^ 2) 0 6 = q11EdgeS001G018082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G018082P02AtanDown = N3.frac (29670670635) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29670670635 : Int) * (29670670635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (880348695930651303225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanDown) = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P02AtanDown ^ 2) = (q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanDown) := pow_two q11EdgeS001G018082P02AtanDown
  have hBridge8 : (q11EdgeS001G018082P02AtanDown ^ 2) = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P02AtanDown ^ 2)) = N3.frac (-880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P02AtanH0 = N3.frac (193984884315935169350020134818016899936876281677068521615334230213360294377165568469582803987296964273453302790823019473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_23b64e8c20670d51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P02AtanH1 = N3.frac (641344347189160849207989087281970617914616338185407846872257706837470422275930594350019990824437) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1bbdfcdd086c2394
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-880348695930651303225 : Int) * (641344347189160849207989087281970617914616338185407846872257706837470422275930594350019990824437 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-188202219896824208090974795490828894556673447785199564314959682762622512772685423466700116775900004441759945408969775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P02AtanDown ^ 2)) * q11EdgeS001G018082P02AtanH1) = N3.frac (-188202219896824208090974795490828894556673447785199564314959682762622512772685423466700116775900004441759945408969775) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-188202219896824208090974795490828894556673447785199564314959682762622512772685423466700116775900004441759945408969775 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193984884315935169350020134818016899936876281677068521615334230213360294377165568469582803987296964273453302790823019473 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082P02AtanDown ^ 2)) * q11EdgeS001G018082P02AtanH1)) = N3.frac (193984884315935169350020134818016899936876281677068521615334230213360294377165568469582803987296964273453302790823019473) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193984884315935169350020134818016899936876281677068521615334230213360294377165568469582803987296964273453302790823019473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193984884315935169350020134818016899936876281677068521615334230213360294377165568469582803987296964273453302790823019473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082P02AtanDown ^ 2)) * q11EdgeS001G018082P02AtanH1)) = q11EdgeS001G018082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P02AtanDown ^ 2) 0 5 q11EdgeS001G018082P02AtanH1 q11EdgeS001G018082P02AtanH0 q11EdgeS001G018082P02AtanH1_exact hBridge33
theorem q11EdgeS001G018082P02AtanP0_exact : (q11EdgeS001G018082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G018082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G018082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_de60922c7392b145 : q11EdgeS001G018082P02AtanP1 = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G018082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P02AtanP1_exact : (q11EdgeS001G018082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G018082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G018082P02AtanP1 = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_de60922c7392b145
  have hBridge2 : q11EdgeS001G018082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082P02AtanDown = N3.frac (29670670635) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29670670635 : Int) * (29670670635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (880348695930651303225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanDown) = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P02AtanDown ^ 2) = (q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanDown) := pow_two q11EdgeS001G018082P02AtanDown
  have hBridge10 : (q11EdgeS001G018082P02AtanDown ^ 2) = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (880348695930651303225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (880348695930651303225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P02AtanP0 * (q11EdgeS001G018082P02AtanDown ^ 2)) = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (880348695930651303225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (880348695930651303225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P02AtanP0 * (q11EdgeS001G018082P02AtanDown ^ 2)) = q11EdgeS001G018082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P02AtanDown ^ 2) 0 q11EdgeS001G018082P02AtanP0 q11EdgeS001G018082P02AtanP1 q11EdgeS001G018082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_caf161df33e8b07b : q11EdgeS001G018082P02AtanP2 = N3.frac (775013826426798346454467930944390895400625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G018082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P02AtanP2_exact : (q11EdgeS001G018082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G018082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G018082P02AtanP2 = N3.frac (775013826426798346454467930944390895400625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_caf161df33e8b07b
  have hBridge2 : q11EdgeS001G018082P02AtanP1 = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_de60922c7392b145
  have hBridge3 : q11EdgeS001G018082P02AtanDown = N3.frac (29670670635) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29670670635 : Int) * (29670670635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (880348695930651303225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanDown) = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P02AtanDown ^ 2) = (q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanDown) := pow_two q11EdgeS001G018082P02AtanDown
  have hBridge10 : (q11EdgeS001G018082P02AtanDown ^ 2) = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (880348695930651303225 : Int) * (880348695930651303225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (775013826426798346454467930944390895400625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P02AtanP1 * (q11EdgeS001G018082P02AtanDown ^ 2)) = N3.frac (775013826426798346454467930944390895400625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (775013826426798346454467930944390895400625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (775013826426798346454467930944390895400625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P02AtanP1 * (q11EdgeS001G018082P02AtanDown ^ 2)) = q11EdgeS001G018082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P02AtanDown ^ 2) 1 q11EdgeS001G018082P02AtanP1 q11EdgeS001G018082P02AtanP2 q11EdgeS001G018082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7f15c79427156b27 : q11EdgeS001G018082P02AtanP3 = N3.frac (682282411423056064910842546118370280393188412742791314729515625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G018082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P02AtanP3_exact : (q11EdgeS001G018082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G018082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G018082P02AtanP3 = N3.frac (682282411423056064910842546118370280393188412742791314729515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7f15c79427156b27
  have hBridge2 : q11EdgeS001G018082P02AtanP2 = N3.frac (775013826426798346454467930944390895400625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_caf161df33e8b07b
  have hBridge3 : q11EdgeS001G018082P02AtanDown = N3.frac (29670670635) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29670670635 : Int) * (29670670635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (880348695930651303225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanDown) = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P02AtanDown ^ 2) = (q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanDown) := pow_two q11EdgeS001G018082P02AtanDown
  have hBridge10 : (q11EdgeS001G018082P02AtanDown ^ 2) = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (775013826426798346454467930944390895400625 : Int) * (880348695930651303225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (682282411423056064910842546118370280393188412742791314729515625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P02AtanP2 * (q11EdgeS001G018082P02AtanDown ^ 2)) = N3.frac (682282411423056064910842546118370280393188412742791314729515625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (682282411423056064910842546118370280393188412742791314729515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (682282411423056064910842546118370280393188412742791314729515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P02AtanP2 * (q11EdgeS001G018082P02AtanDown ^ 2)) = q11EdgeS001G018082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P02AtanDown ^ 2) 2 q11EdgeS001G018082P02AtanP2 q11EdgeS001G018082P02AtanP3 q11EdgeS001G018082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4463d7a1916eed29 : q11EdgeS001G018082P02AtanP4 = N3.frac (600646431152707515014458280447300400848765972608267166311511292228094229779250390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G018082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P02AtanP4_exact : (q11EdgeS001G018082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G018082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G018082P02AtanP4 = N3.frac (600646431152707515014458280447300400848765972608267166311511292228094229779250390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4463d7a1916eed29
  have hBridge2 : q11EdgeS001G018082P02AtanP3 = N3.frac (682282411423056064910842546118370280393188412742791314729515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7f15c79427156b27
  have hBridge3 : q11EdgeS001G018082P02AtanDown = N3.frac (29670670635) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29670670635 : Int) * (29670670635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (880348695930651303225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanDown) = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P02AtanDown ^ 2) = (q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanDown) := pow_two q11EdgeS001G018082P02AtanDown
  have hBridge10 : (q11EdgeS001G018082P02AtanDown ^ 2) = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (682282411423056064910842546118370280393188412742791314729515625 : Int) * (880348695930651303225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (600646431152707515014458280447300400848765972608267166311511292228094229779250390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P02AtanP3 * (q11EdgeS001G018082P02AtanDown ^ 2)) = N3.frac (600646431152707515014458280447300400848765972608267166311511292228094229779250390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (600646431152707515014458280447300400848765972608267166311511292228094229779250390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (600646431152707515014458280447300400848765972608267166311511292228094229779250390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P02AtanP3 * (q11EdgeS001G018082P02AtanDown ^ 2)) = q11EdgeS001G018082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P02AtanDown ^ 2) 3 q11EdgeS001G018082P02AtanP3 q11EdgeS001G018082P02AtanP4 q11EdgeS001G018082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_92f282af27b2622f : q11EdgeS001G018082P02AtanP5 = N3.frac (528778302380685790489383741159181777575860670329062694614605420327552197954572928367120964473746572265625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G018082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P02AtanP5_exact : (q11EdgeS001G018082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G018082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G018082P02AtanP5 = N3.frac (528778302380685790489383741159181777575860670329062694614605420327552197954572928367120964473746572265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_92f282af27b2622f
  have hBridge2 : q11EdgeS001G018082P02AtanP4 = N3.frac (600646431152707515014458280447300400848765972608267166311511292228094229779250390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4463d7a1916eed29
  have hBridge3 : q11EdgeS001G018082P02AtanDown = N3.frac (29670670635) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29670670635 : Int) * (29670670635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (880348695930651303225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanDown) = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P02AtanDown ^ 2) = (q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanDown) := pow_two q11EdgeS001G018082P02AtanDown
  have hBridge10 : (q11EdgeS001G018082P02AtanDown ^ 2) = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (600646431152707515014458280447300400848765972608267166311511292228094229779250390625 : Int) * (880348695930651303225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (528778302380685790489383741159181777575860670329062694614605420327552197954572928367120964473746572265625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P02AtanP4 * (q11EdgeS001G018082P02AtanDown ^ 2)) = N3.frac (528778302380685790489383741159181777575860670329062694614605420327552197954572928367120964473746572265625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (528778302380685790489383741159181777575860670329062694614605420327552197954572928367120964473746572265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (528778302380685790489383741159181777575860670329062694614605420327552197954572928367120964473746572265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P02AtanP4 * (q11EdgeS001G018082P02AtanDown ^ 2)) = q11EdgeS001G018082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P02AtanDown ^ 2) 4 q11EdgeS001G018082P02AtanP4 q11EdgeS001G018082P02AtanP5 q11EdgeS001G018082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2207c389aefacd7f : q11EdgeS001G018082P02AtanP6 = N3.frac (465509288937260345090060738871887754393607798101662377919915696061099773560675306170959897114769853483477335886755547119140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G018082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P02AtanP6_exact : (q11EdgeS001G018082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G018082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G018082P02AtanP6 = N3.frac (465509288937260345090060738871887754393607798101662377919915696061099773560675306170959897114769853483477335886755547119140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2207c389aefacd7f
  have hBridge2 : q11EdgeS001G018082P02AtanP5 = N3.frac (528778302380685790489383741159181777575860670329062694614605420327552197954572928367120964473746572265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_92f282af27b2622f
  have hBridge3 : q11EdgeS001G018082P02AtanDown = N3.frac (29670670635) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29670670635 : Int) * (29670670635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (880348695930651303225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanDown) = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P02AtanDown ^ 2) = (q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanDown) := pow_two q11EdgeS001G018082P02AtanDown
  have hBridge10 : (q11EdgeS001G018082P02AtanDown ^ 2) = N3.frac (880348695930651303225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (528778302380685790489383741159181777575860670329062694614605420327552197954572928367120964473746572265625 : Int) * (880348695930651303225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (465509288937260345090060738871887754393607798101662377919915696061099773560675306170959897114769853483477335886755547119140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P02AtanP5 * (q11EdgeS001G018082P02AtanDown ^ 2)) = N3.frac (465509288937260345090060738871887754393607798101662377919915696061099773560675306170959897114769853483477335886755547119140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (465509288937260345090060738871887754393607798101662377919915696061099773560675306170959897114769853483477335886755547119140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (465509288937260345090060738871887754393607798101662377919915696061099773560675306170959897114769853483477335886755547119140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P02AtanP5 * (q11EdgeS001G018082P02AtanDown ^ 2)) = q11EdgeS001G018082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P02AtanDown ^ 2) 5 q11EdgeS001G018082P02AtanP5 q11EdgeS001G018082P02AtanP6 q11EdgeS001G018082P02AtanP5_exact hBridge19
def q11EdgeS001G018082P02AtanSeries : QI := ⟨((22614045772981133974341103963394070673075123507155085851097014834823346680391712421497141520554355716826767270773823761402079545002479705408207199315441185 : Rat) / (1001 * 2 ^ 507)), ((22614045773362589995289492200908962153244965277312140255317473012291807305711393270125990535698865039232434359923565489852284460791975700627755631150352863 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS001G018082P02AtanShifted : QI := ⟨((22614045772981133974341103963394070673075123507155085851097014834823346680391712421497141520554355716826767270773823761402079545002479705408207199315441185 : Rat) / (1001 * 2 ^ 507)), ((22614045773362589995289492200908962153244965277312140255317473012291807305711393270125990535698865039232434359923565489852284460791975700627755631150352863 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS001G018082P02AtanPositive : QI := ⟨((60672601811362625801462327521910787641681354447160974465703063737207664126500882929024899883163042880455624879372260864685356553507525498269068028621379533701283555045969 : Rat) / (95462799072265625 * 2 ^ 507)), ((60672601811399004282664019454260705607358147699870619500979145560351193031611648064855393444952860693303342664358509736268088655053715386184764494596994815398145240599983 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G018082P02AtanValue : QI := ⟨((1667825001489 : Rat) / 1099511627776), ((1667825001491 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_737896d83903cd53 : q11EdgeS001G018082P02AtanSeries.lo = N3.frac (22614045772981133974341103963394070673075123507155085851097014834823346680391712421497141520554355716826767270773823761402079545002479705408207199315441185) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G018082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e8d4c98f4d78110 : q11EdgeS001G018082P02AtanSeries.hi = N3.frac (22614045773362589995289492200908962153244965277312140255317473012291807305711393270125990535698865039232434359923565489852284460791975700627755631150352863) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G018082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P02AtanSeries_exact : atser q11EdgeS001G018082P02AtanRatio = q11EdgeS001G018082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G018082P02AtanRatio q11EdgeS001G018082P02AtanDown q11EdgeS001G018082P02AtanUp q11EdgeS001G018082P02AtanH0 q11EdgeS001G018082P02AtanP6 q11EdgeS001G018082P02AtanSeries
    q11EdgeS001G018082P02AtanDown_exact q11EdgeS001G018082P02AtanUp_exact q11EdgeS001G018082P02AtanH0_exact q11EdgeS001G018082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P02AtanDown = N3.frac (29670670635) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G018082P02AtanUp = N3.frac (59341341271) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G018082P02AtanH0 = N3.frac (193984884315935169350020134818016899936876281677068521615334230213360294377165568469582803987296964273453302790823019473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_23b64e8c20670d51
  have hBridge7 : q11EdgeS001G018082P02AtanP6 = N3.frac (465509288937260345090060738871887754393607798101662377919915696061099773560675306170959897114769853483477335886755547119140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2207c389aefacd7f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (29670670635 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29670670635 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G018082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (29670670635 : Int) * (193984884315935169350020134818016899936876281677068521615334230213360294377165568469582803987296964273453302790823019473 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (5755661610706689691797394450803675101890808444383785537174960110101879071051522046923532392966852950892995021159436111359574275355 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanH0) = N3.frac (5755661610706689691797394450803675101890808444383785537174960110101879071051522046923532392966852950892995021159436111359574275355) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29670670635 : Int) * (465509288937260345090060738871887754393607798101662377919915696061099773560675306170959897114769853483477335886755547119140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (13811972789590500878413631595212523021302511126842002661232715024795658217191878197576334109085823116535463447583189497331244588623046875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanP6) = N3.frac (13811972789590500878413631595212523021302511126842002661232715024795658217191878197576334109085823116535463447583189497331244588623046875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (13811972789590500878413631595212523021302511126842002661232715024795658217191878197576334109085823116535463447583189497331244588623046875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (13811972789590500878413631595212523021302511126842002661232715024795658217191878197576334109085823116535463447583189497331244588623046875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanP6) / (13 : Rat)) = N3.frac (13811972789590500878413631595212523021302511126842002661232715024795658217191878197576334109085823116535463447583189497331244588623046875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((5755661610706689691797394450803675101890808444383785537174960110101879071051522046923532392966852950892995021159436111359574275355 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (13811972789590500878413631595212523021302511126842002661232715024795658217191878197576334109085823116535463447583189497331244588623046875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (22614045772981133974341103963394070673075123507155085851097014834823346680391712421497141520554355716826767270773823761402079545002479705408207199315441185 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanH0) - ((q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanP6) / (13 : Rat))) = N3.frac (22614045772981133974341103963394070673075123507155085851097014834823346680391712421497141520554355716826767270773823761402079545002479705408207199315441185) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((5755661610706689691797394450803675101890808444383785537174960110101879071051522046923532392966852950892995021159436111359574275355 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (13811972789590500878413631595212523021302511126842002661232715024795658217191878197576334109085823116535463447583189497331244588623046875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (22614045772981136101384913560331205948774389169883631131683728368491756510229826240028506968103598143582220069990583707863450472813662294419873847264659935 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanH0) + ((q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanP6) / (13 : Rat))) = N3.frac (22614045772981136101384913560331205948774389169883631131683728368491756510229826240028506968103598143582220069990583707863450472813662294419873847264659935) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((59341341271 : Int) * 549755813888 - (29670670635 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G018082P02AtanUp - q11EdgeS001G018082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((22614045772981136101384913560331205948774389169883631131683728368491756510229826240028506968103598143582220069990583707863450472813662294419873847264659935 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (22614045773362589995289492200908962153244965277312140255317473012291807305711393270125990535698865039232434359923565489852284460791975700627755631150352863 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanH0) + ((q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G018082P02AtanUp - q11EdgeS001G018082P02AtanDown)) = N3.frac (22614045773362589995289492200908962153244965277312140255317473012291807305711393270125990535698865039232434359923565489852284460791975700627755631150352863) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G018082P02AtanSeries.lo = N3.frac (22614045772981133974341103963394070673075123507155085851097014834823346680391712421497141520554355716826767270773823761402079545002479705408207199315441185) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_737896d83903cd53
  have hBridge52 : q11EdgeS001G018082P02AtanSeries.hi = N3.frac (22614045773362589995289492200908962153244965277312140255317473012291807305711393270125990535698865039232434359923565489852284460791975700627755631150352863) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7e8d4c98f4d78110
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (22614045772981133974341103963394070673075123507155085851097014834823346680391712421497141520554355716826767270773823761402079545002479705408207199315441185 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (22614045772981133974341103963394070673075123507155085851097014834823346680391712421497141520554355716826767270773823761402079545002479705408207199315441185 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanH0) - ((q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanP6) / (13 : Rat))) = q11EdgeS001G018082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (22614045773362589995289492200908962153244965277312140255317473012291807305711393270125990535698865039232434359923565489852284460791975700627755631150352863 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (22614045773362589995289492200908962153244965277312140255317473012291807305711393270125990535698865039232434359923565489852284460791975700627755631150352863 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanH0) + ((q11EdgeS001G018082P02AtanDown * q11EdgeS001G018082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G018082P02AtanUp - q11EdgeS001G018082P02AtanDown)) = q11EdgeS001G018082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_307a6c2e96c9abd7 : q11EdgeS001G018082P02AtanShifted.lo = N3.frac (22614045772981133974341103963394070673075123507155085851097014834823346680391712421497141520554355716826767270773823761402079545002479705408207199315441185) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G018082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f54e57373d525ea8 : q11EdgeS001G018082P02AtanShifted.hi = N3.frac (22614045773362589995289492200908962153244965277312140255317473012291807305711393270125990535698865039232434359923565489852284460791975700627755631150352863) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G018082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P02AtanShifted_exact : atanS q11EdgeS001G018082P02AtanReduced = q11EdgeS001G018082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G018082P02AtanReduced q11EdgeS001G018082P02AtanRatio q11EdgeS001G018082P02AtanIndex q11EdgeS001G018082P02AtanSeries q11EdgeS001G018082P02AtanShifted
    q11EdgeS001G018082P02AtanIndex_exact q11EdgeS001G018082P02AtanRatio_exact q11EdgeS001G018082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P02AtanSeries.lo = N3.frac (22614045772981133974341103963394070673075123507155085851097014834823346680391712421497141520554355716826767270773823761402079545002479705408207199315441185) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_737896d83903cd53
  have hBridge5 : q11EdgeS001G018082P02AtanSeries.hi = N3.frac (22614045773362589995289492200908962153244965277312140255317473012291807305711393270125990535698865039232434359923565489852284460791975700627755631150352863) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7e8d4c98f4d78110
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (22614045772981133974341103963394070673075123507155085851097014834823346680391712421497141520554355716826767270773823761402079545002479705408207199315441185 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (22614045772981133974341103963394070673075123507155085851097014834823346680391712421497141520554355716826767270773823761402079545002479705408207199315441185 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G018082P02AtanSeries.lo) = N3.frac (22614045772981133974341103963394070673075123507155085851097014834823346680391712421497141520554355716826767270773823761402079545002479705408207199315441185) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (22614045773362589995289492200908962153244965277312140255317473012291807305711393270125990535698865039232434359923565489852284460791975700627755631150352863 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (22614045773362589995289492200908962153244965277312140255317473012291807305711393270125990535698865039232434359923565489852284460791975700627755631150352863 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G018082P02AtanSeries.hi) = N3.frac (22614045773362589995289492200908962153244965277312140255317473012291807305711393270125990535698865039232434359923565489852284460791975700627755631150352863) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G018082P02AtanShifted.lo = N3.frac (22614045772981133974341103963394070673075123507155085851097014834823346680391712421497141520554355716826767270773823761402079545002479705408207199315441185) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_307a6c2e96c9abd7
  have hBridge17 : q11EdgeS001G018082P02AtanShifted.hi = N3.frac (22614045773362589995289492200908962153244965277312140255317473012291807305711393270125990535698865039232434359923565489852284460791975700627755631150352863) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f54e57373d525ea8
  have hInt18 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (22614045772981133974341103963394070673075123507155085851097014834823346680391712421497141520554355716826767270773823761402079545002479705408207199315441185 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (22614045772981133974341103963394070673075123507155085851097014834823346680391712421497141520554355716826767270773823761402079545002479705408207199315441185 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G018082P02AtanSeries.lo) = q11EdgeS001G018082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (22614045773362589995289492200908962153244965277312140255317473012291807305711393270125990535698865039232434359923565489852284460791975700627755631150352863 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (22614045773362589995289492200908962153244965277312140255317473012291807305711393270125990535698865039232434359923565489852284460791975700627755631150352863 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G018082P02AtanSeries.hi) = q11EdgeS001G018082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G018082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_179bcd966a2fff56 : q11EdgeS001G018082P02AtanPositive.lo = N3.frac (60672601811362625801462327521910787641681354447160974465703063737207664126500882929024899883163042880455624879372260864685356553507525498269068028621379533701283555045969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G018082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df10cd08430673e5 : q11EdgeS001G018082P02AtanPositive.hi = N3.frac (60672601811399004282664019454260705607358147699870619500979145560351193031611648064855393444952860693303342664358509736268088655053715386184764494596994815398145240599983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G018082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P02AtanPositive_exact : atanP q11EdgeS001G018082P02AtanMagnitude = q11EdgeS001G018082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G018082P02AtanMagnitude q11EdgeS001G018082P02AtanReduced q11EdgeS001G018082P02AtanShifted q11EdgeS001G018082P02AtanPositive
    q11EdgeS001G018082P02AtanReduced_exact q11EdgeS001G018082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P02AtanMagnitude = N3.frac (9525446222115400921421) (514094385850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt7 : (1 : Int) * 514094385850000000000 < (9525446222115400921421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9011351836265400921420 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G018082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G018082P02AtanShifted.lo = N3.frac (22614045772981133974341103963394070673075123507155085851097014834823346680391712421497141520554355716826767270773823761402079545002479705408207199315441185) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_307a6c2e96c9abd7
  have hBridge24 : q11EdgeS001G018082P02AtanShifted.hi = N3.frac (22614045773362589995289492200908962153244965277312140255317473012291807305711393270125990535698865039232434359923565489852284460791975700627755631150352863) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f54e57373d525ea8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (22614045773362589995289492200908962153244965277312140255317473012291807305711393270125990535698865039232434359923565489852284460791975700627755631150352863 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60672601811362625801462327521910787641681354447160974465703063737207664126500882929024899883163042880455624879372260864685356553507525498269068028621379533701283555045969 : Int) * 100000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082P02AtanShifted.hi) = N3.frac (60672601811362625801462327521910787641681354447160974465703063737207664126500882929024899883163042880455624879372260864685356553507525498269068028621379533701283555045969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (22614045772981133974341103963394070673075123507155085851097014834823346680391712421497141520554355716826767270773823761402079545002479705408207199315441185 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60672601811399004282664019454260705607358147699870619500979145560351193031611648064855393444952860693303342664358509736268088655053715386184764494596994815398145240599983 : Int) * 200000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082P02AtanShifted.lo) = N3.frac (60672601811399004282664019454260705607358147699870619500979145560351193031611648064855393444952860693303342664358509736268088655053715386184764494596994815398145240599983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G018082P02AtanPositive.lo = N3.frac (60672601811362625801462327521910787641681354447160974465703063737207664126500882929024899883163042880455624879372260864685356553507525498269068028621379533701283555045969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_179bcd966a2fff56
  have hBridge46 : q11EdgeS001G018082P02AtanPositive.hi = N3.frac (60672601811399004282664019454260705607358147699870619500979145560351193031611648064855393444952860693303342664358509736268088655053715386184764494596994815398145240599983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df10cd08430673e5
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60672601811362625801462327521910787641681354447160974465703063737207664126500882929024899883163042880455624879372260864685356553507525498269068028621379533701283555045969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60672601811362625801462327521910787641681354447160974465703063737207664126500882929024899883163042880455624879372260864685356553507525498269068028621379533701283555045969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082P02AtanShifted.hi) = q11EdgeS001G018082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60672601811399004282664019454260705607358147699870619500979145560351193031611648064855393444952860693303342664358509736268088655053715386184764494596994815398145240599983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60672601811399004282664019454260705607358147699870619500979145560351193031611648064855393444952860693303342664358509736268088655053715386184764494596994815398145240599983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082P02AtanShifted.lo) = q11EdgeS001G018082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G018082P02AtanValue_exact : atanI q11EdgeS001G018082P02AtanArgument = q11EdgeS001G018082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G018082P02AtanArgument q11EdgeS001G018082P02AtanMagnitude q11EdgeS001G018082P02AtanPositive q11EdgeS001G018082P02AtanValue
    q11EdgeS001G018082P02AtanMagnitude_exact q11EdgeS001G018082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P02AtanArgument = N3.frac (9525446222115400921421) (514094385850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt7 : (0 : Int) * 514094385850000000000 ≤ (9525446222115400921421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9525446222115400921421 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G018082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082P02AtanPositive.lo = N3.frac (60672601811362625801462327521910787641681354447160974465703063737207664126500882929024899883163042880455624879372260864685356553507525498269068028621379533701283555045969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_179bcd966a2fff56
  have hBridge10 : q11EdgeS001G018082P02AtanPositive.hi = N3.frac (60672601811399004282664019454260705607358147699870619500979145560351193031611648064855393444952860693303342664358509736268088655053715386184764494596994815398145240599983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df10cd08430673e5
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1667825001489 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60672601811362625801462327521910787641681354447160974465703063737207664126500882929024899883163042880455624879372260864685356553507525498269068028621379533701283555045969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13112220417028563374825882831618165688229059837303457919005595712519850386846311955001799713431735961078590674437094887965066897714464623180840152970931749133473697234944 rfl
  have hInt13 : (60672601811362625801462327521910787641681354447160974465703063737207664126500882929024899883163042880455624879372260864685356553507525498269068028621379533701283555045969 : Int) * 1099511627776 < ((1667825001489 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26886119408460181887420246154275715554066578445034284442722610579768112628303580982475658323900173966998039828635263889869728925069120318791594614081868250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G018082P02AtanPositive.lo) = N3.frac (1667825001489) 1099511627776 := root129_rdn_cert (1667825001489 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1667825001491 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60672601811399004282664019454260705607358147699870619500979145560351193031611648064855393444952860693303342664358509736268088655053715386184764494596994815398145240599983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13112443673630731215924929107081731240528956986527382481184605159476307449512136758534961062774133809897630741537698534510841187909292846787763687575303023354471207927807 rfl
  have hInt17 : (60672601811399004282664019454260705607358147699870619500979145560351193031611648064855393444952860693303342664358509736268088655053715386184764494596994815398145240599983 : Int) * 1099511627776 ≤ (1667825001491 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26885896151858014046321199878812150001766681295810359880543601132811655565637756178942496974557776118178999761534660243323954634874292095184671079477496976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G018082P02AtanPositive.hi) = N3.frac (1667825001491) 1099511627776 := root129_rup_cert (1667825001491 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G018082P02AtanValue.lo = N3.frac (1667825001489) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G018082P02AtanValue.hi = N3.frac (1667825001491) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1667825001489 : Int) * 1099511627776 = (1667825001489 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G018082P02AtanPositive.lo) = q11EdgeS001G018082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1667825001491 : Int) * 1099511627776 = (1667825001491 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G018082P02AtanPositive.hi) = q11EdgeS001G018082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G018082P02 : EV := ⟨⟨((-286563426415 : Rat) / 549755813888), ((-573126852827 : Rat) / 1099511627776)⟩, ⟨((88506460497 : Rat) / 137438953472), ((708051683977 : Rat) / 1099511627776)⟩, ⟨((1667825001489 : Rat) / 1099511627776), ((1667825001491 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G018082P02AtU_exact : edge q11EdgeS001G018082P02U q11EdgeS001G018082Y = q11EdgeS001G018082P02 := by
  refine q11Edge082_exact q11EdgeS001G018082P02U q11EdgeS001G018082Y q11EdgeS001G018082P02LogArgument q11EdgeS001G018082P02AtanArgument q11EdgeS001G018082P02LogValue q11EdgeS001G018082P02AtanValue q11EdgeS001G018082P02
    q11EdgeS001G018082P02LogArgument_exact q11EdgeS001G018082P02AtanArgument_exact q11EdgeS001G018082P02LogValue_exact q11EdgeS001G018082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P02U = N3.frac (9525446222115400921421) (5010079633781296645000) := rfl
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
  have hInt18 : (0 : Int) * 5010079633781296645000 ≤ (9525446222115400921421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9525446222115400921421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G018082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002015926756259329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002015926756259328 rfl
  have hInt22 : (0 : Int) * 1002015926756259329 ≤ (102818877170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102818877170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G018082P02LogValue.lo = N3.frac (88506460497) (68719476736) := rfl
  have hBridge25 : q11EdgeS001G018082P02LogValue.hi = N3.frac (708051683977) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (88506460497 : Int) * (137438953472 : Int) = (88506460497 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P02LogValue.lo) = N3.frac (88506460497) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (708051683977 : Int) * (1099511627776 : Int) = (708051683977 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P02LogValue.hi) = N3.frac (708051683977) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G018082P02AtanValue.lo = N3.frac (1667825001489) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G018082P02AtanValue.hi = N3.frac (1667825001491) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((88506460497 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-48932492975 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P02LogValue.lo) - (1 : Rat)) = N3.frac (-48932492975) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27543204067131297160639388057600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9525446222115400921421 : Int) * (-48932492975 : Int) * (27543204067131297160639388057600 : Int) = (-18644153213896085809069664380699 : Int) * 5010079633781296645000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS001G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P02LogValue.lo) - (1 : Rat))) = N3.frac (-18644153213896085809069664380699) (27543204067131297160639388057600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8607251270978530362699808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (102818877170000000 : Int) * (1667825001489 : Int) * (8607251270978530362699808768 : Int) = (1339717921634004360204140625 : Int) * 1002015926756259329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G018082Y * q11EdgeS001G018082P02AtanValue.lo) = N3.frac (1339717921634004360204140625) (8607251270978530362699808768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27543204067131297160639388057600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8607251270978530362699808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27543204067131297160639388057600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-18644153213896085809069664380699 : Int) * 8607251270978530362699808768 + (1339717921634004360204140625 : Int) * 27543204067131297160639388057600) * (27543204067131297160639388057600 : Int) = (-14357055864667271856416414380699 : Int) * 27543204067131297160639388057600 * 8607251270978530362699808768 := rfl
  have hBridge57 : ((q11EdgeS001G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P02AtanValue.lo)) = N3.frac (-14357055864667271856416414380699) (27543204067131297160639388057600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((708051683977 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-391459943799 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P02LogValue.hi) - (1 : Rat)) = N3.frac (-391459943799) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5508640813426259432127877611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9525446222115400921421 : Int) * (-391459943799 : Int) * (5508640813426259432127877611520000 : Int) = (-3728830642769691715591817475218379 : Int) * 5010079633781296645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P02LogValue.hi) - (1 : Rat))) = N3.frac (-3728830642769691715591817475218379) (5508640813426259432127877611520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8607251270978530362699808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (102818877170000000 : Int) * (1667825001491 : Int) * (8607251270978530362699808768 : Int) = (1339717921635610905159921875 : Int) * 1002015926756259329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G018082Y * q11EdgeS001G018082P02AtanValue.hi) = N3.frac (1339717921635610905159921875) (8607251270978530362699808768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5508640813426259432127877611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8607251270978530362699808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5508640813426259432127877611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3728830642769691715591817475218379 : Int) * 8607251270978530362699808768 + (1339717921635610905159921875 : Int) * 5508640813426259432127877611520000) * (5508640813426259432127877611520000 : Int) = (-2871411172922900736289467475218379 : Int) * 5508640813426259432127877611520000 * 8607251270978530362699808768 := rfl
  have hBridge77 : ((q11EdgeS001G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P02AtanValue.hi)) = N3.frac (-2871411172922900736289467475218379) (5508640813426259432127877611520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27543204067131297160639388057600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-573126852830 : Int) * 27543204067131297160639388057600 ≤ (-14357055864667271856416414380699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18137144591242302181682316312576 rfl
  have hInt80 : (-14357055864667271856416414380699 : Int) * 1099511627776 < ((-573126852830 : Int)+1) * 27543204067131297160639388057600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9406059475888994978957071745023 rfl
  have hBridge81 : (rdn ((q11EdgeS001G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P02AtanValue.lo))) = N3.frac (-573126852830) 1099511627776 := root129_rdn_cert (-573126852830 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5508640813426259432127877611520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-573126852827 : Int)-1) * 5508640813426259432127877611520000 < (-2871411172922900736289467475218379 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4213991682399668732050362016464895 rfl
  have hInt84 : (-2871411172922900736289467475218379 : Int) * 1099511627776 ≤ (-573126852827 : Int) * 5508640813426259432127877611520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1294649131026590700077515595055104 rfl
  have hBridge85 : (rup ((q11EdgeS001G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P02AtanValue.hi))) = N3.frac (-573126852827) 1099511627776 := root129_rup_cert (-573126852827 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G018082P02.g.lo = N3.frac (-286563426415) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-573126852830 : Int) * 549755813888 = (-286563426415 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P02AtanValue.lo))) = q11EdgeS001G018082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G018082P02.g.hi = N3.frac (-573126852827) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-573126852827 : Int) * 1099511627776 = (-573126852827 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P02AtanValue.hi))) = q11EdgeS001G018082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G018082P02.l.lo = N3.frac (88506460497) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (88506460497 : Int) * 137438953472 = (88506460497 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P02LogValue.lo) = q11EdgeS001G018082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G018082P02.l.hi = N3.frac (708051683977) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (708051683977 : Int) * 1099511627776 = (708051683977 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P02LogValue.hi) = q11EdgeS001G018082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G018082P02.a.lo = N3.frac (1667825001489) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1667825001489 : Int) * 1099511627776 = (1667825001489 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G018082P02AtanValue.lo = q11EdgeS001G018082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G018082P02.a.hi = N3.frac (1667825001491) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1667825001491 : Int) * 1099511627776 = (1667825001491 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G018082P02AtanValue.hi = q11EdgeS001G018082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G018082P02_exact : edge (q11EdgeS001G018082X - pinnedEdge 2) q11EdgeS001G018082Y = q11EdgeS001G018082P02 := by
  rw [q11EdgeS001G018082P02U_exact]
  exact q11EdgeS001G018082P02AtU_exact

end Li2Lean.P0.Q11Data
end
