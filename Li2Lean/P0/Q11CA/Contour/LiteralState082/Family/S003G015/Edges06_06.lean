/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G015.Coordinates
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
def q11EdgeS003G015082P06U : Rat := ((6946708852257589876881 : Rat) / 5074153319198756845000)
def q11EdgeS003G015082P06LogArgument : Rat := ((50201100984084965514218518245895568738288161 : Rat) / 25747031906735761170500941393434354025000000)
def q11EdgeS003G015082P06AtanArgument : Rat := ((6946708852257589876881 : Rat) / 1394394888850000000000)
theorem q11EdgeS003G015082P06U_exact : q11EdgeS003G015082X - pinnedEdge 6 = q11EdgeS003G015082P06U := by
  have hBridge1 : q11EdgeS003G015082X = N3.frac (12020862171456346721881) (5074153319198756845000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12020862171456346721881 : Int) * 32 - (32 : Int) * 5074153319198756845000) * (5074153319198756845000 : Int) = (6946708852257589876881 : Int) * 5074153319198756845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G015082X - pinnedEdge 6) = N3.frac (6946708852257589876881) (5074153319198756845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G015082P06U = N3.frac (6946708852257589876881) (5074153319198756845000) := rfl
  have hInt9 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6946708852257589876881 : Int) * 5074153319198756845000 = (6946708852257589876881 : Int) * 5074153319198756845000 := rfl
  have hBridge12 : (q11EdgeS003G015082X - pinnedEdge 6) = q11EdgeS003G015082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G015082P06LogArgument_exact : q11EdgeS003G015082P06U ^ 2 + q11EdgeS003G015082Y ^ 2 = q11EdgeS003G015082P06LogArgument := by
  have hBridge1 : q11EdgeS003G015082P06U = N3.frac (6946708852257589876881) (5074153319198756845000) := rfl
  have hInt2 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6946708852257589876881 : Int) * (6946708852257589876881 : Int) * (25747031906735761170500941393434354025000000 : Int) = (48256763878033961659896018245895568738288161 : Int) * 5074153319198756845000 * 5074153319198756845000 := rfl
  have hBridge6 : (q11EdgeS003G015082P06U * q11EdgeS003G015082P06U) = N3.frac (48256763878033961659896018245895568738288161) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P06U ^ 2) = (q11EdgeS003G015082P06U * q11EdgeS003G015082P06U) := pow_two q11EdgeS003G015082P06U
  have hBridge8 : (q11EdgeS003G015082P06U ^ 2) = N3.frac (48256763878033961659896018245895568738288161) (25747031906735761170500941393434354025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
  have hInt10 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1029881276269430446820037655737374161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (278878977770000000 : Int) * (278878977770000000 : Int) * (1029881276269430446820037655737374161 : Int) = (77773484242040154172900000000000000 : Int) * 1014830663839751369 * 1014830663839751369 := rfl
  have hBridge14 : (q11EdgeS003G015082Y * q11EdgeS003G015082Y) = N3.frac (77773484242040154172900000000000000) (1029881276269430446820037655737374161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G015082Y ^ 2) = (q11EdgeS003G015082Y * q11EdgeS003G015082Y) := pow_two q11EdgeS003G015082Y
  have hBridge16 : (q11EdgeS003G015082Y ^ 2) = N3.frac (77773484242040154172900000000000000) (1029881276269430446820037655737374161) := hBridge15.trans hBridge14
  have hInt17 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1029881276269430446820037655737374161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((48256763878033961659896018245895568738288161 : Int) * 1029881276269430446820037655737374161 + (77773484242040154172900000000000000 : Int) * 25747031906735761170500941393434354025000000) * (25747031906735761170500941393434354025000000 : Int) = (50201100984084965514218518245895568738288161 : Int) * 25747031906735761170500941393434354025000000 * 1029881276269430446820037655737374161 := rfl
  have hBridge21 : ((q11EdgeS003G015082P06U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = N3.frac (50201100984084965514218518245895568738288161) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G015082P06LogArgument = N3.frac (50201100984084965514218518245895568738288161) (25747031906735761170500941393434354025000000) := rfl
  have hInt23 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50201100984084965514218518245895568738288161 : Int) * 25747031906735761170500941393434354025000000 = (50201100984084965514218518245895568738288161 : Int) * 25747031906735761170500941393434354025000000 := rfl
  have hBridge26 : ((q11EdgeS003G015082P06U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = q11EdgeS003G015082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G015082P06AtanArgument_exact : q11EdgeS003G015082P06U / q11EdgeS003G015082Y = q11EdgeS003G015082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G015082P06U = N3.frac (6946708852257589876881) (5074153319198756845000) := rfl
  have hBridge2 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (278878977770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6946708852257589876881 : Int) * 1014830663839751369 * (1394394888850000000000 : Int) = (6946708852257589876881 : Int) * 5074153319198756845000 * (278878977770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G015082P06U / q11EdgeS003G015082Y) = N3.frac (6946708852257589876881) (1394394888850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G015082P06AtanArgument = N3.frac (6946708852257589876881) (1394394888850000000000) := rfl
  have hInt10 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6946708852257589876881 : Int) * 1394394888850000000000 = (6946708852257589876881 : Int) * 1394394888850000000000 := rfl
  have hBridge13 : (q11EdgeS003G015082P06U / q11EdgeS003G015082Y) = q11EdgeS003G015082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G015082P06LogK : Int := 1
def q11EdgeS003G015082P06LogDown : Rat := ((1071904024881 : Rat) / 1099511627776)
def q11EdgeS003G015082P06LogUp : Rat := ((535952012441 : Rat) / 549755813888)
def q11EdgeS003G015082P06LogY : Rat := ((-27607602895 : Rat) / 2171415652657)
theorem q11EdgeS003G015082P06LogK_exact : logRed q11EdgeS003G015082P06LogArgument = q11EdgeS003G015082P06LogK := by
  have hBridge1 : q11EdgeS003G015082P06LogArgument = N3.frac (50201100984084965514218518245895568738288161) (25747031906735761170500941393434354025000000) := rfl
  have hInt2 : (25747031906735761170500941393434354025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10682222597850431423228885491369000688838559 : Int) * 50201100984084965514218518245895568738288161 + (20828006012952175492527345279715665201307718 : Int) * 25747031906735761170500941393434354025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G015082P06LogArgument.num = (50201100984084965514218518245895568738288161 : Int) ∧ q11EdgeS003G015082P06LogArgument.den = (25747031906735761170500941393434354025000000 : Nat) := N3.canonical hInt2 (-10682222597850431423228885491369000688838559) (20828006012952175492527345279715665201307718) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 50201100984084965514218518245895568738288161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (50201100984084965514218518245895568738288161 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 50201100984084965514218518245895568738288161 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25747031906735761170500941393434354025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25747031906735761170500941393434354025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25747031906735761170500941393434354025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51494063813471522341001882786868708050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50201100984084965514218518245895568738288161 : Int) * 1 * (51494063813471522341001882786868708050000000 : Int) = (50201100984084965514218518245895568738288161 : Int) * 25747031906735761170500941393434354025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G015082P06LogArgument / pow2z (1 : Int)) = N3.frac (50201100984084965514218518245895568738288161) (51494063813471522341001882786868708050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (51494063813471522341001882786868708050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51494063813471522341001882786868708049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (50201100984084965514218518245895568738288161 : Int) * 3 ≤ (4 : Int) * 51494063813471522341001882786868708050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55372952301631192821351976409788125985135517 rfl
  have hBridge42 : (q11EdgeS003G015082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (51494063813471522341001882786868708050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51494063813471522341001882786868708049999999 rfl
  have hInt45 : (2 : Int) * 51494063813471522341001882786868708050000000 ≤ (50201100984084965514218518245895568738288161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47615175325311851860651789163949290114864483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G015082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G015082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G015082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 50201100984084965514218518245895568738288161 : Int) - (Nat.log2 25747031906735761170500941393434354025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G015082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G015082P06LogDown_exact : rdn (q11EdgeS003G015082P06LogArgument / pow2z q11EdgeS003G015082P06LogK) = q11EdgeS003G015082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G015082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G015082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P06LogArgument = N3.frac (50201100984084965514218518245895568738288161) (25747031906735761170500941393434354025000000) := rfl
  have hInt10 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51494063813471522341001882786868708050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50201100984084965514218518245895568738288161 : Int) * 1 * (51494063813471522341001882786868708050000000 : Int) = (50201100984084965514218518245895568738288161 : Int) * 25747031906735761170500941393434354025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P06LogArgument / pow2z q11EdgeS003G015082P06LogK) = N3.frac (50201100984084965514218518245895568738288161) (51494063813471522341001882786868708050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51494063813471522341001882786868708050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1071904024881 : Int) * 51494063813471522341001882786868708050000000 ≤ (50201100984084965514218518245895568738288161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19435476032998335863831760632989444809559936 rfl
  have hInt18 : (50201100984084965514218518245895568738288161 : Int) * 1099511627776 < ((1071904024881 : Int)+1) * 51494063813471522341001882786868708050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32058587780473186477170122153879263240440063 rfl
  have hBridge19 : (rdn (q11EdgeS003G015082P06LogArgument / pow2z q11EdgeS003G015082P06LogK)) = N3.frac (1071904024881) 1099511627776 := root129_rdn_cert (1071904024881 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082P06LogDown = N3.frac (1071904024881) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1071904024881 : Int) * 1099511627776 = (1071904024881 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G015082P06LogArgument / pow2z q11EdgeS003G015082P06LogK)) = q11EdgeS003G015082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082P06LogUp_exact : rup (q11EdgeS003G015082P06LogArgument / pow2z q11EdgeS003G015082P06LogK) = q11EdgeS003G015082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G015082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G015082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P06LogArgument = N3.frac (50201100984084965514218518245895568738288161) (25747031906735761170500941393434354025000000) := rfl
  have hInt10 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51494063813471522341001882786868708050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50201100984084965514218518245895568738288161 : Int) * 1 * (51494063813471522341001882786868708050000000 : Int) = (50201100984084965514218518245895568738288161 : Int) * 25747031906735761170500941393434354025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P06LogArgument / pow2z q11EdgeS003G015082P06LogK) = N3.frac (50201100984084965514218518245895568738288161) (51494063813471522341001882786868708050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51494063813471522341001882786868708050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1071904024882 : Int)-1) * 51494063813471522341001882786868708050000000 < (50201100984084965514218518245895568738288161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19435476032998335863831760632989444809559935 rfl
  have hInt18 : (50201100984084965514218518245895568738288161 : Int) * 1099511627776 ≤ (1071904024882 : Int) * 51494063813471522341001882786868708050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32058587780473186477170122153879263240440064 rfl
  have hBridge19 : (rup (q11EdgeS003G015082P06LogArgument / pow2z q11EdgeS003G015082P06LogK)) = N3.frac (1071904024882) 1099511627776 := root129_rup_cert (1071904024882 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082P06LogUp = N3.frac (535952012441) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1071904024882 : Int) * 549755813888 = (535952012441 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G015082P06LogArgument / pow2z q11EdgeS003G015082P06LogK)) = q11EdgeS003G015082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082P06LogY_exact : logCoordinate q11EdgeS003G015082P06LogDown = q11EdgeS003G015082P06LogY := by
  have hBridge1 : q11EdgeS003G015082P06LogDown = N3.frac (1071904024881) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1071904024881 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-27607602895 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G015082P06LogDown - (1 : Rat)) = N3.frac (-27607602895) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1071904024881 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2171415652657 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G015082P06LogDown + (1 : Rat)) = N3.frac (2171415652657) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-27607602895 : Int) * 1099511627776 * (2171415652657 : Int) = (-27607602895 : Int) * 1099511627776 * (2171415652657 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G015082P06LogDown - (1 : Rat)) / (q11EdgeS003G015082P06LogDown + (1 : Rat))) = N3.frac (-27607602895) (2171415652657) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G015082P06LogDown = ((q11EdgeS003G015082P06LogDown - (1 : Rat)) / (q11EdgeS003G015082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G015082P06LogDown = N3.frac (-27607602895) (2171415652657) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G015082P06LogY = N3.frac (-27607602895) (2171415652657) := rfl
  have hInt23 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-27607602895 : Int) * 2171415652657 = (-27607602895 : Int) * 2171415652657 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G015082P06LogDown = q11EdgeS003G015082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G015082P06LogH0 : Rat := ((1615051139110664214719538174525245644629011806706335081040953787828070605162351485093201974674051380358908323709137531240462332 : Rat) / 1614964111869465984487388406315865946109244184987317290923594884966721922555173556941429097925421098920237507341826852161761557)
def q11EdgeS003G015082P06LogH1 : Rat := ((114182045131968832462907406324601453756692622602491208528822971784728993342916282220841624867215077191 : Rat) / 342512911556636854108269557740793789785853764053550701638820217521638127392351126692755544369939555893)
def q11EdgeS003G015082P06LogH2 : Rat := ((72650928274721115469791575268534334223581165901506838448495350252313760904032 : Rat) / 363212698414708989684052638789105910513467055281349764750564157123682109295785)
def q11EdgeS003G015082P06LogH3 : Rat := ((2201210912702528469395696346641786934492332758743599 : Rat) / 15406539121708981007478537056103218488186835341618293)
def q11EdgeS003G015082P06LogH4 : Rat := ((51872364920280550094185364 : Rat) / 466789547723778701844805251)
def q11EdgeS003G015082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082P06LogP1 : Rat := ((762179737608012381025 : Rat) / 4715045936603825271159649)
def q11EdgeS003G015082P06LogP2 : Rat := ((580917952420218602694435636329689780050625 : Rat) / 22231658184284243878035407007363951642405245803201)
def q11EdgeS003G015082P06LogP3 : Rat := ((442763892547426035515337218636432893613998884253814051289390625 : Rat) / 104823289585774600197417788972324938099124691278888820995833811579706236449)
def q11EdgeS003G015082P06LogP4 : Rat := ((337465667444099364315690137355384316681805216577743413745507119214829490227562890625 : Rat) / 494246625622852603330836302656268094929081910611184273649091222974946792773955449773096023621846401)
def q11EdgeS003G015082P06LogP5 : Rat := ((257209493864256419672877574447292374202019527646099532168732376067703884311384960970169747836837900390625 : Rat) / 2330395543823183238798540268854063414299053657990356841159588578595558329805445248111730300036682682424585147679403827073249)
def q11EdgeS003G015082P06LogP6 : Rat := ((196039864543748628433477129591883167784425763253063547871838272122717194767260180962805555886487032212058414789090683837890625 : Rat) / 10987922039583161753838646130818712751813203094725959671208313807383398897653367252655008271127858647801969688378321263171063103008874855863896129601)
theorem q11EdgeS003G015082P06LogH6_exact : hsum (q11EdgeS003G015082P06LogY ^ 2) 6 0 = q11EdgeS003G015082P06LogH6 := by
  have hBridge1 : q11EdgeS003G015082P06LogY = N3.frac (-27607602895) (2171415652657) := rfl
  have hInt2 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27607602895 : Int) * (-27607602895 : Int) * (4715045936603825271159649 : Int) = (762179737608012381025 : Int) * 2171415652657 * 2171415652657 := rfl
  have hBridge6 : (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogY) = N3.frac (762179737608012381025) (4715045936603825271159649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P06LogY ^ 2) = (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogY) := pow_two q11EdgeS003G015082P06LogY
  have hBridge8 : (q11EdgeS003G015082P06LogY ^ 2) = N3.frac (762179737608012381025) (4715045936603825271159649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G015082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G015082P06LogH5_exact : hsum (q11EdgeS003G015082P06LogY ^ 2) 5 1 = q11EdgeS003G015082P06LogH5 := by
  have hBridge1 : q11EdgeS003G015082P06LogY = N3.frac (-27607602895) (2171415652657) := rfl
  have hInt2 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27607602895 : Int) * (-27607602895 : Int) * (4715045936603825271159649 : Int) = (762179737608012381025 : Int) * 2171415652657 * 2171415652657 := rfl
  have hBridge6 : (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogY) = N3.frac (762179737608012381025) (4715045936603825271159649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P06LogY ^ 2) = (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogY) := pow_two q11EdgeS003G015082P06LogY
  have hBridge8 : (q11EdgeS003G015082P06LogY ^ 2) = N3.frac (762179737608012381025) (4715045936603825271159649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (762179737608012381025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4715045936603825271159649 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G015082P06LogY ^ 2) * q11EdgeS003G015082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082P06LogY ^ 2) * q11EdgeS003G015082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082P06LogY ^ 2) * q11EdgeS003G015082P06LogH6)) = q11EdgeS003G015082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P06LogY ^ 2) 5 0 q11EdgeS003G015082P06LogH6 q11EdgeS003G015082P06LogH5 q11EdgeS003G015082P06LogH6_exact hBridge32
theorem q11EdgeS003G015082P06LogH4_exact : hsum (q11EdgeS003G015082P06LogY ^ 2) 4 2 = q11EdgeS003G015082P06LogH4 := by
  have hBridge1 : q11EdgeS003G015082P06LogY = N3.frac (-27607602895) (2171415652657) := rfl
  have hInt2 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27607602895 : Int) * (-27607602895 : Int) * (4715045936603825271159649 : Int) = (762179737608012381025 : Int) * 2171415652657 * 2171415652657 := rfl
  have hBridge6 : (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogY) = N3.frac (762179737608012381025) (4715045936603825271159649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P06LogY ^ 2) = (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogY) := pow_two q11EdgeS003G015082P06LogY
  have hBridge8 : (q11EdgeS003G015082P06LogY ^ 2) = N3.frac (762179737608012381025) (4715045936603825271159649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P06LogH4 = N3.frac (51872364920280550094185364) (466789547723778701844805251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51865505302642077982756139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (762179737608012381025 : Int) * (1 : Int) * (51865505302642077982756139 : Int) = (762179737608012381025 : Int) * 4715045936603825271159649 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G015082P06LogY ^ 2) * q11EdgeS003G015082P06LogH5) = N3.frac (762179737608012381025) (51865505302642077982756139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51865505302642077982756139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (466789547723778701844805251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51865505302642077982756139 + (762179737608012381025 : Int) * 9) * (466789547723778701844805251 : Int) = (51872364920280550094185364 : Int) * 9 * 51865505302642077982756139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082P06LogY ^ 2) * q11EdgeS003G015082P06LogH5)) = N3.frac (51872364920280550094185364) (466789547723778701844805251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (466789547723778701844805251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (466789547723778701844805251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51872364920280550094185364 : Int) * 466789547723778701844805251 = (51872364920280550094185364 : Int) * 466789547723778701844805251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082P06LogY ^ 2) * q11EdgeS003G015082P06LogH5)) = q11EdgeS003G015082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P06LogY ^ 2) 4 1 q11EdgeS003G015082P06LogH5 q11EdgeS003G015082P06LogH4 q11EdgeS003G015082P06LogH5_exact hBridge32
theorem q11EdgeS003G015082P06LogH3_exact : hsum (q11EdgeS003G015082P06LogY ^ 2) 3 3 = q11EdgeS003G015082P06LogH3 := by
  have hBridge1 : q11EdgeS003G015082P06LogY = N3.frac (-27607602895) (2171415652657) := rfl
  have hInt2 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27607602895 : Int) * (-27607602895 : Int) * (4715045936603825271159649 : Int) = (762179737608012381025 : Int) * 2171415652657 * 2171415652657 := rfl
  have hBridge6 : (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogY) = N3.frac (762179737608012381025) (4715045936603825271159649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P06LogY ^ 2) = (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogY) := pow_two q11EdgeS003G015082P06LogY
  have hBridge8 : (q11EdgeS003G015082P06LogY ^ 2) = N3.frac (762179737608012381025) (4715045936603825271159649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P06LogH3 = N3.frac (2201210912702528469395696346641786934492332758743599) (15406539121708981007478537056103218488186835341618293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P06LogH4 = N3.frac (51872364920280550094185364) (466789547723778701844805251) := rfl
  have hInt19 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (466789547723778701844805251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2200934160244140143925505293729031212598119334516899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (762179737608012381025 : Int) * (51872364920280550094185364 : Int) * (2200934160244140143925505293729031212598119334516899 : Int) = (39536065484046495741578987536531699173346318100 : Int) * 4715045936603825271159649 * 466789547723778701844805251 := rfl
  have hBridge23 : ((q11EdgeS003G015082P06LogY ^ 2) * q11EdgeS003G015082P06LogH4) = N3.frac (39536065484046495741578987536531699173346318100) (2200934160244140143925505293729031212598119334516899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2200934160244140143925505293729031212598119334516899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15406539121708981007478537056103218488186835341618293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2200934160244140143925505293729031212598119334516899 + (39536065484046495741578987536531699173346318100 : Int) * 7) * (15406539121708981007478537056103218488186835341618293 : Int) = (2201210912702528469395696346641786934492332758743599 : Int) * 7 * 2200934160244140143925505293729031212598119334516899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082P06LogY ^ 2) * q11EdgeS003G015082P06LogH4)) = N3.frac (2201210912702528469395696346641786934492332758743599) (15406539121708981007478537056103218488186835341618293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15406539121708981007478537056103218488186835341618293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15406539121708981007478537056103218488186835341618293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2201210912702528469395696346641786934492332758743599 : Int) * 15406539121708981007478537056103218488186835341618293 = (2201210912702528469395696346641786934492332758743599 : Int) * 15406539121708981007478537056103218488186835341618293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082P06LogY ^ 2) * q11EdgeS003G015082P06LogH4)) = q11EdgeS003G015082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P06LogY ^ 2) 3 2 q11EdgeS003G015082P06LogH4 q11EdgeS003G015082P06LogH3 q11EdgeS003G015082P06LogH4_exact hBridge32
theorem q11EdgeS003G015082P06LogH2_exact : hsum (q11EdgeS003G015082P06LogY ^ 2) 2 4 = q11EdgeS003G015082P06LogH2 := by
  have hBridge1 : q11EdgeS003G015082P06LogY = N3.frac (-27607602895) (2171415652657) := rfl
  have hInt2 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27607602895 : Int) * (-27607602895 : Int) * (4715045936603825271159649 : Int) = (762179737608012381025 : Int) * 2171415652657 * 2171415652657 := rfl
  have hBridge6 : (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogY) = N3.frac (762179737608012381025) (4715045936603825271159649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P06LogY ^ 2) = (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogY) := pow_two q11EdgeS003G015082P06LogY
  have hBridge8 : (q11EdgeS003G015082P06LogY ^ 2) = N3.frac (762179737608012381025) (4715045936603825271159649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P06LogH2 = N3.frac (72650928274721115469791575268534334223581165901506838448495350252313760904032) (363212698414708989684052638789105910513467055281349764750564157123682109295785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P06LogH3 = N3.frac (2201210912702528469395696346641786934492332758743599) (15406539121708981007478537056103218488186835341618293) := rfl
  have hInt19 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15406539121708981007478537056103218488186835341618293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72642539682941797936810527757821182102693411056269952950112831424736421859157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (762179737608012381025 : Int) * (2201210912702528469395696346641786934492332758743599 : Int) * (72642539682941797936810527757821182102693411056269952950112831424736421859157 : Int) = (1677718355863506596209502142630424177550969047377099676503765515467808975 : Int) * 4715045936603825271159649 * 15406539121708981007478537056103218488186835341618293 := rfl
  have hBridge23 : ((q11EdgeS003G015082P06LogY ^ 2) * q11EdgeS003G015082P06LogH3) = N3.frac (1677718355863506596209502142630424177550969047377099676503765515467808975) (72642539682941797936810527757821182102693411056269952950112831424736421859157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72642539682941797936810527757821182102693411056269952950112831424736421859157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (363212698414708989684052638789105910513467055281349764750564157123682109295785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72642539682941797936810527757821182102693411056269952950112831424736421859157 + (1677718355863506596209502142630424177550969047377099676503765515467808975 : Int) * 5) * (363212698414708989684052638789105910513467055281349764750564157123682109295785 : Int) = (72650928274721115469791575268534334223581165901506838448495350252313760904032 : Int) * 5 * 72642539682941797936810527757821182102693411056269952950112831424736421859157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082P06LogY ^ 2) * q11EdgeS003G015082P06LogH3)) = N3.frac (72650928274721115469791575268534334223581165901506838448495350252313760904032) (363212698414708989684052638789105910513467055281349764750564157123682109295785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (363212698414708989684052638789105910513467055281349764750564157123682109295785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (363212698414708989684052638789105910513467055281349764750564157123682109295785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72650928274721115469791575268534334223581165901506838448495350252313760904032 : Int) * 363212698414708989684052638789105910513467055281349764750564157123682109295785 = (72650928274721115469791575268534334223581165901506838448495350252313760904032 : Int) * 363212698414708989684052638789105910513467055281349764750564157123682109295785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082P06LogY ^ 2) * q11EdgeS003G015082P06LogH3)) = q11EdgeS003G015082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P06LogY ^ 2) 2 3 q11EdgeS003G015082P06LogH3 q11EdgeS003G015082P06LogH2 q11EdgeS003G015082P06LogH3_exact hBridge32
theorem q11EdgeS003G015082P06LogH1_exact : hsum (q11EdgeS003G015082P06LogY ^ 2) 1 5 = q11EdgeS003G015082P06LogH1 := by
  have hBridge1 : q11EdgeS003G015082P06LogY = N3.frac (-27607602895) (2171415652657) := rfl
  have hInt2 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27607602895 : Int) * (-27607602895 : Int) * (4715045936603825271159649 : Int) = (762179737608012381025 : Int) * 2171415652657 * 2171415652657 := rfl
  have hBridge6 : (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogY) = N3.frac (762179737608012381025) (4715045936603825271159649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P06LogY ^ 2) = (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogY) := pow_two q11EdgeS003G015082P06LogY
  have hBridge8 : (q11EdgeS003G015082P06LogY ^ 2) = N3.frac (762179737608012381025) (4715045936603825271159649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P06LogH1 = N3.frac (114182045131968832462907406324601453756692622602491208528822971784728993342916282220841624867215077191) (342512911556636854108269557740793789785853764053550701638820217521638127392351126692755544369939555893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P06LogH2 = N3.frac (72650928274721115469791575268534334223581165901506838448495350252313760904032) (363212698414708989684052638789105910513467055281349764750564157123682109295785) := rfl
  have hInt19 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (363212698414708989684052638789105910513467055281349764750564157123682109295785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (342512911556636854108269557740793789785853764053550701638820217521638127392351126692755544369939555893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (762179737608012381025 : Int) * (72650928274721115469791575268534334223581165901506838448495350252313760904032 : Int) * (342512911556636854108269557740793789785853764053550701638820217521638127392351126692755544369939555893 : Int) = (11074613089881093484220411003523828074701251307641315882899277516284212132573323256443410568558560 : Int) * 4715045936603825271159649 * 363212698414708989684052638789105910513467055281349764750564157123682109295785 := rfl
  have hBridge23 : ((q11EdgeS003G015082P06LogY ^ 2) * q11EdgeS003G015082P06LogH2) = N3.frac (11074613089881093484220411003523828074701251307641315882899277516284212132573323256443410568558560) (342512911556636854108269557740793789785853764053550701638820217521638127392351126692755544369939555893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (342512911556636854108269557740793789785853764053550701638820217521638127392351126692755544369939555893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (342512911556636854108269557740793789785853764053550701638820217521638127392351126692755544369939555893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 342512911556636854108269557740793789785853764053550701638820217521638127392351126692755544369939555893 + (11074613089881093484220411003523828074701251307641315882899277516284212132573323256443410568558560 : Int) * 3) * (342512911556636854108269557740793789785853764053550701638820217521638127392351126692755544369939555893 : Int) = (114182045131968832462907406324601453756692622602491208528822971784728993342916282220841624867215077191 : Int) * 3 * 342512911556636854108269557740793789785853764053550701638820217521638127392351126692755544369939555893 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082P06LogY ^ 2) * q11EdgeS003G015082P06LogH2)) = N3.frac (114182045131968832462907406324601453756692622602491208528822971784728993342916282220841624867215077191) (342512911556636854108269557740793789785853764053550701638820217521638127392351126692755544369939555893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (342512911556636854108269557740793789785853764053550701638820217521638127392351126692755544369939555893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (342512911556636854108269557740793789785853764053550701638820217521638127392351126692755544369939555893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114182045131968832462907406324601453756692622602491208528822971784728993342916282220841624867215077191 : Int) * 342512911556636854108269557740793789785853764053550701638820217521638127392351126692755544369939555893 = (114182045131968832462907406324601453756692622602491208528822971784728993342916282220841624867215077191 : Int) * 342512911556636854108269557740793789785853764053550701638820217521638127392351126692755544369939555893 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082P06LogY ^ 2) * q11EdgeS003G015082P06LogH2)) = q11EdgeS003G015082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P06LogY ^ 2) 1 4 q11EdgeS003G015082P06LogH2 q11EdgeS003G015082P06LogH1 q11EdgeS003G015082P06LogH2_exact hBridge32
theorem q11EdgeS003G015082P06LogH0_exact : hsum (q11EdgeS003G015082P06LogY ^ 2) 0 6 = q11EdgeS003G015082P06LogH0 := by
  have hBridge1 : q11EdgeS003G015082P06LogY = N3.frac (-27607602895) (2171415652657) := rfl
  have hInt2 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27607602895 : Int) * (-27607602895 : Int) * (4715045936603825271159649 : Int) = (762179737608012381025 : Int) * 2171415652657 * 2171415652657 := rfl
  have hBridge6 : (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogY) = N3.frac (762179737608012381025) (4715045936603825271159649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P06LogY ^ 2) = (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogY) := pow_two q11EdgeS003G015082P06LogY
  have hBridge8 : (q11EdgeS003G015082P06LogY ^ 2) = N3.frac (762179737608012381025) (4715045936603825271159649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P06LogH0 = N3.frac (1615051139110664214719538174525245644629011806706335081040953787828070605162351485093201974674051380358908323709137531240462332) (1614964111869465984487388406315865946109244184987317290923594884966721922555173556941429097925421098920237507341826852161761557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P06LogH1 = N3.frac (114182045131968832462907406324601453756692622602491208528822971784728993342916282220841624867215077191) (342512911556636854108269557740793789785853764053550701638820217521638127392351126692755544369939555893) := rfl
  have hInt19 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (342512911556636854108269557740793789785853764053550701638820217521638127392351126692755544369939555893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1614964111869465984487388406315865946109244184987317290923594884966721922555173556941429097925421098920237507341826852161761557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (762179737608012381025 : Int) * (114182045131968832462907406324601453756692622602491208528822971784728993342916282220841624867215077191 : Int) * (1614964111869465984487388406315865946109244184987317290923594884966721922555173556941429097925421098920237507341826852161761557 : Int) = (87027241198230232149768209379698519767621719017790117358902861348682607177928151772876748630281438670816367310679078700775 : Int) * 4715045936603825271159649 * 342512911556636854108269557740793789785853764053550701638820217521638127392351126692755544369939555893 := rfl
  have hBridge23 : ((q11EdgeS003G015082P06LogY ^ 2) * q11EdgeS003G015082P06LogH1) = N3.frac (87027241198230232149768209379698519767621719017790117358902861348682607177928151772876748630281438670816367310679078700775) (1614964111869465984487388406315865946109244184987317290923594884966721922555173556941429097925421098920237507341826852161761557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1614964111869465984487388406315865946109244184987317290923594884966721922555173556941429097925421098920237507341826852161761557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1614964111869465984487388406315865946109244184987317290923594884966721922555173556941429097925421098920237507341826852161761557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1614964111869465984487388406315865946109244184987317290923594884966721922555173556941429097925421098920237507341826852161761557 + (87027241198230232149768209379698519767621719017790117358902861348682607177928151772876748630281438670816367310679078700775 : Int) * 1) * (1614964111869465984487388406315865946109244184987317290923594884966721922555173556941429097925421098920237507341826852161761557 : Int) = (1615051139110664214719538174525245644629011806706335081040953787828070605162351485093201974674051380358908323709137531240462332 : Int) * 1 * 1614964111869465984487388406315865946109244184987317290923594884966721922555173556941429097925421098920237507341826852161761557 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082P06LogY ^ 2) * q11EdgeS003G015082P06LogH1)) = N3.frac (1615051139110664214719538174525245644629011806706335081040953787828070605162351485093201974674051380358908323709137531240462332) (1614964111869465984487388406315865946109244184987317290923594884966721922555173556941429097925421098920237507341826852161761557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1614964111869465984487388406315865946109244184987317290923594884966721922555173556941429097925421098920237507341826852161761557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1614964111869465984487388406315865946109244184987317290923594884966721922555173556941429097925421098920237507341826852161761557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1615051139110664214719538174525245644629011806706335081040953787828070605162351485093201974674051380358908323709137531240462332 : Int) * 1614964111869465984487388406315865946109244184987317290923594884966721922555173556941429097925421098920237507341826852161761557 = (1615051139110664214719538174525245644629011806706335081040953787828070605162351485093201974674051380358908323709137531240462332 : Int) * 1614964111869465984487388406315865946109244184987317290923594884966721922555173556941429097925421098920237507341826852161761557 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082P06LogY ^ 2) * q11EdgeS003G015082P06LogH1)) = q11EdgeS003G015082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P06LogY ^ 2) 0 5 q11EdgeS003G015082P06LogH1 q11EdgeS003G015082P06LogH0 q11EdgeS003G015082P06LogH1_exact hBridge32
theorem q11EdgeS003G015082P06LogP0_exact : (q11EdgeS003G015082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G015082P06LogP0 := by
  have hBridge1 : q11EdgeS003G015082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G015082P06LogP1_exact : (q11EdgeS003G015082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G015082P06LogP1 := by
  have hBridge1 : q11EdgeS003G015082P06LogP1 = N3.frac (762179737608012381025) (4715045936603825271159649) := rfl
  have hBridge2 : q11EdgeS003G015082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082P06LogY = N3.frac (-27607602895) (2171415652657) := rfl
  have hInt4 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27607602895 : Int) * (-27607602895 : Int) * (4715045936603825271159649 : Int) = (762179737608012381025 : Int) * 2171415652657 * 2171415652657 := rfl
  have hBridge8 : (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogY) = N3.frac (762179737608012381025) (4715045936603825271159649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P06LogY ^ 2) = (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogY) := pow_two q11EdgeS003G015082P06LogY
  have hBridge10 : (q11EdgeS003G015082P06LogY ^ 2) = N3.frac (762179737608012381025) (4715045936603825271159649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (762179737608012381025 : Int) * (4715045936603825271159649 : Int) = (762179737608012381025 : Int) * 1 * 4715045936603825271159649 := rfl
  have hBridge15 : (q11EdgeS003G015082P06LogP0 * (q11EdgeS003G015082P06LogY ^ 2)) = N3.frac (762179737608012381025) (4715045936603825271159649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (762179737608012381025 : Int) * 4715045936603825271159649 = (762179737608012381025 : Int) * 4715045936603825271159649 := rfl
  have hBridge19 : (q11EdgeS003G015082P06LogP0 * (q11EdgeS003G015082P06LogY ^ 2)) = q11EdgeS003G015082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P06LogY ^ 2) 0 q11EdgeS003G015082P06LogP0 q11EdgeS003G015082P06LogP1 q11EdgeS003G015082P06LogP0_exact hBridge19
theorem q11EdgeS003G015082P06LogP2_exact : (q11EdgeS003G015082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G015082P06LogP2 := by
  have hBridge1 : q11EdgeS003G015082P06LogP2 = N3.frac (580917952420218602694435636329689780050625) (22231658184284243878035407007363951642405245803201) := rfl
  have hBridge2 : q11EdgeS003G015082P06LogP1 = N3.frac (762179737608012381025) (4715045936603825271159649) := rfl
  have hBridge3 : q11EdgeS003G015082P06LogY = N3.frac (-27607602895) (2171415652657) := rfl
  have hInt4 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27607602895 : Int) * (-27607602895 : Int) * (4715045936603825271159649 : Int) = (762179737608012381025 : Int) * 2171415652657 * 2171415652657 := rfl
  have hBridge8 : (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogY) = N3.frac (762179737608012381025) (4715045936603825271159649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P06LogY ^ 2) = (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogY) := pow_two q11EdgeS003G015082P06LogY
  have hBridge10 : (q11EdgeS003G015082P06LogY ^ 2) = N3.frac (762179737608012381025) (4715045936603825271159649) := hBridge9.trans hBridge8
  have hInt11 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22231658184284243878035407007363951642405245803201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (762179737608012381025 : Int) * (762179737608012381025 : Int) * (22231658184284243878035407007363951642405245803201 : Int) = (580917952420218602694435636329689780050625 : Int) * 4715045936603825271159649 * 4715045936603825271159649 := rfl
  have hBridge15 : (q11EdgeS003G015082P06LogP1 * (q11EdgeS003G015082P06LogY ^ 2)) = N3.frac (580917952420218602694435636329689780050625) (22231658184284243878035407007363951642405245803201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22231658184284243878035407007363951642405245803201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22231658184284243878035407007363951642405245803201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (580917952420218602694435636329689780050625 : Int) * 22231658184284243878035407007363951642405245803201 = (580917952420218602694435636329689780050625 : Int) * 22231658184284243878035407007363951642405245803201 := rfl
  have hBridge19 : (q11EdgeS003G015082P06LogP1 * (q11EdgeS003G015082P06LogY ^ 2)) = q11EdgeS003G015082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P06LogY ^ 2) 1 q11EdgeS003G015082P06LogP1 q11EdgeS003G015082P06LogP2 q11EdgeS003G015082P06LogP1_exact hBridge19
theorem q11EdgeS003G015082P06LogP3_exact : (q11EdgeS003G015082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G015082P06LogP3 := by
  have hBridge1 : q11EdgeS003G015082P06LogP3 = N3.frac (442763892547426035515337218636432893613998884253814051289390625) (104823289585774600197417788972324938099124691278888820995833811579706236449) := rfl
  have hBridge2 : q11EdgeS003G015082P06LogP2 = N3.frac (580917952420218602694435636329689780050625) (22231658184284243878035407007363951642405245803201) := rfl
  have hBridge3 : q11EdgeS003G015082P06LogY = N3.frac (-27607602895) (2171415652657) := rfl
  have hInt4 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27607602895 : Int) * (-27607602895 : Int) * (4715045936603825271159649 : Int) = (762179737608012381025 : Int) * 2171415652657 * 2171415652657 := rfl
  have hBridge8 : (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogY) = N3.frac (762179737608012381025) (4715045936603825271159649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P06LogY ^ 2) = (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogY) := pow_two q11EdgeS003G015082P06LogY
  have hBridge10 : (q11EdgeS003G015082P06LogY ^ 2) = N3.frac (762179737608012381025) (4715045936603825271159649) := hBridge9.trans hBridge8
  have hInt11 : (22231658184284243878035407007363951642405245803201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (104823289585774600197417788972324938099124691278888820995833811579706236449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (580917952420218602694435636329689780050625 : Int) * (762179737608012381025 : Int) * (104823289585774600197417788972324938099124691278888820995833811579706236449 : Int) = (442763892547426035515337218636432893613998884253814051289390625 : Int) * 22231658184284243878035407007363951642405245803201 * 4715045936603825271159649 := rfl
  have hBridge15 : (q11EdgeS003G015082P06LogP2 * (q11EdgeS003G015082P06LogY ^ 2)) = N3.frac (442763892547426035515337218636432893613998884253814051289390625) (104823289585774600197417788972324938099124691278888820995833811579706236449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (104823289585774600197417788972324938099124691278888820995833811579706236449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (104823289585774600197417788972324938099124691278888820995833811579706236449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (442763892547426035515337218636432893613998884253814051289390625 : Int) * 104823289585774600197417788972324938099124691278888820995833811579706236449 = (442763892547426035515337218636432893613998884253814051289390625 : Int) * 104823289585774600197417788972324938099124691278888820995833811579706236449 := rfl
  have hBridge19 : (q11EdgeS003G015082P06LogP2 * (q11EdgeS003G015082P06LogY ^ 2)) = q11EdgeS003G015082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P06LogY ^ 2) 2 q11EdgeS003G015082P06LogP2 q11EdgeS003G015082P06LogP3 q11EdgeS003G015082P06LogP2_exact hBridge19
theorem q11EdgeS003G015082P06LogP4_exact : (q11EdgeS003G015082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G015082P06LogP4 := by
  have hBridge1 : q11EdgeS003G015082P06LogP4 = N3.frac (337465667444099364315690137355384316681805216577743413745507119214829490227562890625) (494246625622852603330836302656268094929081910611184273649091222974946792773955449773096023621846401) := rfl
  have hBridge2 : q11EdgeS003G015082P06LogP3 = N3.frac (442763892547426035515337218636432893613998884253814051289390625) (104823289585774600197417788972324938099124691278888820995833811579706236449) := rfl
  have hBridge3 : q11EdgeS003G015082P06LogY = N3.frac (-27607602895) (2171415652657) := rfl
  have hInt4 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27607602895 : Int) * (-27607602895 : Int) * (4715045936603825271159649 : Int) = (762179737608012381025 : Int) * 2171415652657 * 2171415652657 := rfl
  have hBridge8 : (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogY) = N3.frac (762179737608012381025) (4715045936603825271159649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P06LogY ^ 2) = (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogY) := pow_two q11EdgeS003G015082P06LogY
  have hBridge10 : (q11EdgeS003G015082P06LogY ^ 2) = N3.frac (762179737608012381025) (4715045936603825271159649) := hBridge9.trans hBridge8
  have hInt11 : (104823289585774600197417788972324938099124691278888820995833811579706236449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (494246625622852603330836302656268094929081910611184273649091222974946792773955449773096023621846401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (442763892547426035515337218636432893613998884253814051289390625 : Int) * (762179737608012381025 : Int) * (494246625622852603330836302656268094929081910611184273649091222974946792773955449773096023621846401 : Int) = (337465667444099364315690137355384316681805216577743413745507119214829490227562890625 : Int) * 104823289585774600197417788972324938099124691278888820995833811579706236449 * 4715045936603825271159649 := rfl
  have hBridge15 : (q11EdgeS003G015082P06LogP3 * (q11EdgeS003G015082P06LogY ^ 2)) = N3.frac (337465667444099364315690137355384316681805216577743413745507119214829490227562890625) (494246625622852603330836302656268094929081910611184273649091222974946792773955449773096023621846401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (494246625622852603330836302656268094929081910611184273649091222974946792773955449773096023621846401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (494246625622852603330836302656268094929081910611184273649091222974946792773955449773096023621846401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (337465667444099364315690137355384316681805216577743413745507119214829490227562890625 : Int) * 494246625622852603330836302656268094929081910611184273649091222974946792773955449773096023621846401 = (337465667444099364315690137355384316681805216577743413745507119214829490227562890625 : Int) * 494246625622852603330836302656268094929081910611184273649091222974946792773955449773096023621846401 := rfl
  have hBridge19 : (q11EdgeS003G015082P06LogP3 * (q11EdgeS003G015082P06LogY ^ 2)) = q11EdgeS003G015082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P06LogY ^ 2) 3 q11EdgeS003G015082P06LogP3 q11EdgeS003G015082P06LogP4 q11EdgeS003G015082P06LogP3_exact hBridge19
theorem q11EdgeS003G015082P06LogP5_exact : (q11EdgeS003G015082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G015082P06LogP5 := by
  have hBridge1 : q11EdgeS003G015082P06LogP5 = N3.frac (257209493864256419672877574447292374202019527646099532168732376067703884311384960970169747836837900390625) (2330395543823183238798540268854063414299053657990356841159588578595558329805445248111730300036682682424585147679403827073249) := rfl
  have hBridge2 : q11EdgeS003G015082P06LogP4 = N3.frac (337465667444099364315690137355384316681805216577743413745507119214829490227562890625) (494246625622852603330836302656268094929081910611184273649091222974946792773955449773096023621846401) := rfl
  have hBridge3 : q11EdgeS003G015082P06LogY = N3.frac (-27607602895) (2171415652657) := rfl
  have hInt4 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27607602895 : Int) * (-27607602895 : Int) * (4715045936603825271159649 : Int) = (762179737608012381025 : Int) * 2171415652657 * 2171415652657 := rfl
  have hBridge8 : (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogY) = N3.frac (762179737608012381025) (4715045936603825271159649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P06LogY ^ 2) = (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogY) := pow_two q11EdgeS003G015082P06LogY
  have hBridge10 : (q11EdgeS003G015082P06LogY ^ 2) = N3.frac (762179737608012381025) (4715045936603825271159649) := hBridge9.trans hBridge8
  have hInt11 : (494246625622852603330836302656268094929081910611184273649091222974946792773955449773096023621846401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2330395543823183238798540268854063414299053657990356841159588578595558329805445248111730300036682682424585147679403827073249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (337465667444099364315690137355384316681805216577743413745507119214829490227562890625 : Int) * (762179737608012381025 : Int) * (2330395543823183238798540268854063414299053657990356841159588578595558329805445248111730300036682682424585147679403827073249 : Int) = (257209493864256419672877574447292374202019527646099532168732376067703884311384960970169747836837900390625 : Int) * 494246625622852603330836302656268094929081910611184273649091222974946792773955449773096023621846401 * 4715045936603825271159649 := rfl
  have hBridge15 : (q11EdgeS003G015082P06LogP4 * (q11EdgeS003G015082P06LogY ^ 2)) = N3.frac (257209493864256419672877574447292374202019527646099532168732376067703884311384960970169747836837900390625) (2330395543823183238798540268854063414299053657990356841159588578595558329805445248111730300036682682424585147679403827073249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2330395543823183238798540268854063414299053657990356841159588578595558329805445248111730300036682682424585147679403827073249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2330395543823183238798540268854063414299053657990356841159588578595558329805445248111730300036682682424585147679403827073249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (257209493864256419672877574447292374202019527646099532168732376067703884311384960970169747836837900390625 : Int) * 2330395543823183238798540268854063414299053657990356841159588578595558329805445248111730300036682682424585147679403827073249 = (257209493864256419672877574447292374202019527646099532168732376067703884311384960970169747836837900390625 : Int) * 2330395543823183238798540268854063414299053657990356841159588578595558329805445248111730300036682682424585147679403827073249 := rfl
  have hBridge19 : (q11EdgeS003G015082P06LogP4 * (q11EdgeS003G015082P06LogY ^ 2)) = q11EdgeS003G015082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P06LogY ^ 2) 4 q11EdgeS003G015082P06LogP4 q11EdgeS003G015082P06LogP5 q11EdgeS003G015082P06LogP4_exact hBridge19
theorem q11EdgeS003G015082P06LogP6_exact : (q11EdgeS003G015082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G015082P06LogP6 := by
  have hBridge1 : q11EdgeS003G015082P06LogP6 = N3.frac (196039864543748628433477129591883167784425763253063547871838272122717194767260180962805555886487032212058414789090683837890625) (10987922039583161753838646130818712751813203094725959671208313807383398897653367252655008271127858647801969688378321263171063103008874855863896129601) := rfl
  have hBridge2 : q11EdgeS003G015082P06LogP5 = N3.frac (257209493864256419672877574447292374202019527646099532168732376067703884311384960970169747836837900390625) (2330395543823183238798540268854063414299053657990356841159588578595558329805445248111730300036682682424585147679403827073249) := rfl
  have hBridge3 : q11EdgeS003G015082P06LogY = N3.frac (-27607602895) (2171415652657) := rfl
  have hInt4 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27607602895 : Int) * (-27607602895 : Int) * (4715045936603825271159649 : Int) = (762179737608012381025 : Int) * 2171415652657 * 2171415652657 := rfl
  have hBridge8 : (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogY) = N3.frac (762179737608012381025) (4715045936603825271159649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P06LogY ^ 2) = (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogY) := pow_two q11EdgeS003G015082P06LogY
  have hBridge10 : (q11EdgeS003G015082P06LogY ^ 2) = N3.frac (762179737608012381025) (4715045936603825271159649) := hBridge9.trans hBridge8
  have hInt11 : (2330395543823183238798540268854063414299053657990356841159588578595558329805445248111730300036682682424585147679403827073249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10987922039583161753838646130818712751813203094725959671208313807383398897653367252655008271127858647801969688378321263171063103008874855863896129601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (257209493864256419672877574447292374202019527646099532168732376067703884311384960970169747836837900390625 : Int) * (762179737608012381025 : Int) * (10987922039583161753838646130818712751813203094725959671208313807383398897653367252655008271127858647801969688378321263171063103008874855863896129601 : Int) = (196039864543748628433477129591883167784425763253063547871838272122717194767260180962805555886487032212058414789090683837890625 : Int) * 2330395543823183238798540268854063414299053657990356841159588578595558329805445248111730300036682682424585147679403827073249 * 4715045936603825271159649 := rfl
  have hBridge15 : (q11EdgeS003G015082P06LogP5 * (q11EdgeS003G015082P06LogY ^ 2)) = N3.frac (196039864543748628433477129591883167784425763253063547871838272122717194767260180962805555886487032212058414789090683837890625) (10987922039583161753838646130818712751813203094725959671208313807383398897653367252655008271127858647801969688378321263171063103008874855863896129601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10987922039583161753838646130818712751813203094725959671208313807383398897653367252655008271127858647801969688378321263171063103008874855863896129601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10987922039583161753838646130818712751813203094725959671208313807383398897653367252655008271127858647801969688378321263171063103008874855863896129601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (196039864543748628433477129591883167784425763253063547871838272122717194767260180962805555886487032212058414789090683837890625 : Int) * 10987922039583161753838646130818712751813203094725959671208313807383398897653367252655008271127858647801969688378321263171063103008874855863896129601 = (196039864543748628433477129591883167784425763253063547871838272122717194767260180962805555886487032212058414789090683837890625 : Int) * 10987922039583161753838646130818712751813203094725959671208313807383398897653367252655008271127858647801969688378321263171063103008874855863896129601 := rfl
  have hBridge19 : (q11EdgeS003G015082P06LogP5 * (q11EdgeS003G015082P06LogY ^ 2)) = q11EdgeS003G015082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P06LogY ^ 2) 5 q11EdgeS003G015082P06LogP5 q11EdgeS003G015082P06LogP6 q11EdgeS003G015082P06LogP5_exact hBridge19
def q11EdgeS003G015082P06LogPositive : QI := ⟨((734163269341 : Rat) / 1099511627776), ((734163269343 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G015082P06LogPositive_exact : logPos q11EdgeS003G015082P06LogArgument q11EdgeS003G015082P06LogK = q11EdgeS003G015082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G015082P06LogArgument q11EdgeS003G015082P06LogK q11EdgeS003G015082P06LogDown q11EdgeS003G015082P06LogUp q11EdgeS003G015082P06LogY q11EdgeS003G015082P06LogH0 q11EdgeS003G015082P06LogP6 q11EdgeS003G015082P06LogPositive
    q11EdgeS003G015082P06LogDown_exact q11EdgeS003G015082P06LogUp_exact q11EdgeS003G015082P06LogY_exact q11EdgeS003G015082P06LogH0_exact q11EdgeS003G015082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P06LogDown = N3.frac (1071904024881) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G015082P06LogUp = N3.frac (535952012441) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G015082P06LogY = N3.frac (-27607602895) (2171415652657) := rfl
  have hBridge7 : q11EdgeS003G015082P06LogH0 = N3.frac (1615051139110664214719538174525245644629011806706335081040953787828070605162351485093201974674051380358908323709137531240462332) (1614964111869465984487388406315865946109244184987317290923594884966721922555173556941429097925421098920237507341826852161761557) := rfl
  have hBridge8 : q11EdgeS003G015082P06LogP6 = N3.frac (196039864543748628433477129591883167784425763253063547871838272122717194767260180962805555886487032212058414789090683837890625) (10987922039583161753838646130818712751813203094725959671208313807383398897653367252655008271127858647801969688378321263171063103008874855863896129601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1071904024881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1071904024880 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G015082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2171415652657 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2171415652656 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-27607602895 : Int) * 1 < (0 : Int) * 2171415652657 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27607602894 rfl
  have hBridge16 : q11EdgeS003G015082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G015082P06LogY) = N3.frac (27607602895) (2171415652657) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-27607602895) (2171415652657))
  have hInt18 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1614964111869465984487388406315865946109244184987317290923594884966721922555173556941429097925421098920237507341826852161761557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3506758350992668841095743533885821154264925251765217616538398929460681321190971998237881417394019020223445684990103783381519322631967506949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-27607602895 : Int) * (1615051139110664214719538174525245644629011806706335081040953787828070605162351485093201974674051380358908323709137531240462332 : Int) * (3506758350992668841095743533885821154264925251765217616538398929460681321190971998237881417394019020223445684990103783381519322631967506949 : Int) = (-44587690503684621099664023720086186909246047555814996798186295406403457801344536804866632180831057569775343576671982445427340818061651140 : Int) * 2171415652657 * 1614964111869465984487388406315865946109244184987317290923594884966721922555173556941429097925421098920237507341826852161761557 := rfl
  have hBridge22 : (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogH0) = N3.frac (-44587690503684621099664023720086186909246047555814996798186295406403457801344536804866632180831057569775343576671982445427340818061651140) (3506758350992668841095743533885821154264925251765217616538398929460681321190971998237881417394019020223445684990103783381519322631967506949) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3506758350992668841095743533885821154264925251765217616538398929460681321190971998237881417394019020223445684990103783381519322631967506949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3506758350992668841095743533885821154264925251765217616538398929460681321190971998237881417394019020223445684990103783381519322631967506949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-44587690503684621099664023720086186909246047555814996798186295406403457801344536804866632180831057569775343576671982445427340818061651140 : Int) * (3506758350992668841095743533885821154264925251765217616538398929460681321190971998237881417394019020223445684990103783381519322631967506949 : Int) = (-89175381007369242199328047440172373818492095111629993596372590812806915602689073609733264361662115139550687153343964890854681636123302280 : Int) * 1 * 3506758350992668841095743533885821154264925251765217616538398929460681321190971998237881417394019020223445684990103783381519322631967506949 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogH0)) = N3.frac (-89175381007369242199328047440172373818492095111629993596372590812806915602689073609733264361662115139550687153343964890854681636123302280) (3506758350992668841095743533885821154264925251765217616538398929460681321190971998237881417394019020223445684990103783381519322631967506949) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10987922039583161753838646130818712751813203094725959671208313807383398897653367252655008271127858647801969688378321263171063103008874855863896129601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23859345906925705767939144563220982951727074858084061914017461857863887702774960798677585801110832395211755509380143373598614645256547615608938817820411671999857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27607602895 : Int) * (196039864543748628433477129591883167784425763253063547871838272122717194767260180962805555886487032212058414789090683837890625 : Int) * (23859345906925705767939144563220982951727074858084061914017461857863887702774960798677585801110832395211755509380143373598614645256547615608938817820411671999857 : Int) = (5412190731913402488492342517837163911427083437497861821845533370426925021522891023166974552013863681877582146040410777540478929443359375 : Int) * 2171415652657 * 10987922039583161753838646130818712751813203094725959671208313807383398897653367252655008271127858647801969688378321263171063103008874855863896129601 := rfl
  have hBridge32 : ((-q11EdgeS003G015082P06LogY) * q11EdgeS003G015082P06LogP6) = N3.frac (5412190731913402488492342517837163911427083437497861821845533370426925021522891023166974552013863681877582146040410777540478929443359375) (23859345906925705767939144563220982951727074858084061914017461857863887702774960798677585801110832395211755509380143373598614645256547615608938817820411671999857) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2171415652657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-27607602895 : Int) * (-27607602895 : Int) * (4715045936603825271159649 : Int) = (762179737608012381025 : Int) * 2171415652657 * 2171415652657 := rfl
  have hBridge37 : (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogY) = N3.frac (762179737608012381025) (4715045936603825271159649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G015082P06LogY ^ 2) = (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogY) := pow_two q11EdgeS003G015082P06LogY
  have hBridge39 : (q11EdgeS003G015082P06LogY ^ 2) = N3.frac (762179737608012381025) (4715045936603825271159649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4715045936603825271159649 - (762179737608012381025 : Int) * 1) * (4715045936603825271159649 : Int) = (4714283756866217258778624 : Int) * 1 * 4715045936603825271159649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G015082P06LogY ^ 2)) = N3.frac (4714283756866217258778624) (4715045936603825271159649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (23859345906925705767939144563220982951727074858084061914017461857863887702774960798677585801110832395211755509380143373598614645256547615608938817820411671999857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4715045936603825271159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (23855489081298268107735824499941227546025173930166014290085729648204773401198238075108166784378466916096101479266868139850157175598712536919798208547549486252032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4714283756866217258778624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5412190731913402488492342517837163911427083437497861821845533370426925021522891023166974552013863681877582146040410777540478929443359375 : Int) * 4715045936603825271159649 * (23855489081298268107735824499941227546025173930166014290085729648204773401198238075108166784378466916096101479266868139850157175598712536919798208547549486252032 : Int) = (5412190731913402488492342517837163911427083437497861821845533370426925021522891023166974552013863681877582146040410777540478929443359375 : Int) * 23859345906925705767939144563220982951727074858084061914017461857863887702774960798677585801110832395211755509380143373598614645256547615608938817820411671999857 * (4714283756866217258778624 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G015082P06LogY) * q11EdgeS003G015082P06LogP6) / ((1 : Rat) - (q11EdgeS003G015082P06LogY ^ 2))) = N3.frac (5412190731913402488492342517837163911427083437497861821845533370426925021522891023166974552013863681877582146040410777540478929443359375) (23855489081298268107735824499941227546025173930166014290085729648204773401198238075108166784378466916096101479266868139850157175598712536919798208547549486252032) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (23855489081298268107735824499941227546025173930166014290085729648204773401198238075108166784378466916096101479266868139850157175598712536919798208547549486252032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (11927744540649134053867912249970613773012586965083007145042864824102386700599119037554083392189233458048050739633434069925078587799356268459899104273774743126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5412190731913402488492342517837163911427083437497861821845533370426925021522891023166974552013863681877582146040410777540478929443359375 : Int) * (11927744540649134053867912249970613773012586965083007145042864824102386700599119037554083392189233458048050739633434069925078587799356268459899104273774743126016 : Int) = (5412190731913402488492342517837163911427083437497861821845533370426925021522891023166974552013863681877582146040410777540478929443359375 : Int) * 1 * 23855489081298268107735824499941227546025173930166014290085729648204773401198238075108166784378466916096101479266868139850157175598712536919798208547549486252032 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G015082P06LogY) * q11EdgeS003G015082P06LogP6) / ((1 : Rat) - (q11EdgeS003G015082P06LogY ^ 2)))) = N3.frac (5412190731913402488492342517837163911427083437497861821845533370426925021522891023166974552013863681877582146040410777540478929443359375) (11927744540649134053867912249970613773012586965083007145042864824102386700599119037554083392189233458048050739633434069925078587799356268459899104273774743126016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G015082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G015082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G015082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G015082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((535952012441 : Int) * 1099511627776 - (1071904024881 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G015082P06LogUp - q11EdgeS003G015082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1071904024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1071904024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1071904024881 : Int) = (1 : Int) * 1099511627776 * (1071904024881 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G015082P06LogUp - q11EdgeS003G015082P06LogDown) / q11EdgeS003G015082P06LogDown) = N3.frac (1) (1071904024881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3506758350992668841095743533885821154264925251765217616538398929460681321190971998237881417394019020223445684990103783381519322631967506949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11927744540649134053867912249970613773012586965083007145042864824102386700599119037554083392189233458048050739633434069925078587799356268459899104273774743126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (306145443209994440715943081082579086840656398770463850056100197151961258648710721963888140399523658756566635650591474461410350420183477557137410343026885073567744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-89175381007369242199328047440172373818492095111629993596372590812806915602689073609733264361662115139550687153343964890854681636123302280 : Int) * 11927744540649134053867912249970613773012586965083007145042864824102386700599119037554083392189233458048050739633434069925078587799356268459899104273774743126016 - (5412190731913402488492342517837163911427083437497861821845533370426925021522891023166974552013863681877582146040410777540478929443359375 : Int) * 3506758350992668841095743533885821154264925251765217616538398929460681321190971998237881417394019020223445684990103783381519322631967506949) * (306145443209994440715943081082579086840656398770463850056100197151961258648710721963888140399523658756566635650591474461410350420183477557137410343026885073567744 : Int) = (-7785149077692536831130966372068113615604734464673259157727138691812964213350235878002498926187569201981418850766168746241788332505031512657443538313478275010305 : Int) * 3506758350992668841095743533885821154264925251765217616538398929460681321190971998237881417394019020223445684990103783381519322631967506949 * 11927744540649134053867912249970613773012586965083007145042864824102386700599119037554083392189233458048050739633434069925078587799356268459899104273774743126016 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082P06LogY) * q11EdgeS003G015082P06LogP6) / ((1 : Rat) - (q11EdgeS003G015082P06LogY ^ 2))))) = N3.frac (-7785149077692536831130966372068113615604734464673259157727138691812964213350235878002498926187569201981418850766168746241788332505031512657443538313478275010305) (306145443209994440715943081082579086840656398770463850056100197151961258648710721963888140399523658756566635650591474461410350420183477557137410343026885073567744) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G015082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (306145443209994440715943081082579086840656398770463850056100197151961258648710721963888140399523658756566635650591474461410350420183477557137410343026885073567744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (145981523137089939458819904843606513424232673058731007602739428115826253246646271688407964896928624513896291566177117567734885416118372706001954242242281472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7785149077692536831130966372068113615604734464673259157727138691812964213350235878002498926187569201981418850766168746241788332505031512657443538313478275010305 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 306145443209994440715943081082579086840656398770463850056100197151961258648710721963888140399523658756566635650591474461410350420183477557137410343026885073567744) * (145981523137089939458819904843606513424232673058731007602739428115826253246646271688407964896928624513896291566177117567734885416118372706001954242242281472000000000000000000000 : Int) = (97474432813925725217641401354966897533758365536400740616564690419096532531196527876605854008379521791841060750191880888307552886206451955271565731096659807791497499194388018699 : Int) * 306145443209994440715943081082579086840656398770463850056100197151961258648710721963888140399523658756566635650591474461410350420183477557137410343026885073567744 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082P06LogY) * q11EdgeS003G015082P06LogP6) / ((1 : Rat) - (q11EdgeS003G015082P06LogY ^ 2))))) + ((q11EdgeS003G015082P06LogK : Rat) * L2.lo)) = N3.frac (97474432813925725217641401354966897533758365536400740616564690419096532531196527876605854008379521791841060750191880888307552886206451955271565731096659807791497499194388018699) (145981523137089939458819904843606513424232673058731007602739428115826253246646271688407964896928624513896291566177117567734885416118372706001954242242281472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3506758350992668841095743533885821154264925251765217616538398929460681321190971998237881417394019020223445684990103783381519322631967506949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (11927744540649134053867912249970613773012586965083007145042864824102386700599119037554083392189233458048050739633434069925078587799356268459899104273774743126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (918436329629983322147829243247737260521969196311391550168300591455883775946132165891664421198570976269699906951774423384231051260550432671412231029080655220703232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-89175381007369242199328047440172373818492095111629993596372590812806915602689073609733264361662115139550687153343964890854681636123302280 : Int) * 11927744540649134053867912249970613773012586965083007145042864824102386700599119037554083392189233458048050739633434069925078587799356268459899104273774743126016 + (5412190731913402488492342517837163911427083437497861821845533370426925021522891023166974552013863681877582146040410777540478929443359375 : Int) * 3506758350992668841095743533885821154264925251765217616538398929460681321190971998237881417394019020223445684990103783381519322631967506949) * (918436329629983322147829243247737260521969196311391550168300591455883775946132165891664421198570976269699906951774423384231051260550432671412231029080655220703232 : Int) = (-23355447233077610493392065638831626182830975573272030549939056304589517969330143421868451032109393080726688838217496103718355849864604314712589381185300547687165 : Int) * 3506758350992668841095743533885821154264925251765217616538398929460681321190971998237881417394019020223445684990103783381519322631967506949 * 11927744540649134053867912249970613773012586965083007145042864824102386700599119037554083392189233458048050739633434069925078587799356268459899104273774743126016 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082P06LogY) * q11EdgeS003G015082P06LogP6) / ((1 : Rat) - (q11EdgeS003G015082P06LogY ^ 2))))) = N3.frac (-23355447233077610493392065638831626182830975573272030549939056304589517969330143421868451032109393080726688838217496103718355849864604314712589381185300547687165) (918436329629983322147829243247737260521969196311391550168300591455883775946132165891664421198570976269699906951774423384231051260550432671412231029080655220703232) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (918436329629983322147829243247737260521969196311391550168300591455883775946132165891664421198570976269699906951774423384231051260550432671412231029080655220703232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1071904024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (918436329629983322147829243247737260521969196311391550168300591455883775946132165891664421198570976269699906951774423384231051260550432671412231029080655220703232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-23355447233077610493392065638831626182830975573272030549939056304589517969330143421868451032109393080726688838217496103718355849864604314712589381185300547687165 : Int) * 1071904024881 + (1 : Int) * 918436329629983322147829243247737260521969196311391550168300591455883775946132165891664421198570976269699906951774423384231051260550432671412231029080655220703232) * (918436329629983322147829243247737260521969196311391550168300591455883775946132165891664421198570976269699906951774423384231051260550432671412231029080655220703232 : Int) = (-23355447232220783475010503224850360303629236499527087623647647184825294417032327972701187942167577880525675519796921564086579774016384224031906823376625974039293 : Int) * 918436329629983322147829243247737260521969196311391550168300591455883775946132165891664421198570976269699906951774423384231051260550432671412231029080655220703232 * 1071904024881 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082P06LogY) * q11EdgeS003G015082P06LogP6) / ((1 : Rat) - (q11EdgeS003G015082P06LogY ^ 2))))) + ((q11EdgeS003G015082P06LogUp - q11EdgeS003G015082P06LogDown) / q11EdgeS003G015082P06LogDown)) = N3.frac (-23355447232220783475010503224850360303629236499527087623647647184825294417032327972701187942167577880525675519796921564086579774016384224031906823376625974039293) (918436329629983322147829243247737260521969196311391550168300591455883775946132165891664421198570976269699906951774423384231051260550432671412231029080655220703232) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G015082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (918436329629983322147829243247737260521969196311391550168300591455883775946132165891664421198570976269699906951774423384231051260550432671412231029080655220703232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (437944569411269818376459714530819540272698019176193022808218284347478759739938815065223894690785873541688874698531352703204656248355118118005862726726844416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-23355447232220783475010503224850360303629236499527087623647647184825294417032327972701187942167577880525675519796921564086579774016384224031906823376625974039293 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 918436329629983322147829243247737260521969196311391550168300591455883775946132165891664421198570976269699906951774423384231051260550432671412231029080655220703232) * (437944569411269818376459714530819540272698019176193022808218284347478759739938815065223894690785873541688874698531352703204656248355118118005862726726844416000000000000000000000 : Int) = (292423298442185742613879267036484995439282449503861467870037726884981338475121623392677952026598288796291083410672839077442344942899410309805716844142354112315987549457840119263 : Int) * 918436329629983322147829243247737260521969196311391550168300591455883775946132165891664421198570976269699906951774423384231051260550432671412231029080655220703232 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082P06LogY) * q11EdgeS003G015082P06LogP6) / ((1 : Rat) - (q11EdgeS003G015082P06LogY ^ 2))))) + ((q11EdgeS003G015082P06LogUp - q11EdgeS003G015082P06LogDown) / q11EdgeS003G015082P06LogDown)) + ((q11EdgeS003G015082P06LogK : Rat) * L2.hi)) = N3.frac (292423298442185742613879267036484995439282449503861467870037726884981338475121623392677952026598288796291083410672839077442344942899410309805716844142354112315987549457840119263) (437944569411269818376459714530819540272698019176193022808218284347478759739938815065223894690785873541688874698531352703204656248355118118005862726726844416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (145981523137089939458819904843606513424232673058731007602739428115826253246646271688407964896928624513896291566177117567734885416118372706001954242242281472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (734163269341 : Int) * 145981523137089939458819904843606513424232673058731007602739428115826253246646271688407964896928624513896291566177117567734885416118372706001954242242281472000000000000000000000 ≤ (97474432813925725217641401354966897533758365536400740616564690419096532531196527876605854008379521791841060750191880888307552886206451955271565731096659807791497499194388018699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77037764963207497540706293042396254915670649252695138666682411576789400036143850610499286683330638877620769250172826592577163239041441506590274755074752999854819083889015783424 rfl
  have hInt115 : (97474432813925725217641401354966897533758365536400740616564690419096532531196527876605854008379521791841060750191880888307552886206451955271565731096659807791497499194388018699 : Int) * 1099511627776 < ((734163269341 : Int)+1) * 145981523137089939458819904843606513424232673058731007602739428115826253246646271688407964896928624513896291566177117567734885416118372706001954242242281472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68943758173882441918113611801210258508562023806035868936057016539036853210502421077908678213597985636275522316004290975157722177076931199411679487167528472145180916110984216575 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082P06LogY) * q11EdgeS003G015082P06LogP6) / ((1 : Rat) - (q11EdgeS003G015082P06LogY ^ 2))))) + ((q11EdgeS003G015082P06LogK : Rat) * L2.lo))) = N3.frac (734163269341) 1099511627776 := root129_rdn_cert (734163269341 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (437944569411269818376459714530819540272698019176193022808218284347478759739938815065223894690785873541688874698531352703204656248355118118005862726726844416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((734163269343 : Int)-1) * 437944569411269818376459714530819540272698019176193022808218284347478759739938815065223894690785873541688874698531352703204656248355118118005862726726844416000000000000000000000 < (292423298442185742613879267036484995439282449503861467870037726884981338475121623392677952026598288796291083410672839077442344942899410309805716844142354112315987549457840119263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 242392849773547397720899611623970245937966977258795203309557988587387656728677177105449479830472011520720638955494979148150575431237844636462641651622305501339095816019103449087 rfl
  have hInt119 : (292423298442185742613879267036484995439282449503861467870037726884981338475121623392677952026598288796291083410672839077442344942899410309805716844142354112315987549457840119263 : Int) * 1099511627776 ≤ (734163269343 : Int) * 437944569411269818376459714530819540272698019176193022808218284347478759739938815065223894690785873541688874698531352703204656248355118118005862726726844416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195551719637722420655560102906849294334731041917397819498660295760091103011261637959774414860313862020968235743036373555054080817117273481543221075104538914660904183980896550912 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082P06LogY) * q11EdgeS003G015082P06LogP6) / ((1 : Rat) - (q11EdgeS003G015082P06LogY ^ 2))))) + ((q11EdgeS003G015082P06LogUp - q11EdgeS003G015082P06LogDown) / q11EdgeS003G015082P06LogDown)) + ((q11EdgeS003G015082P06LogK : Rat) * L2.hi))) = N3.frac (734163269343) 1099511627776 := root129_rup_cert (734163269343 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G015082P06LogPositive.lo = N3.frac (734163269341) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G015082P06LogPositive.hi = N3.frac (734163269343) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (734163269341 : Int) * 1099511627776 = (734163269341 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082P06LogY) * q11EdgeS003G015082P06LogP6) / ((1 : Rat) - (q11EdgeS003G015082P06LogY ^ 2))))) + ((q11EdgeS003G015082P06LogK : Rat) * L2.lo))) = q11EdgeS003G015082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (734163269343 : Int) * 1099511627776 = (734163269343 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G015082P06LogY * q11EdgeS003G015082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082P06LogY) * q11EdgeS003G015082P06LogP6) / ((1 : Rat) - (q11EdgeS003G015082P06LogY ^ 2))))) + ((q11EdgeS003G015082P06LogUp - q11EdgeS003G015082P06LogDown) / q11EdgeS003G015082P06LogDown)) + ((q11EdgeS003G015082P06LogK : Rat) * L2.hi))) = q11EdgeS003G015082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G015082P06LogValue : QI := ⟨((734163269341 : Rat) / 1099511627776), ((734163269343 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G015082P06LogValue_exact : logI q11EdgeS003G015082P06LogArgument = q11EdgeS003G015082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G015082P06LogArgument q11EdgeS003G015082P06LogK q11EdgeS003G015082P06LogPositive q11EdgeS003G015082P06LogValue q11EdgeS003G015082P06LogK_exact q11EdgeS003G015082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P06LogArgument = N3.frac (50201100984084965514218518245895568738288161) (25747031906735761170500941393434354025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25747031906735761170500941393434354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25747031906735761170500941393434354024999999 rfl
  have hInt7 : (0 : Int) * 25747031906735761170500941393434354025000000 < (50201100984084965514218518245895568738288161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50201100984084965514218518245895568738288160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G015082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082P06LogPositive.lo = N3.frac (734163269341) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G015082P06LogPositive.hi = N3.frac (734163269343) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G015082P06LogValue.lo = N3.frac (734163269341) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G015082P06LogValue.hi = N3.frac (734163269343) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (734163269341 : Int) * 1099511627776 = (734163269341 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G015082P06LogPositive.lo = q11EdgeS003G015082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (734163269343 : Int) * 1099511627776 = (734163269343 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G015082P06LogPositive.hi = q11EdgeS003G015082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G015082P06AtanMagnitude : Rat := ((6946708852257589876881 : Rat) / 1394394888850000000000)
def q11EdgeS003G015082P06AtanReduced : Rat := ((1394394888850000000000 : Rat) / 6946708852257589876881)
def q11EdgeS003G015082P06AtanRatio : Rat := ((-1369129296857589876881 : Rat) / 29181230297880359507524)
def q11EdgeS003G015082P06AtanDown : Rat := ((-25793524921 : Rat) / 549755813888)
def q11EdgeS003G015082P06AtanUp : Rat := ((-51587049841 : Rat) / 1099511627776)
def q11EdgeS003G015082P06AtanIndex : Nat := 1
theorem q11EdgeS003G015082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G015082P06AtanArgument = q11EdgeS003G015082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G015082P06AtanArgument = N3.frac (6946708852257589876881) (1394394888850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt5 : (0 : Int) * 1394394888850000000000 ≤ (6946708852257589876881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6946708852257589876881 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G015082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G015082P06AtanMagnitude = N3.frac (6946708852257589876881) (1394394888850000000000) := rfl
  have hInt8 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6946708852257589876881 : Int) * 1394394888850000000000 = (6946708852257589876881 : Int) * 1394394888850000000000 := rfl
  have hBridge11 : q11EdgeS003G015082P06AtanArgument = q11EdgeS003G015082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G015082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G015082P06AtanMagnitude = q11EdgeS003G015082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G015082P06AtanMagnitude = N3.frac (6946708852257589876881) (1394394888850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt5 : (1 : Int) * 1394394888850000000000 < (6946708852257589876881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5552313963407589876880 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G015082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6946708852257589876881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6946708852257589876881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1394394888850000000000 * (6946708852257589876881 : Int) = (1394394888850000000000 : Int) * 1 * (6946708852257589876881 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G015082P06AtanMagnitude) = N3.frac (1394394888850000000000) (6946708852257589876881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G015082P06AtanReduced = N3.frac (1394394888850000000000) (6946708852257589876881) := rfl
  have hInt14 : (6946708852257589876881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6946708852257589876881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1394394888850000000000 : Int) * 6946708852257589876881 = (1394394888850000000000 : Int) * 6946708852257589876881 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G015082P06AtanMagnitude) = q11EdgeS003G015082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G015082P06AtanIndex_exact : atIdx q11EdgeS003G015082P06AtanReduced = q11EdgeS003G015082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G015082P06AtanReduced = N3.frac (1394394888850000000000) (6946708852257589876881) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6946708852257589876881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6946708852257589876880 rfl
  have hInt12 : (1 : Int) * 6946708852257589876881 ≤ (1394394888850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4208450258542410123119 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G015082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (6946708852257589876881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6946708852257589876880 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1394394888850000000000 : Int) * 8 < (3 : Int) * 6946708852257589876881 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9684967445972769630642 rfl
  have hBridge25 : q11EdgeS003G015082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G015082P06AtanIndex]
theorem q11EdgeS003G015082P06AtanRatio_exact : (q11EdgeS003G015082P06AtanReduced - (q11EdgeS003G015082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G015082P06AtanReduced * ((q11EdgeS003G015082P06AtanIndex : Rat) / 4)) = q11EdgeS003G015082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G015082P06AtanReduced = N3.frac (1394394888850000000000) (6946708852257589876881) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G015082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G015082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G015082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G015082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6946708852257589876881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27786835409030359507524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1394394888850000000000 : Int) * 4 - (1 : Int) * 6946708852257589876881) * (27786835409030359507524 : Int) = (-1369129296857589876881 : Int) * 6946708852257589876881 * 4 := rfl
  have hBridge16 : (q11EdgeS003G015082P06AtanReduced - ((q11EdgeS003G015082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1369129296857589876881) (27786835409030359507524) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6946708852257589876881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6946708852257589876881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1394394888850000000000 : Int) * (1 : Int) * (6946708852257589876881 : Int) = (348598722212500000000 : Int) * 6946708852257589876881 * 4 := rfl
  have hBridge22 : (q11EdgeS003G015082P06AtanReduced * ((q11EdgeS003G015082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (348598722212500000000) (6946708852257589876881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6946708852257589876881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6946708852257589876881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6946708852257589876881 + (348598722212500000000 : Int) * 1) * (6946708852257589876881 : Int) = (7295307574470089876881 : Int) * 1 * 6946708852257589876881 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G015082P06AtanReduced * ((q11EdgeS003G015082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7295307574470089876881) (6946708852257589876881) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (27786835409030359507524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6946708852257589876881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29181230297880359507524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7295307574470089876881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1369129296857589876881 : Int) * 6946708852257589876881 * (29181230297880359507524 : Int) = (-1369129296857589876881 : Int) * 27786835409030359507524 * (7295307574470089876881 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G015082P06AtanReduced - ((q11EdgeS003G015082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082P06AtanReduced * ((q11EdgeS003G015082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1369129296857589876881) (29181230297880359507524) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G015082P06AtanRatio = N3.frac (-1369129296857589876881) (29181230297880359507524) := rfl
  have hInt35 : (29181230297880359507524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29181230297880359507524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1369129296857589876881 : Int) * 29181230297880359507524 = (-1369129296857589876881 : Int) * 29181230297880359507524 := rfl
  have hBridge38 : ((q11EdgeS003G015082P06AtanReduced - ((q11EdgeS003G015082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082P06AtanReduced * ((q11EdgeS003G015082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G015082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G015082P06AtanDown_exact : rdn q11EdgeS003G015082P06AtanRatio = q11EdgeS003G015082P06AtanDown := by
  have hBridge1 : q11EdgeS003G015082P06AtanRatio = N3.frac (-1369129296857589876881) (29181230297880359507524) := rfl
  have hInt2 : 0 < (29181230297880359507524 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-51587049842 : Int) * 29181230297880359507524 ≤ (-1369129296857589876881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3935645677871422164552 rfl
  have hInt4 : (-1369129296857589876881 : Int) * 1099511627776 < ((-51587049842 : Int)+1) * 29181230297880359507524 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25245584620008937342971 rfl
  have hBridge5 : (rdn q11EdgeS003G015082P06AtanRatio) = N3.frac (-51587049842) 1099511627776 := root129_rdn_cert (-51587049842 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082P06AtanDown = N3.frac (-25793524921) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-51587049842 : Int) * 549755813888 = (-25793524921 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G015082P06AtanRatio) = q11EdgeS003G015082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G015082P06AtanUp_exact : rup q11EdgeS003G015082P06AtanRatio = q11EdgeS003G015082P06AtanUp := by
  have hBridge1 : q11EdgeS003G015082P06AtanRatio = N3.frac (-1369129296857589876881) (29181230297880359507524) := rfl
  have hInt2 : 0 < (29181230297880359507524 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-51587049841 : Int)-1) * 29181230297880359507524 < (-1369129296857589876881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3935645677871422164551 rfl
  have hInt4 : (-1369129296857589876881 : Int) * 1099511627776 ≤ (-51587049841 : Int) * 29181230297880359507524 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25245584620008937342972 rfl
  have hBridge5 : (rup q11EdgeS003G015082P06AtanRatio) = N3.frac (-51587049841) 1099511627776 := root129_rup_cert (-51587049841 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082P06AtanUp = N3.frac (-51587049841) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-51587049841 : Int) * 1099511627776 = (-51587049841 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G015082P06AtanRatio) = q11EdgeS003G015082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G015082P06AtanH0 : Rat := ((8731385813992426364434996154923011236727371024327542133320214415874947484645820352599152390747445765661075906936709786357 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G015082P06AtanH1 : Rat := ((9624264345130858315360693651859138054552843633479444779114405357633100798620981143921448853909883 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G015082P06AtanH2 : Rat := ((19101610339620668045897666634986267260373719416750091748044032805560368917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G015082P06AtanH3 : Rat := ((9027586385652726640065507207441490940022885409759 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G015082P06AtanH4 : Rat := ((3318558250589577997935815 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G015082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082P06AtanP1 : Rat := ((665305927850248056241 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G015082P06AtanP2 : Rat := ((442631977632679472197655037955598699050081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G015082P06AtanP3 : Rat := ((294485678575100060356627122169907773891497031460846703363605521 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G015082P06AtanP4 : Rat := ((195923067623016860572612482968896734901174552827287459623424123442201277891746106561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G015082P06AtanP5 : Rat := ((130348778292198126379135784647627428264336354967544082989490790890247282897833627711950300567969907097201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G015082P06AtanP6 : Rat := ((86721814885837146714664599152984402826081889675592621199673463094494461192376990224386667449193220854519322223103500901681441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G015082P06AtanH6_exact : hsum (-q11EdgeS003G015082P06AtanDown ^ 2) 6 0 = q11EdgeS003G015082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G015082P06AtanDown = N3.frac (-25793524921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25793524921 : Int) * (-25793524921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (665305927850248056241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanDown) = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P06AtanDown ^ 2) = (q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanDown) := pow_two q11EdgeS003G015082P06AtanDown
  have hBridge8 : (q11EdgeS003G015082P06AtanDown ^ 2) = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P06AtanDown ^ 2)) = N3.frac (-665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G015082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G015082P06AtanH5_exact : hsum (-q11EdgeS003G015082P06AtanDown ^ 2) 5 1 = q11EdgeS003G015082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G015082P06AtanDown = N3.frac (-25793524921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25793524921 : Int) * (-25793524921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (665305927850248056241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanDown) = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P06AtanDown ^ 2) = (q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanDown) := pow_two q11EdgeS003G015082P06AtanDown
  have hBridge8 : (q11EdgeS003G015082P06AtanDown ^ 2) = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P06AtanDown ^ 2)) = N3.frac (-665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-665305927850248056241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P06AtanDown ^ 2)) * q11EdgeS003G015082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082P06AtanDown ^ 2)) * q11EdgeS003G015082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082P06AtanDown ^ 2)) * q11EdgeS003G015082P06AtanH6)) = q11EdgeS003G015082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P06AtanDown ^ 2) 5 0 q11EdgeS003G015082P06AtanH6 q11EdgeS003G015082P06AtanH5 q11EdgeS003G015082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1804d297080df143 : q11EdgeS003G015082P06AtanH4 = N3.frac (3318558250589577997935815) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G015082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P06AtanH4_exact : hsum (-q11EdgeS003G015082P06AtanDown ^ 2) 4 2 = q11EdgeS003G015082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G015082P06AtanDown = N3.frac (-25793524921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25793524921 : Int) * (-25793524921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (665305927850248056241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanDown) = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P06AtanDown ^ 2) = (q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanDown) := pow_two q11EdgeS003G015082P06AtanDown
  have hBridge8 : (q11EdgeS003G015082P06AtanDown ^ 2) = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P06AtanDown ^ 2)) = N3.frac (-665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P06AtanH4 = N3.frac (3318558250589577997935815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1804d297080df143
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-665305927850248056241 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-665305927850248056241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P06AtanDown ^ 2)) * q11EdgeS003G015082P06AtanH5) = N3.frac (-665305927850248056241) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-665305927850248056241 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318558250589577997935815 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082P06AtanDown ^ 2)) * q11EdgeS003G015082P06AtanH5)) = N3.frac (3318558250589577997935815) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318558250589577997935815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318558250589577997935815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082P06AtanDown ^ 2)) * q11EdgeS003G015082P06AtanH5)) = q11EdgeS003G015082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P06AtanDown ^ 2) 4 1 q11EdgeS003G015082P06AtanH5 q11EdgeS003G015082P06AtanH4 q11EdgeS003G015082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_95a9f67288e3c1fd : q11EdgeS003G015082P06AtanH3 = N3.frac (9027586385652726640065507207441490940022885409759) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G015082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P06AtanH3_exact : hsum (-q11EdgeS003G015082P06AtanDown ^ 2) 3 3 = q11EdgeS003G015082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G015082P06AtanDown = N3.frac (-25793524921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25793524921 : Int) * (-25793524921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (665305927850248056241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanDown) = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P06AtanDown ^ 2) = (q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanDown) := pow_two q11EdgeS003G015082P06AtanDown
  have hBridge8 : (q11EdgeS003G015082P06AtanDown ^ 2) = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P06AtanDown ^ 2)) = N3.frac (-665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P06AtanH3 = N3.frac (9027586385652726640065507207441490940022885409759) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_95a9f67288e3c1fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P06AtanH4 = N3.frac (3318558250589577997935815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1804d297080df143
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-665305927850248056241 : Int) * (3318558250589577997935815 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2207856476033595188541813570072892014028171415 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P06AtanDown ^ 2)) * q11EdgeS003G015082P06AtanH4) = N3.frac (-2207856476033595188541813570072892014028171415) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2207856476033595188541813570072892014028171415 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9027586385652726640065507207441490940022885409759 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082P06AtanDown ^ 2)) * q11EdgeS003G015082P06AtanH4)) = N3.frac (9027586385652726640065507207441490940022885409759) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9027586385652726640065507207441490940022885409759 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9027586385652726640065507207441490940022885409759 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082P06AtanDown ^ 2)) * q11EdgeS003G015082P06AtanH4)) = q11EdgeS003G015082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P06AtanDown ^ 2) 3 2 q11EdgeS003G015082P06AtanH4 q11EdgeS003G015082P06AtanH3 q11EdgeS003G015082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c8cdb82acad90018 : q11EdgeS003G015082P06AtanH2 = N3.frac (19101610339620668045897666634986267260373719416750091748044032805560368917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G015082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P06AtanH2_exact : hsum (-q11EdgeS003G015082P06AtanDown ^ 2) 2 4 = q11EdgeS003G015082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G015082P06AtanDown = N3.frac (-25793524921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25793524921 : Int) * (-25793524921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (665305927850248056241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanDown) = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P06AtanDown ^ 2) = (q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanDown) := pow_two q11EdgeS003G015082P06AtanDown
  have hBridge8 : (q11EdgeS003G015082P06AtanDown ^ 2) = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P06AtanDown ^ 2)) = N3.frac (-665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P06AtanH2 = N3.frac (19101610339620668045897666634986267260373719416750091748044032805560368917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c8cdb82acad90018
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P06AtanH3 = N3.frac (9027586385652726640065507207441490940022885409759) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_95a9f67288e3c1fd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-665305927850248056241 : Int) * (9027586385652726640065507207441490940022885409759 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-6006106736554954574295323049129458764150930821243956573296868562255919 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P06AtanDown ^ 2)) * q11EdgeS003G015082P06AtanH3) = N3.frac (-6006106736554954574295323049129458764150930821243956573296868562255919) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-6006106736554954574295323049129458764150930821243956573296868562255919 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19101610339620668045897666634986267260373719416750091748044032805560368917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082P06AtanDown ^ 2)) * q11EdgeS003G015082P06AtanH3)) = N3.frac (19101610339620668045897666634986267260373719416750091748044032805560368917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19101610339620668045897666634986267260373719416750091748044032805560368917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19101610339620668045897666634986267260373719416750091748044032805560368917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082P06AtanDown ^ 2)) * q11EdgeS003G015082P06AtanH3)) = q11EdgeS003G015082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P06AtanDown ^ 2) 2 3 q11EdgeS003G015082P06AtanH3 q11EdgeS003G015082P06AtanH2 q11EdgeS003G015082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ce5442a4587fa65c : q11EdgeS003G015082P06AtanH1 = N3.frac (9624264345130858315360693651859138054552843633479444779114405357633100798620981143921448853909883) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G015082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P06AtanH1_exact : hsum (-q11EdgeS003G015082P06AtanDown ^ 2) 1 5 = q11EdgeS003G015082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G015082P06AtanDown = N3.frac (-25793524921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25793524921 : Int) * (-25793524921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (665305927850248056241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanDown) = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P06AtanDown ^ 2) = (q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanDown) := pow_two q11EdgeS003G015082P06AtanDown
  have hBridge8 : (q11EdgeS003G015082P06AtanDown ^ 2) = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P06AtanDown ^ 2)) = N3.frac (-665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P06AtanH1 = N3.frac (9624264345130858315360693651859138054552843633479444779114405357633100798620981143921448853909883) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ce5442a4587fa65c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P06AtanH2 = N3.frac (19101610339620668045897666634986267260373719416750091748044032805560368917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c8cdb82acad90018
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-665305927850248056241 : Int) * (19101610339620668045897666634986267260373719416750091748044032805560368917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-12708414590435220444970686523020900002327160746859710295098771408554604803393212627462124260997 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P06AtanDown ^ 2)) * q11EdgeS003G015082P06AtanH2) = N3.frac (-12708414590435220444970686523020900002327160746859710295098771408554604803393212627462124260997) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-12708414590435220444970686523020900002327160746859710295098771408554604803393212627462124260997 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9624264345130858315360693651859138054552843633479444779114405357633100798620981143921448853909883 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082P06AtanDown ^ 2)) * q11EdgeS003G015082P06AtanH2)) = N3.frac (9624264345130858315360693651859138054552843633479444779114405357633100798620981143921448853909883) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9624264345130858315360693651859138054552843633479444779114405357633100798620981143921448853909883 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9624264345130858315360693651859138054552843633479444779114405357633100798620981143921448853909883 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082P06AtanDown ^ 2)) * q11EdgeS003G015082P06AtanH2)) = q11EdgeS003G015082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P06AtanDown ^ 2) 1 4 q11EdgeS003G015082P06AtanH2 q11EdgeS003G015082P06AtanH1 q11EdgeS003G015082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3a9b862a0102ef4d : q11EdgeS003G015082P06AtanH0 = N3.frac (8731385813992426364434996154923011236727371024327542133320214415874947484645820352599152390747445765661075906936709786357) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G015082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P06AtanH0_exact : hsum (-q11EdgeS003G015082P06AtanDown ^ 2) 0 6 = q11EdgeS003G015082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G015082P06AtanDown = N3.frac (-25793524921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25793524921 : Int) * (-25793524921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (665305927850248056241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanDown) = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P06AtanDown ^ 2) = (q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanDown) := pow_two q11EdgeS003G015082P06AtanDown
  have hBridge8 : (q11EdgeS003G015082P06AtanDown ^ 2) = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P06AtanDown ^ 2)) = N3.frac (-665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P06AtanH0 = N3.frac (8731385813992426364434996154923011236727371024327542133320214415874947484645820352599152390747445765661075906936709786357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3a9b862a0102ef4d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P06AtanH1 = N3.frac (9624264345130858315360693651859138054552843633479444779114405357633100798620981143921448853909883) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ce5442a4587fa65c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-665305927850248056241 : Int) * (9624264345130858315360693651859138054552843633479444779114405357633100798620981143921448853909883 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-6403080120013345680003777684836560687111956290875319763999129450583775401401072588075293935833126844201916193729729803 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P06AtanDown ^ 2)) * q11EdgeS003G015082P06AtanH1) = N3.frac (-6403080120013345680003777684836560687111956290875319763999129450583775401401072588075293935833126844201916193729729803) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-6403080120013345680003777684836560687111956290875319763999129450583775401401072588075293935833126844201916193729729803 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8731385813992426364434996154923011236727371024327542133320214415874947484645820352599152390747445765661075906936709786357 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082P06AtanDown ^ 2)) * q11EdgeS003G015082P06AtanH1)) = N3.frac (8731385813992426364434996154923011236727371024327542133320214415874947484645820352599152390747445765661075906936709786357) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8731385813992426364434996154923011236727371024327542133320214415874947484645820352599152390747445765661075906936709786357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8731385813992426364434996154923011236727371024327542133320214415874947484645820352599152390747445765661075906936709786357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082P06AtanDown ^ 2)) * q11EdgeS003G015082P06AtanH1)) = q11EdgeS003G015082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P06AtanDown ^ 2) 0 5 q11EdgeS003G015082P06AtanH1 q11EdgeS003G015082P06AtanH0 q11EdgeS003G015082P06AtanH1_exact hBridge33
theorem q11EdgeS003G015082P06AtanP0_exact : (q11EdgeS003G015082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G015082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G015082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b9184574c80010da : q11EdgeS003G015082P06AtanP1 = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G015082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P06AtanP1_exact : (q11EdgeS003G015082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G015082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G015082P06AtanP1 = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b9184574c80010da
  have hBridge2 : q11EdgeS003G015082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082P06AtanDown = N3.frac (-25793524921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25793524921 : Int) * (-25793524921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (665305927850248056241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanDown) = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P06AtanDown ^ 2) = (q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanDown) := pow_two q11EdgeS003G015082P06AtanDown
  have hBridge10 : (q11EdgeS003G015082P06AtanDown ^ 2) = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (665305927850248056241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (665305927850248056241 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P06AtanP0 * (q11EdgeS003G015082P06AtanDown ^ 2)) = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (665305927850248056241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (665305927850248056241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P06AtanP0 * (q11EdgeS003G015082P06AtanDown ^ 2)) = q11EdgeS003G015082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P06AtanDown ^ 2) 0 q11EdgeS003G015082P06AtanP0 q11EdgeS003G015082P06AtanP1 q11EdgeS003G015082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4a441d65cecd0be1 : q11EdgeS003G015082P06AtanP2 = N3.frac (442631977632679472197655037955598699050081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G015082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P06AtanP2_exact : (q11EdgeS003G015082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G015082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G015082P06AtanP2 = N3.frac (442631977632679472197655037955598699050081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4a441d65cecd0be1
  have hBridge2 : q11EdgeS003G015082P06AtanP1 = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b9184574c80010da
  have hBridge3 : q11EdgeS003G015082P06AtanDown = N3.frac (-25793524921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25793524921 : Int) * (-25793524921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (665305927850248056241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanDown) = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P06AtanDown ^ 2) = (q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanDown) := pow_two q11EdgeS003G015082P06AtanDown
  have hBridge10 : (q11EdgeS003G015082P06AtanDown ^ 2) = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (665305927850248056241 : Int) * (665305927850248056241 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (442631977632679472197655037955598699050081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P06AtanP1 * (q11EdgeS003G015082P06AtanDown ^ 2)) = N3.frac (442631977632679472197655037955598699050081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (442631977632679472197655037955598699050081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (442631977632679472197655037955598699050081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P06AtanP1 * (q11EdgeS003G015082P06AtanDown ^ 2)) = q11EdgeS003G015082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P06AtanDown ^ 2) 1 q11EdgeS003G015082P06AtanP1 q11EdgeS003G015082P06AtanP2 q11EdgeS003G015082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_577d3e874ec18951 : q11EdgeS003G015082P06AtanP3 = N3.frac (294485678575100060356627122169907773891497031460846703363605521) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G015082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P06AtanP3_exact : (q11EdgeS003G015082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G015082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G015082P06AtanP3 = N3.frac (294485678575100060356627122169907773891497031460846703363605521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_577d3e874ec18951
  have hBridge2 : q11EdgeS003G015082P06AtanP2 = N3.frac (442631977632679472197655037955598699050081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4a441d65cecd0be1
  have hBridge3 : q11EdgeS003G015082P06AtanDown = N3.frac (-25793524921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25793524921 : Int) * (-25793524921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (665305927850248056241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanDown) = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P06AtanDown ^ 2) = (q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanDown) := pow_two q11EdgeS003G015082P06AtanDown
  have hBridge10 : (q11EdgeS003G015082P06AtanDown ^ 2) = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (442631977632679472197655037955598699050081 : Int) * (665305927850248056241 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (294485678575100060356627122169907773891497031460846703363605521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P06AtanP2 * (q11EdgeS003G015082P06AtanDown ^ 2)) = N3.frac (294485678575100060356627122169907773891497031460846703363605521) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (294485678575100060356627122169907773891497031460846703363605521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (294485678575100060356627122169907773891497031460846703363605521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P06AtanP2 * (q11EdgeS003G015082P06AtanDown ^ 2)) = q11EdgeS003G015082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P06AtanDown ^ 2) 2 q11EdgeS003G015082P06AtanP2 q11EdgeS003G015082P06AtanP3 q11EdgeS003G015082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ef4670d487ae6912 : q11EdgeS003G015082P06AtanP4 = N3.frac (195923067623016860572612482968896734901174552827287459623424123442201277891746106561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G015082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P06AtanP4_exact : (q11EdgeS003G015082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G015082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G015082P06AtanP4 = N3.frac (195923067623016860572612482968896734901174552827287459623424123442201277891746106561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ef4670d487ae6912
  have hBridge2 : q11EdgeS003G015082P06AtanP3 = N3.frac (294485678575100060356627122169907773891497031460846703363605521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_577d3e874ec18951
  have hBridge3 : q11EdgeS003G015082P06AtanDown = N3.frac (-25793524921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25793524921 : Int) * (-25793524921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (665305927850248056241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanDown) = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P06AtanDown ^ 2) = (q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanDown) := pow_two q11EdgeS003G015082P06AtanDown
  have hBridge10 : (q11EdgeS003G015082P06AtanDown ^ 2) = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (294485678575100060356627122169907773891497031460846703363605521 : Int) * (665305927850248056241 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (195923067623016860572612482968896734901174552827287459623424123442201277891746106561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P06AtanP3 * (q11EdgeS003G015082P06AtanDown ^ 2)) = N3.frac (195923067623016860572612482968896734901174552827287459623424123442201277891746106561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (195923067623016860572612482968896734901174552827287459623424123442201277891746106561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (195923067623016860572612482968896734901174552827287459623424123442201277891746106561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P06AtanP3 * (q11EdgeS003G015082P06AtanDown ^ 2)) = q11EdgeS003G015082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P06AtanDown ^ 2) 3 q11EdgeS003G015082P06AtanP3 q11EdgeS003G015082P06AtanP4 q11EdgeS003G015082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_16c94a04bce70fac : q11EdgeS003G015082P06AtanP5 = N3.frac (130348778292198126379135784647627428264336354967544082989490790890247282897833627711950300567969907097201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G015082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P06AtanP5_exact : (q11EdgeS003G015082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G015082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G015082P06AtanP5 = N3.frac (130348778292198126379135784647627428264336354967544082989490790890247282897833627711950300567969907097201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_16c94a04bce70fac
  have hBridge2 : q11EdgeS003G015082P06AtanP4 = N3.frac (195923067623016860572612482968896734901174552827287459623424123442201277891746106561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ef4670d487ae6912
  have hBridge3 : q11EdgeS003G015082P06AtanDown = N3.frac (-25793524921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25793524921 : Int) * (-25793524921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (665305927850248056241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanDown) = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P06AtanDown ^ 2) = (q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanDown) := pow_two q11EdgeS003G015082P06AtanDown
  have hBridge10 : (q11EdgeS003G015082P06AtanDown ^ 2) = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (195923067623016860572612482968896734901174552827287459623424123442201277891746106561 : Int) * (665305927850248056241 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (130348778292198126379135784647627428264336354967544082989490790890247282897833627711950300567969907097201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P06AtanP4 * (q11EdgeS003G015082P06AtanDown ^ 2)) = N3.frac (130348778292198126379135784647627428264336354967544082989490790890247282897833627711950300567969907097201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (130348778292198126379135784647627428264336354967544082989490790890247282897833627711950300567969907097201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (130348778292198126379135784647627428264336354967544082989490790890247282897833627711950300567969907097201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P06AtanP4 * (q11EdgeS003G015082P06AtanDown ^ 2)) = q11EdgeS003G015082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P06AtanDown ^ 2) 4 q11EdgeS003G015082P06AtanP4 q11EdgeS003G015082P06AtanP5 q11EdgeS003G015082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f2430d3cc91d41b1 : q11EdgeS003G015082P06AtanP6 = N3.frac (86721814885837146714664599152984402826081889675592621199673463094494461192376990224386667449193220854519322223103500901681441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G015082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P06AtanP6_exact : (q11EdgeS003G015082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G015082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G015082P06AtanP6 = N3.frac (86721814885837146714664599152984402826081889675592621199673463094494461192376990224386667449193220854519322223103500901681441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f2430d3cc91d41b1
  have hBridge2 : q11EdgeS003G015082P06AtanP5 = N3.frac (130348778292198126379135784647627428264336354967544082989490790890247282897833627711950300567969907097201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_16c94a04bce70fac
  have hBridge3 : q11EdgeS003G015082P06AtanDown = N3.frac (-25793524921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25793524921 : Int) * (-25793524921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (665305927850248056241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanDown) = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P06AtanDown ^ 2) = (q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanDown) := pow_two q11EdgeS003G015082P06AtanDown
  have hBridge10 : (q11EdgeS003G015082P06AtanDown ^ 2) = N3.frac (665305927850248056241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (130348778292198126379135784647627428264336354967544082989490790890247282897833627711950300567969907097201 : Int) * (665305927850248056241 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (86721814885837146714664599152984402826081889675592621199673463094494461192376990224386667449193220854519322223103500901681441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P06AtanP5 * (q11EdgeS003G015082P06AtanDown ^ 2)) = N3.frac (86721814885837146714664599152984402826081889675592621199673463094494461192376990224386667449193220854519322223103500901681441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86721814885837146714664599152984402826081889675592621199673463094494461192376990224386667449193220854519322223103500901681441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (86721814885837146714664599152984402826081889675592621199673463094494461192376990224386667449193220854519322223103500901681441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P06AtanP5 * (q11EdgeS003G015082P06AtanDown ^ 2)) = q11EdgeS003G015082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P06AtanDown ^ 2) 5 q11EdgeS003G015082P06AtanP5 q11EdgeS003G015082P06AtanP6 q11EdgeS003G015082P06AtanP5_exact hBridge19
def q11EdgeS003G015082P06AtanSeries : QI := ⟨((-884864739397329777840176272628993767288690340266897486786152227411428095043451037711600134020657233436387947145651693610295324871527488477740233882309289249 : Rat) / (45045 * 2 ^ 507)), ((-884864739380164337113021470179323486923128537578392283498030591010621608369372136743011901230910344154870444777696948275561496475593926982212654297183361759 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G015082P06AtanShifted : QI := ⟨((356556014252726573027354447817415860083991809338087505232439566353617324413218074566507866622212813717392716858898058334408841660886313378932924209297870867092531892752047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((356556014254363597026082434316480953912427354300137618859290732934541645507282907735073250684566264683717049010598340969239547419141719091591976921102254699804926510068049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G015082P06AtanPositive : QI := ⟨((2470760023155365032121008462639744443661966299744287009789120195614361815696904305718125717540517640527058930725467710594509136108657608961032995244256014848960322480672431 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2470760023157002056128736075599544505174407223728163246695487880808812128822357985302455893281279817404315690935567672963157083730104295398704877016186705293616514920575313 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G015082P06AtanValue : QI := ⟨((377325296049 : Rat) / 274877906944), ((754650592099 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_1f8e34d1de52047e : q11EdgeS003G015082P06AtanSeries.lo = N3.frac (-884864739397329777840176272628993767288690340266897486786152227411428095043451037711600134020657233436387947145651693610295324871527488477740233882309289249) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G015082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a416cef10905f5f4 : q11EdgeS003G015082P06AtanSeries.hi = N3.frac (-884864739380164337113021470179323486923128537578392283498030591010621608369372136743011901230910344154870444777696948275561496475593926982212654297183361759) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G015082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P06AtanSeries_exact : atser q11EdgeS003G015082P06AtanRatio = q11EdgeS003G015082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G015082P06AtanRatio q11EdgeS003G015082P06AtanDown q11EdgeS003G015082P06AtanUp q11EdgeS003G015082P06AtanH0 q11EdgeS003G015082P06AtanP6 q11EdgeS003G015082P06AtanSeries
    q11EdgeS003G015082P06AtanDown_exact q11EdgeS003G015082P06AtanUp_exact q11EdgeS003G015082P06AtanH0_exact q11EdgeS003G015082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P06AtanDown = N3.frac (-25793524921) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G015082P06AtanUp = N3.frac (-51587049841) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G015082P06AtanH0 = N3.frac (8731385813992426364434996154923011236727371024327542133320214415874947484645820352599152390747445765661075906936709786357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3a9b862a0102ef4d
  have hBridge7 : q11EdgeS003G015082P06AtanP6 = N3.frac (86721814885837146714664599152984402826081889675592621199673463094494461192376990224386667449193220854519322223103500901681441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f2430d3cc91d41b1
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-25793524921 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25793524920 rfl
  have hBridge11 : q11EdgeS003G015082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-25793524921 : Int) * (8731385813992426364434996154923011236727371024327542133320214415874947484645820352599152390747445765661075906936709786357 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-225213217588079519936311501406545867170890474998805755282472455008933915964778232123255244314220972173674887445244700644143865302797 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanH0) = N3.frac (-225213217588079519936311501406545867170890474998805755282472455008933915964778232123255244314220972173674887445244700644143865302797) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G015082P06AtanDown) = N3.frac (25793524921) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-25793524921) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (25793524921 : Int) * (86721814885837146714664599152984402826081889675592621199673463094494461192376990224386667449193220854519322223103500901681441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2236861293452189213732234614408978685818846050134170880357490387390216662662043272579690888790904843455301053237649272469866219236691161 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G015082P06AtanDown) * q11EdgeS003G015082P06AtanP6) = N3.frac (2236861293452189213732234614408978685818846050134170880357490387390216662662043272579690888790904843455301053237649272469866219236691161) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2236861293452189213732234614408978685818846050134170880357490387390216662662043272579690888790904843455301053237649272469866219236691161 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2236861293452189213732234614408978685818846050134170880357490387390216662662043272579690888790904843455301053237649272469866219236691161 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G015082P06AtanDown) * q11EdgeS003G015082P06AtanP6) / (13 : Rat)) = N3.frac (2236861293452189213732234614408978685818846050134170880357490387390216662662043272579690888790904843455301053237649272469866219236691161) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-225213217588079519936311501406545867170890474998805755282472455008933915964778232123255244314220972173674887445244700644143865302797 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2236861293452189213732234614408978685818846050134170880357490387390216662662043272579690888790904843455301053237649272469866219236691161 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-884864739397329777840176272628993767288690340266897486786152227411428095043451037711600134020657233436387947145651693610295324871527488477740233882309289249 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanH0) - (((-q11EdgeS003G015082P06AtanDown) * q11EdgeS003G015082P06AtanP6) / (13 : Rat))) = N3.frac (-884864739397329777840176272628993767288690340266897486786152227411428095043451037711600134020657233436387947145651693610295324871527488477740233882309289249) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-225213217588079519936311501406545867170890474998805755282472455008933915964778232123255244314220972173674887445244700644143865302797 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2236861293452189213732234614408978685818846050134170880357490387390216662662043272579690888790904843455301053237649272469866219236691161 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-884864739397329762338727509005322516124304462412675194061549099981623894166042653097398661772697354459130087824681128465059025934618030261567334572039543519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanH0) + (((-q11EdgeS003G015082P06AtanDown) * q11EdgeS003G015082P06AtanP6) / (13 : Rat))) = N3.frac (-884864739397329762338727509005322516124304462412675194061549099981623894166042653097398661772697354459130087824681128465059025934618030261567334572039543519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-51587049841 : Int) * 549755813888 - (-25793524921 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G015082P06AtanUp - q11EdgeS003G015082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-884864739397329762338727509005322516124304462412675194061549099981623894166042653097398661772697354459130087824681128465059025934618030261567334572039543519 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-884864739380164337113021470179323486923128537578392283498030591010621608369372136743011901230910344154870444777696948275561496475593926982212654297183361759 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanH0) + (((-q11EdgeS003G015082P06AtanDown) * q11EdgeS003G015082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G015082P06AtanUp - q11EdgeS003G015082P06AtanDown)) = N3.frac (-884864739380164337113021470179323486923128537578392283498030591010621608369372136743011901230910344154870444777696948275561496475593926982212654297183361759) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G015082P06AtanSeries.lo = N3.frac (-884864739397329777840176272628993767288690340266897486786152227411428095043451037711600134020657233436387947145651693610295324871527488477740233882309289249) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f8e34d1de52047e
  have hBridge53 : q11EdgeS003G015082P06AtanSeries.hi = N3.frac (-884864739380164337113021470179323486923128537578392283498030591010621608369372136743011901230910344154870444777696948275561496475593926982212654297183361759) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a416cef10905f5f4
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-884864739397329777840176272628993767288690340266897486786152227411428095043451037711600134020657233436387947145651693610295324871527488477740233882309289249 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-884864739397329777840176272628993767288690340266897486786152227411428095043451037711600134020657233436387947145651693610295324871527488477740233882309289249 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanH0) - (((-q11EdgeS003G015082P06AtanDown) * q11EdgeS003G015082P06AtanP6) / (13 : Rat))) = q11EdgeS003G015082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-884864739380164337113021470179323486923128537578392283498030591010621608369372136743011901230910344154870444777696948275561496475593926982212654297183361759 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-884864739380164337113021470179323486923128537578392283498030591010621608369372136743011901230910344154870444777696948275561496475593926982212654297183361759 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G015082P06AtanDown * q11EdgeS003G015082P06AtanH0) + (((-q11EdgeS003G015082P06AtanDown) * q11EdgeS003G015082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G015082P06AtanUp - q11EdgeS003G015082P06AtanDown)) = q11EdgeS003G015082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_7a2e49266e5c196d : q11EdgeS003G015082P06AtanShifted.lo = N3.frac (356556014252726573027354447817415860083991809338087505232439566353617324413218074566507866622212813717392716858898058334408841660886313378932924209297870867092531892752047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G015082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4db59ef10fe3cd6f : q11EdgeS003G015082P06AtanShifted.hi = N3.frac (356556014254363597026082434316480953912427354300137618859290732934541645507282907735073250684566264683717049010598340969239547419141719091591976921102254699804926510068049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G015082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P06AtanShifted_exact : atanS q11EdgeS003G015082P06AtanReduced = q11EdgeS003G015082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G015082P06AtanReduced q11EdgeS003G015082P06AtanRatio q11EdgeS003G015082P06AtanIndex q11EdgeS003G015082P06AtanSeries q11EdgeS003G015082P06AtanShifted
    q11EdgeS003G015082P06AtanIndex_exact q11EdgeS003G015082P06AtanRatio_exact q11EdgeS003G015082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G015082P06AtanSeries.lo = N3.frac (-884864739397329777840176272628993767288690340266897486786152227411428095043451037711600134020657233436387947145651693610295324871527488477740233882309289249) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f8e34d1de52047e
  have hBridge9 : q11EdgeS003G015082P06AtanSeries.hi = N3.frac (-884864739380164337113021470179323486923128537578392283498030591010621608369372136743011901230910344154870444777696948275561496475593926982212654297183361759) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a416cef10905f5f4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-884864739397329777840176272628993767288690340266897486786152227411428095043451037711600134020657233436387947145651693610295324871527488477740233882309289249 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (356556014252726573027354447817415860083991809338087505232439566353617324413218074566507866622212813717392716858898058334408841660886313378932924209297870867092531892752047 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G015082P06AtanSeries.lo) = N3.frac (356556014252726573027354447817415860083991809338087505232439566353617324413218074566507866622212813717392716858898058334408841660886313378932924209297870867092531892752047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-884864739380164337113021470179323486923128537578392283498030591010621608369372136743011901230910344154870444777696948275561496475593926982212654297183361759 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (356556014254363597026082434316480953912427354300137618859290732934541645507282907735073250684566264683717049010598340969239547419141719091591976921102254699804926510068049 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G015082P06AtanSeries.hi) = N3.frac (356556014254363597026082434316480953912427354300137618859290732934541645507282907735073250684566264683717049010598340969239547419141719091591976921102254699804926510068049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G015082P06AtanShifted.lo = N3.frac (356556014252726573027354447817415860083991809338087505232439566353617324413218074566507866622212813717392716858898058334408841660886313378932924209297870867092531892752047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7a2e49266e5c196d
  have hBridge21 : q11EdgeS003G015082P06AtanShifted.hi = N3.frac (356556014254363597026082434316480953912427354300137618859290732934541645507282907735073250684566264683717049010598340969239547419141719091591976921102254699804926510068049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4db59ef10fe3cd6f
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (356556014252726573027354447817415860083991809338087505232439566353617324413218074566507866622212813717392716858898058334408841660886313378932924209297870867092531892752047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (356556014252726573027354447817415860083991809338087505232439566353617324413218074566507866622212813717392716858898058334408841660886313378932924209297870867092531892752047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G015082P06AtanSeries.lo) = q11EdgeS003G015082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (356556014254363597026082434316480953912427354300137618859290732934541645507282907735073250684566264683717049010598340969239547419141719091591976921102254699804926510068049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (356556014254363597026082434316480953912427354300137618859290732934541645507282907735073250684566264683717049010598340969239547419141719091591976921102254699804926510068049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G015082P06AtanSeries.hi) = q11EdgeS003G015082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G015082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_65eea30a16f2d9b6 : q11EdgeS003G015082P06AtanPositive.lo = N3.frac (2470760023155365032121008462639744443661966299744287009789120195614361815696904305718125717540517640527058930725467710594509136108657608961032995244256014848960322480672431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G015082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e4085263a6dcf76b : q11EdgeS003G015082P06AtanPositive.hi = N3.frac (2470760023157002056128736075599544505174407223728163246695487880808812128822357985302455893281279817404315690935567672963157083730104295398704877016186705293616514920575313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G015082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P06AtanPositive_exact : atanP q11EdgeS003G015082P06AtanMagnitude = q11EdgeS003G015082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G015082P06AtanMagnitude q11EdgeS003G015082P06AtanReduced q11EdgeS003G015082P06AtanShifted q11EdgeS003G015082P06AtanPositive
    q11EdgeS003G015082P06AtanReduced_exact q11EdgeS003G015082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P06AtanMagnitude = N3.frac (6946708852257589876881) (1394394888850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt7 : (1 : Int) * 1394394888850000000000 < (6946708852257589876881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5552313963407589876880 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G015082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G015082P06AtanShifted.lo = N3.frac (356556014252726573027354447817415860083991809338087505232439566353617324413218074566507866622212813717392716858898058334408841660886313378932924209297870867092531892752047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7a2e49266e5c196d
  have hBridge24 : q11EdgeS003G015082P06AtanShifted.hi = N3.frac (356556014254363597026082434316480953912427354300137618859290732934541645507282907735073250684566264683717049010598340969239547419141719091591976921102254699804926510068049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4db59ef10fe3cd6f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (356556014254363597026082434316480953912427354300137618859290732934541645507282907735073250684566264683717049010598340969239547419141719091591976921102254699804926510068049 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2470760023155365032121008462639744443661966299744287009789120195614361815696904305718125717540517640527058930725467710594509136108657608961032995244256014848960322480672431 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082P06AtanShifted.hi) = N3.frac (2470760023155365032121008462639744443661966299744287009789120195614361815696904305718125717540517640527058930725467710594509136108657608961032995244256014848960322480672431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (356556014252726573027354447817415860083991809338087505232439566353617324413218074566507866622212813717392716858898058334408841660886313378932924209297870867092531892752047 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2470760023157002056128736075599544505174407223728163246695487880808812128822357985302455893281279817404315690935567672963157083730104295398704877016186705293616514920575313 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082P06AtanShifted.lo) = N3.frac (2470760023157002056128736075599544505174407223728163246695487880808812128822357985302455893281279817404315690935567672963157083730104295398704877016186705293616514920575313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G015082P06AtanPositive.lo = N3.frac (2470760023155365032121008462639744443661966299744287009789120195614361815696904305718125717540517640527058930725467710594509136108657608961032995244256014848960322480672431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65eea30a16f2d9b6
  have hBridge46 : q11EdgeS003G015082P06AtanPositive.hi = N3.frac (2470760023157002056128736075599544505174407223728163246695487880808812128822357985302455893281279817404315690935567672963157083730104295398704877016186705293616514920575313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e4085263a6dcf76b
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2470760023155365032121008462639744443661966299744287009789120195614361815696904305718125717540517640527058930725467710594509136108657608961032995244256014848960322480672431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2470760023155365032121008462639744443661966299744287009789120195614361815696904305718125717540517640527058930725467710594509136108657608961032995244256014848960322480672431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082P06AtanShifted.hi) = q11EdgeS003G015082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2470760023157002056128736075599544505174407223728163246695487880808812128822357985302455893281279817404315690935567672963157083730104295398704877016186705293616514920575313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2470760023157002056128736075599544505174407223728163246695487880808812128822357985302455893281279817404315690935567672963157083730104295398704877016186705293616514920575313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082P06AtanShifted.lo) = q11EdgeS003G015082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G015082P06AtanValue_exact : atanI q11EdgeS003G015082P06AtanArgument = q11EdgeS003G015082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G015082P06AtanArgument q11EdgeS003G015082P06AtanMagnitude q11EdgeS003G015082P06AtanPositive q11EdgeS003G015082P06AtanValue
    q11EdgeS003G015082P06AtanMagnitude_exact q11EdgeS003G015082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P06AtanArgument = N3.frac (6946708852257589876881) (1394394888850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt7 : (0 : Int) * 1394394888850000000000 ≤ (6946708852257589876881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6946708852257589876881 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G015082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082P06AtanPositive.lo = N3.frac (2470760023155365032121008462639744443661966299744287009789120195614361815696904305718125717540517640527058930725467710594509136108657608961032995244256014848960322480672431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65eea30a16f2d9b6
  have hBridge10 : q11EdgeS003G015082P06AtanPositive.hi = N3.frac (2470760023157002056128736075599544505174407223728163246695487880808812128822357985302455893281279817404315690935567672963157083730104295398704877016186705293616514920575313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e4085263a6dcf76b
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1509301184196 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2470760023155365032121008462639744443661966299744287009789120195614361815696904305718125717540517640527058930725467710594509136108657608961032995244256014848960322480672431 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1634253819818523348499895886987161785085375489598093202828447695214876570259054104739812786048349184407938669950353382382415087281734549859937582069494951962030907857043456 rfl
  have hInt13 : (2470760023155365032121008462639744443661966299744287009789120195614361815696904305718125717540517640527058930725467710594509136108657608961032995244256014848960322480672431 : Int) * 1099511627776 < ((1509301184196 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 165671472328470188301179917378062870817928233107105203449321587938081765422691077446672825631586762355509702687902762620150724743526772528821982447881048037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G015082P06AtanPositive.lo) = N3.frac (1509301184196) 1099511627776 := root129_rdn_cert (1509301184196 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1509301184198 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2470760023157002056128736075599544505174407223728163246695487880808812128822357985302455893281279817404315690935567672963157083730104295398704877016186705293616514920575313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1634255459116508739951498967670785933731311785938634844265877278182391572832919513914894867574222209751607676940546714918282928342546722311714654607618342237953751030693887 rfl
  have hInt17 : (2470760023157002056128736075599544505174407223728163246695487880808812128822357985302455893281279817404315690935567672963157083730104295398704877016186705293616514920575313 : Int) * 1099511627776 ≤ (1509301184198 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 165669833030484796849576836694438722171991936766563562011892004970566762848825668271590744105713737011840695697709430084282883682714600077044909909757657762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G015082P06AtanPositive.hi) = N3.frac (1509301184198) 1099511627776 := root129_rup_cert (1509301184198 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G015082P06AtanValue.lo = N3.frac (377325296049) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G015082P06AtanValue.hi = N3.frac (754650592099) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1509301184196 : Int) * 274877906944 = (377325296049 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G015082P06AtanPositive.lo) = q11EdgeS003G015082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1509301184198 : Int) * 549755813888 = (754650592099 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G015082P06AtanPositive.hi) = q11EdgeS003G015082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G015082P06 : EV := ⟨⟨((-587963325527 : Rat) / 1099511627776), ((-146990831381 : Rat) / 274877906944)⟩, ⟨((734163269341 : Rat) / 2199023255552), ((734163269343 : Rat) / 2199023255552)⟩, ⟨((377325296049 : Rat) / 274877906944), ((754650592099 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G015082P06AtU_exact : edge q11EdgeS003G015082P06U q11EdgeS003G015082Y = q11EdgeS003G015082P06 := by
  refine q11Edge082_exact q11EdgeS003G015082P06U q11EdgeS003G015082Y q11EdgeS003G015082P06LogArgument q11EdgeS003G015082P06AtanArgument q11EdgeS003G015082P06LogValue q11EdgeS003G015082P06AtanValue q11EdgeS003G015082P06
    q11EdgeS003G015082P06LogArgument_exact q11EdgeS003G015082P06AtanArgument_exact q11EdgeS003G015082P06LogValue_exact q11EdgeS003G015082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P06U = N3.frac (6946708852257589876881) (5074153319198756845000) := rfl
  have hBridge5 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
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
  have hInt17 : 0 < (5074153319198756845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5074153319198756844999 rfl
  have hInt18 : (0 : Int) * 5074153319198756845000 ≤ (6946708852257589876881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6946708852257589876881 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G015082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1014830663839751369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1014830663839751368 rfl
  have hInt22 : (0 : Int) * 1014830663839751369 ≤ (278878977770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 278878977770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G015082P06LogValue.lo = N3.frac (734163269341) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G015082P06LogValue.hi = N3.frac (734163269343) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (734163269341 : Int) * (2199023255552 : Int) = (734163269341 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P06LogValue.lo) = N3.frac (734163269341) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (734163269343 : Int) * (2199023255552 : Int) = (734163269343 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P06LogValue.hi) = N3.frac (734163269343) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G015082P06AtanValue.lo = N3.frac (377325296049) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G015082P06AtanValue.hi = N3.frac (754650592099) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((734163269341 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1464859986211 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1464859986211) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11158181151154436901443144253440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6946708852257589876881 : Int) * (-1464859986211 : Int) * (11158181151154436901443144253440000 : Int) = (-10175955833529884743267994847687891 : Int) * 5074153319198756845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10175955833529884743267994847687891) (11158181151154436901443144253440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (167640942775757765947162624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (278878977770000000 : Int) * (377325296049 : Int) * (167640942775757765947162624 : Int) = (63238036567853209032890625 : Int) * 1014830663839751369 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G015082Y * q11EdgeS003G015082P06AtanValue.lo) = N3.frac (63238036567853209032890625) (167640942775757765947162624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11158181151154436901443144253440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (167640942775757765947162624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11158181151154436901443144253440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10175955833529884743267994847687891 : Int) * 167640942775757765947162624 + (63238036567853209032890625 : Int) * 11158181151154436901443144253440000) * (11158181151154436901443144253440000 : Int) = (-5966832119573575150038794847687891 : Int) * 11158181151154436901443144253440000 * 167640942775757765947162624 := rfl
  have hBridge57 : ((q11EdgeS003G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P06AtanValue.lo)) = N3.frac (-5966832119573575150038794847687891) (11158181151154436901443144253440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((734163269343 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1464859986209 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1464859986209) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11158181151154436901443144253440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6946708852257589876881 : Int) * (-1464859986209 : Int) * (11158181151154436901443144253440000 : Int) = (-10175955833515991325563479667934129 : Int) * 5074153319198756845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10175955833515991325563479667934129) (11158181151154436901443144253440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4358664512169701914626228224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (278878977770000000 : Int) * (754650592099 : Int) * (4358664512169701914626228224 : Int) = (1644188950766362176868984375 : Int) * 1014830663839751369 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G015082Y * q11EdgeS003G015082P06AtanValue.hi) = N3.frac (1644188950766362176868984375) (4358664512169701914626228224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11158181151154436901443144253440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4358664512169701914626228224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11158181151154436901443144253440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10175955833515991325563479667934129 : Int) * 4358664512169701914626228224 + (1644188950766362176868984375 : Int) * 11158181151154436901443144253440000) * (11158181151154436901443144253440000 : Int) = (-5966832119554104152778879667934129 : Int) * 11158181151154436901443144253440000 * 4358664512169701914626228224 := rfl
  have hBridge77 : ((q11EdgeS003G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P06AtanValue.hi)) = N3.frac (-5966832119554104152778879667934129) (11158181151154436901443144253440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11158181151154436901443144253440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-587963325527 : Int) * 11158181151154436901443144253440000 ≤ (-5966832119573575150038794847687891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6989891518577888237127086148419584 rfl
  have hInt80 : (-5966832119573575150038794847687891 : Int) * 1099511627776 < ((-587963325527 : Int)+1) * 11158181151154436901443144253440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4168289632576548664316058105020415 rfl
  have hBridge81 : (rdn ((q11EdgeS003G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P06AtanValue.lo))) = N3.frac (-587963325527) 1099511627776 := root129_rdn_cert (-587963325527 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11158181151154436901443144253440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-587963325524 : Int)-1) * 11158181151154436901443144253440000 < (-5966832119554104152778879667934129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6082117107940389480991293121232895 rfl
  have hInt84 : (-5966832119554104152778879667934129 : Int) * 1099511627776 ≤ (-587963325524 : Int) * 11158181151154436901443144253440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5076064043214047420451851132207104 rfl
  have hBridge85 : (rup ((q11EdgeS003G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P06AtanValue.hi))) = N3.frac (-587963325524) 1099511627776 := root129_rup_cert (-587963325524 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G015082P06.g.lo = N3.frac (-587963325527) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-587963325527 : Int) * 1099511627776 = (-587963325527 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P06AtanValue.lo))) = q11EdgeS003G015082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G015082P06.g.hi = N3.frac (-146990831381) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-587963325524 : Int) * 274877906944 = (-146990831381 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P06AtanValue.hi))) = q11EdgeS003G015082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G015082P06.l.lo = N3.frac (734163269341) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734163269341 : Int) * 2199023255552 = (734163269341 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P06LogValue.lo) = q11EdgeS003G015082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G015082P06.l.hi = N3.frac (734163269343) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (734163269343 : Int) * 2199023255552 = (734163269343 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P06LogValue.hi) = q11EdgeS003G015082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G015082P06.a.lo = N3.frac (377325296049) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (377325296049 : Int) * 274877906944 = (377325296049 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G015082P06AtanValue.lo = q11EdgeS003G015082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G015082P06.a.hi = N3.frac (754650592099) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (754650592099 : Int) * 549755813888 = (754650592099 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G015082P06AtanValue.hi = q11EdgeS003G015082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G015082P06_exact : edge (q11EdgeS003G015082X - pinnedEdge 6) q11EdgeS003G015082Y = q11EdgeS003G015082P06 := by
  rw [q11EdgeS003G015082P06U_exact]
  exact q11EdgeS003G015082P06AtU_exact

end Li2Lean.P0.Q11Data
end
