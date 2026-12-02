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
def q11EdgeS003G015082P01U : Rat := ((5059027338378406452503 : Rat) / 2537076659599378422500)
def q11EdgeS003G015082P01LogArgument : Rat := ((26079841886972854383900367497323905194965009 : Rat) / 6436757976683940292625235348358588506250000)
def q11EdgeS003G015082P01AtanArgument : Rat := ((5059027338378406452503 : Rat) / 697197444425000000000)
theorem q11EdgeS003G015082P01U_exact : q11EdgeS003G015082X - pinnedEdge 1 = q11EdgeS003G015082P01U := by
  have hBridge1 : q11EdgeS003G015082X = N3.frac (12020862171456346721881) (5074153319198756845000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2537076659599378422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12020862171456346721881 : Int) * 32 - (12 : Int) * 5074153319198756845000) * (2537076659599378422500 : Int) = (5059027338378406452503 : Int) * 5074153319198756845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G015082X - pinnedEdge 1) = N3.frac (5059027338378406452503) (2537076659599378422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G015082P01U = N3.frac (5059027338378406452503) (2537076659599378422500) := rfl
  have hInt9 : (2537076659599378422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2537076659599378422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5059027338378406452503 : Int) * 2537076659599378422500 = (5059027338378406452503 : Int) * 2537076659599378422500 := rfl
  have hBridge12 : (q11EdgeS003G015082X - pinnedEdge 1) = q11EdgeS003G015082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G015082P01LogArgument_exact : q11EdgeS003G015082P01U ^ 2 + q11EdgeS003G015082Y ^ 2 = q11EdgeS003G015082P01LogArgument := by
  have hBridge1 : q11EdgeS003G015082P01U = N3.frac (5059027338378406452503) (2537076659599378422500) := rfl
  have hInt2 : (2537076659599378422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2537076659599378422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6436757976683940292625235348358588506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5059027338378406452503 : Int) * (5059027338378406452503 : Int) * (6436757976683940292625235348358588506250000 : Int) = (25593757610460103420319742497323905194965009 : Int) * 2537076659599378422500 * 2537076659599378422500 := rfl
  have hBridge6 : (q11EdgeS003G015082P01U * q11EdgeS003G015082P01U) = N3.frac (25593757610460103420319742497323905194965009) (6436757976683940292625235348358588506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P01U ^ 2) = (q11EdgeS003G015082P01U * q11EdgeS003G015082P01U) := pow_two q11EdgeS003G015082P01U
  have hBridge8 : (q11EdgeS003G015082P01U ^ 2) = N3.frac (25593757610460103420319742497323905194965009) (6436757976683940292625235348358588506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
  have hInt10 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1029881276269430446820037655737374161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (278878977770000000 : Int) * (278878977770000000 : Int) * (1029881276269430446820037655737374161 : Int) = (77773484242040154172900000000000000 : Int) * 1014830663839751369 * 1014830663839751369 := rfl
  have hBridge14 : (q11EdgeS003G015082Y * q11EdgeS003G015082Y) = N3.frac (77773484242040154172900000000000000) (1029881276269430446820037655737374161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G015082Y ^ 2) = (q11EdgeS003G015082Y * q11EdgeS003G015082Y) := pow_two q11EdgeS003G015082Y
  have hBridge16 : (q11EdgeS003G015082Y ^ 2) = N3.frac (77773484242040154172900000000000000) (1029881276269430446820037655737374161) := hBridge15.trans hBridge14
  have hInt17 : (6436757976683940292625235348358588506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1029881276269430446820037655737374161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6436757976683940292625235348358588506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25593757610460103420319742497323905194965009 : Int) * 1029881276269430446820037655737374161 + (77773484242040154172900000000000000 : Int) * 6436757976683940292625235348358588506250000) * (6436757976683940292625235348358588506250000 : Int) = (26079841886972854383900367497323905194965009 : Int) * 6436757976683940292625235348358588506250000 * 1029881276269430446820037655737374161 := rfl
  have hBridge21 : ((q11EdgeS003G015082P01U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = N3.frac (26079841886972854383900367497323905194965009) (6436757976683940292625235348358588506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G015082P01LogArgument = N3.frac (26079841886972854383900367497323905194965009) (6436757976683940292625235348358588506250000) := rfl
  have hInt23 : (6436757976683940292625235348358588506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6436757976683940292625235348358588506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26079841886972854383900367497323905194965009 : Int) * 6436757976683940292625235348358588506250000 = (26079841886972854383900367497323905194965009 : Int) * 6436757976683940292625235348358588506250000 := rfl
  have hBridge26 : ((q11EdgeS003G015082P01U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = q11EdgeS003G015082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G015082P01AtanArgument_exact : q11EdgeS003G015082P01U / q11EdgeS003G015082Y = q11EdgeS003G015082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G015082P01U = N3.frac (5059027338378406452503) (2537076659599378422500) := rfl
  have hBridge2 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
  have hInt3 : (2537076659599378422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (697197444425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (278878977770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5059027338378406452503 : Int) * 1014830663839751369 * (697197444425000000000 : Int) = (5059027338378406452503 : Int) * 2537076659599378422500 * (278878977770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G015082P01U / q11EdgeS003G015082Y) = N3.frac (5059027338378406452503) (697197444425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G015082P01AtanArgument = N3.frac (5059027338378406452503) (697197444425000000000) := rfl
  have hInt10 : (697197444425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (697197444425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5059027338378406452503 : Int) * 697197444425000000000 = (5059027338378406452503 : Int) * 697197444425000000000 := rfl
  have hBridge13 : (q11EdgeS003G015082P01U / q11EdgeS003G015082Y) = q11EdgeS003G015082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G015082P01LogK : Int := 2
def q11EdgeS003G015082P01LogDown : Rat := ((1113724079309 : Rat) / 1099511627776)
def q11EdgeS003G015082P01LogUp : Rat := ((556862039655 : Rat) / 549755813888)
def q11EdgeS003G015082P01LogY : Rat := ((14212451533 : Rat) / 2213235707085)
theorem q11EdgeS003G015082P01LogK_exact : logRed q11EdgeS003G015082P01LogArgument = q11EdgeS003G015082P01LogK := by
  have hBridge1 : q11EdgeS003G015082P01LogArgument = N3.frac (26079841886972854383900367497323905194965009) (6436757976683940292625235348358588506250000) := rfl
  have hInt2 : (6436757976683940292625235348358588506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1192000104996202435116855763061211504876111 : Int) * 26079841886972854383900367497323905194965009 + (4829632305605398846470933329673069378863284 : Int) * 6436757976683940292625235348358588506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G015082P01LogArgument.num = (26079841886972854383900367497323905194965009 : Int) ∧ q11EdgeS003G015082P01LogArgument.den = (6436757976683940292625235348358588506250000 : Nat) := N3.canonical hInt2 (-1192000104996202435116855763061211504876111) (4829632305605398846470933329673069378863284) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 26079841886972854383900367497323905194965009 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (26079841886972854383900367497323905194965009 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 26079841886972854383900367497323905194965009 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6436757976683940292625235348358588506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6436757976683940292625235348358588506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6436757976683940292625235348358588506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6436757976683940292625235348358588506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26079841886972854383900367497323905194965009 : Int) * 1 * (25747031906735761170500941393434354025000000 : Int) = (26079841886972854383900367497323905194965009 : Int) * 6436757976683940292625235348358588506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G015082P01LogArgument / pow2z (2 : Int)) = N3.frac (26079841886972854383900367497323905194965009) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25747031906735761170500941393434354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25747031906735761170500941393434354024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (26079841886972854383900367497323905194965009 : Int) * 3 ≤ (4 : Int) * 25747031906735761170500941393434354025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24748601966024481530302663081765700515104973 rfl
  have hBridge42 : (q11EdgeS003G015082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25747031906735761170500941393434354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25747031906735761170500941393434354024999999 rfl
  have hInt45 : (2 : Int) * 25747031906735761170500941393434354025000000 ≤ (26079841886972854383900367497323905194965009 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26745461847447040810699219705103007534895027 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G015082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G015082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G015082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 26079841886972854383900367497323905194965009 : Int) - (Nat.log2 6436757976683940292625235348358588506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G015082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G015082P01LogDown_exact : rdn (q11EdgeS003G015082P01LogArgument / pow2z q11EdgeS003G015082P01LogK) = q11EdgeS003G015082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G015082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G015082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P01LogArgument = N3.frac (26079841886972854383900367497323905194965009) (6436757976683940292625235348358588506250000) := rfl
  have hInt10 : (6436757976683940292625235348358588506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26079841886972854383900367497323905194965009 : Int) * 1 * (25747031906735761170500941393434354025000000 : Int) = (26079841886972854383900367497323905194965009 : Int) * 6436757976683940292625235348358588506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P01LogArgument / pow2z q11EdgeS003G015082P01LogK) = N3.frac (26079841886972854383900367497323905194965009) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25747031906735761170500941393434354025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1113724079309 : Int) * 25747031906735761170500941393434354025000000 ≤ (26079841886972854383900367497323905194965009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17498167605837551066766850808796316227489984 rfl
  have hInt18 : (26079841886972854383900367497323905194965009 : Int) * 1099511627776 < ((1113724079309 : Int)+1) * 25747031906735761170500941393434354025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8248864300898210103734090584638037797510015 rfl
  have hBridge19 : (rdn (q11EdgeS003G015082P01LogArgument / pow2z q11EdgeS003G015082P01LogK)) = N3.frac (1113724079309) 1099511627776 := root129_rdn_cert (1113724079309 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082P01LogDown = N3.frac (1113724079309) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1113724079309 : Int) * 1099511627776 = (1113724079309 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G015082P01LogArgument / pow2z q11EdgeS003G015082P01LogK)) = q11EdgeS003G015082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082P01LogUp_exact : rup (q11EdgeS003G015082P01LogArgument / pow2z q11EdgeS003G015082P01LogK) = q11EdgeS003G015082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G015082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G015082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P01LogArgument = N3.frac (26079841886972854383900367497323905194965009) (6436757976683940292625235348358588506250000) := rfl
  have hInt10 : (6436757976683940292625235348358588506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26079841886972854383900367497323905194965009 : Int) * 1 * (25747031906735761170500941393434354025000000 : Int) = (26079841886972854383900367497323905194965009 : Int) * 6436757976683940292625235348358588506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P01LogArgument / pow2z q11EdgeS003G015082P01LogK) = N3.frac (26079841886972854383900367497323905194965009) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25747031906735761170500941393434354025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1113724079310 : Int)-1) * 25747031906735761170500941393434354025000000 < (26079841886972854383900367497323905194965009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17498167605837551066766850808796316227489983 rfl
  have hInt18 : (26079841886972854383900367497323905194965009 : Int) * 1099511627776 ≤ (1113724079310 : Int) * 25747031906735761170500941393434354025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8248864300898210103734090584638037797510016 rfl
  have hBridge19 : (rup (q11EdgeS003G015082P01LogArgument / pow2z q11EdgeS003G015082P01LogK)) = N3.frac (1113724079310) 1099511627776 := root129_rup_cert (1113724079310 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082P01LogUp = N3.frac (556862039655) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1113724079310 : Int) * 549755813888 = (556862039655 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G015082P01LogArgument / pow2z q11EdgeS003G015082P01LogK)) = q11EdgeS003G015082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082P01LogY_exact : logCoordinate q11EdgeS003G015082P01LogDown = q11EdgeS003G015082P01LogY := by
  have hBridge1 : q11EdgeS003G015082P01LogDown = N3.frac (1113724079309) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1113724079309 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (14212451533 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G015082P01LogDown - (1 : Rat)) = N3.frac (14212451533) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1113724079309 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2213235707085 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G015082P01LogDown + (1 : Rat)) = N3.frac (2213235707085) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14212451533 : Int) * 1099511627776 * (2213235707085 : Int) = (14212451533 : Int) * 1099511627776 * (2213235707085 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G015082P01LogDown - (1 : Rat)) / (q11EdgeS003G015082P01LogDown + (1 : Rat))) = N3.frac (14212451533) (2213235707085) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G015082P01LogDown = ((q11EdgeS003G015082P01LogDown - (1 : Rat)) / (q11EdgeS003G015082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G015082P01LogDown = N3.frac (14212451533) (2213235707085) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G015082P01LogY = N3.frac (14212451533) (2213235707085) := rfl
  have hInt23 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14212451533 : Int) * 2213235707085 = (14212451533 : Int) * 2213235707085 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G015082P01LogDown = q11EdgeS003G015082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G015082P01LogH0 : Rat := ((31022396011187887148039176313405609578830668869077729340409812249697213208259304388283908504259589678577960188261859074178724 : Rat) / 31021969587309971037950333153340084975026323655672944834216713125038945171158641828177443039791934512507615226517997451171875)
def q11EdgeS003G015082P01LogH1 : Rat := ((2111074315844397068048767065948862263383117706138891670142611969389970445970911986191178652591538841 : Rat) / 6333066250515583139979406773533172561697370242879990062216505380004263378646291065724454345879296875)
def q11EdgeS003G015082P01LogH2 : Rat := ((258583900803415487314628287606682120110246122633673342010465308046766163744 : Rat) / 1292881421359725964903334206655612043391513590744357964380219583818438421875)
def q11EdgeS003G015082P01LogH3 : Rat := ((263947338712244988547448326098800123708138004932647 : Rat) / 1847572111996687211429636819600973735045810472948125)
def q11EdgeS003G015082P01LogH4 : Rat := ((5987150354475959997513364 : Rat) / 53882535246276439111169475)
def q11EdgeS003G015082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082P01LogP1 : Rat := ((201993778577874050089 : Rat) / 4898412295116039919197225)
def q11EdgeS003G015082P01LogP2 : Rat := ((40801486584167209505215110250264080907921 : Rat) / 23994443012943989758826452202610048507088447700625)
def q11EdgeS003G015082P01LogP3 : Rat := ((8241646446730369933720614362105400727769395731599488550854969 : Rat) / 117534674669065996809394018786873822126501235522214360398201780347130765625)
def q11EdgeS003G015082P01LogP4 : Rat := ((1664761307477976781823531156839095841225238880259283517498525965306428379680542241 : Rat) / 575733295501416649089036979412106596517942749352726369292409580000387579876935551429495849625390625)
def q11EdgeS003G015082P01LogP5 : Rat := ((336271426927718541140574272754509775559261935441727581094599845861537697757245230061381274794314309449 : Rat) / 2820179053391815548904575741212734997729665786879358621292428465912631379196240166197949367253812228409783202410727041015625)
def q11EdgeS003G015082P01LogP6 : Rat := ((67924736152903332453560954068848120587111711273639732621423566801943265234210005804909648633306691620080868752940871990961 : Rat) / 13814399749563184086603640357878227652828187658156397213986865759838428522239865258385287302095679254584454524355692835963327649775393443398681640625)
theorem q11EdgeS003G015082P01LogH6_exact : hsum (q11EdgeS003G015082P01LogY ^ 2) 6 0 = q11EdgeS003G015082P01LogH6 := by
  have hBridge1 : q11EdgeS003G015082P01LogY = N3.frac (14212451533) (2213235707085) := rfl
  have hInt2 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14212451533 : Int) * (14212451533 : Int) * (4898412295116039919197225 : Int) = (201993778577874050089 : Int) * 2213235707085 * 2213235707085 := rfl
  have hBridge6 : (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogY) = N3.frac (201993778577874050089) (4898412295116039919197225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P01LogY ^ 2) = (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogY) := pow_two q11EdgeS003G015082P01LogY
  have hBridge8 : (q11EdgeS003G015082P01LogY ^ 2) = N3.frac (201993778577874050089) (4898412295116039919197225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G015082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G015082P01LogH5_exact : hsum (q11EdgeS003G015082P01LogY ^ 2) 5 1 = q11EdgeS003G015082P01LogH5 := by
  have hBridge1 : q11EdgeS003G015082P01LogY = N3.frac (14212451533) (2213235707085) := rfl
  have hInt2 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14212451533 : Int) * (14212451533 : Int) * (4898412295116039919197225 : Int) = (201993778577874050089 : Int) * 2213235707085 * 2213235707085 := rfl
  have hBridge6 : (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogY) = N3.frac (201993778577874050089) (4898412295116039919197225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P01LogY ^ 2) = (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogY) := pow_two q11EdgeS003G015082P01LogY
  have hBridge8 : (q11EdgeS003G015082P01LogY ^ 2) = N3.frac (201993778577874050089) (4898412295116039919197225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (201993778577874050089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4898412295116039919197225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G015082P01LogY ^ 2) * q11EdgeS003G015082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082P01LogY ^ 2) * q11EdgeS003G015082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082P01LogY ^ 2) * q11EdgeS003G015082P01LogH6)) = q11EdgeS003G015082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P01LogY ^ 2) 5 0 q11EdgeS003G015082P01LogH6 q11EdgeS003G015082P01LogH5 q11EdgeS003G015082P01LogH6_exact hBridge32
theorem q11EdgeS003G015082P01LogH4_exact : hsum (q11EdgeS003G015082P01LogY ^ 2) 4 2 = q11EdgeS003G015082P01LogH4 := by
  have hBridge1 : q11EdgeS003G015082P01LogY = N3.frac (14212451533) (2213235707085) := rfl
  have hInt2 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14212451533 : Int) * (14212451533 : Int) * (4898412295116039919197225 : Int) = (201993778577874050089 : Int) * 2213235707085 * 2213235707085 := rfl
  have hBridge6 : (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogY) = N3.frac (201993778577874050089) (4898412295116039919197225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P01LogY ^ 2) = (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogY) := pow_two q11EdgeS003G015082P01LogY
  have hBridge8 : (q11EdgeS003G015082P01LogY ^ 2) = N3.frac (201993778577874050089) (4898412295116039919197225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P01LogH4 = N3.frac (5987150354475959997513364) (53882535246276439111169475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53882535246276439111169475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (201993778577874050089 : Int) * (1 : Int) * (53882535246276439111169475 : Int) = (201993778577874050089 : Int) * 4898412295116039919197225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G015082P01LogY ^ 2) * q11EdgeS003G015082P01LogH5) = N3.frac (201993778577874050089) (53882535246276439111169475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53882535246276439111169475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53882535246276439111169475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53882535246276439111169475 + (201993778577874050089 : Int) * 9) * (53882535246276439111169475 : Int) = (5987150354475959997513364 : Int) * 9 * 53882535246276439111169475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082P01LogY ^ 2) * q11EdgeS003G015082P01LogH5)) = N3.frac (5987150354475959997513364) (53882535246276439111169475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53882535246276439111169475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53882535246276439111169475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5987150354475959997513364 : Int) * 53882535246276439111169475 = (5987150354475959997513364 : Int) * 53882535246276439111169475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082P01LogY ^ 2) * q11EdgeS003G015082P01LogH5)) = q11EdgeS003G015082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P01LogY ^ 2) 4 1 q11EdgeS003G015082P01LogH5 q11EdgeS003G015082P01LogH4 q11EdgeS003G015082P01LogH5_exact hBridge32
theorem q11EdgeS003G015082P01LogH3_exact : hsum (q11EdgeS003G015082P01LogY ^ 2) 3 3 = q11EdgeS003G015082P01LogH3 := by
  have hBridge1 : q11EdgeS003G015082P01LogY = N3.frac (14212451533) (2213235707085) := rfl
  have hInt2 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14212451533 : Int) * (14212451533 : Int) * (4898412295116039919197225 : Int) = (201993778577874050089 : Int) * 2213235707085 * 2213235707085 := rfl
  have hBridge6 : (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogY) = N3.frac (201993778577874050089) (4898412295116039919197225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P01LogY ^ 2) = (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogY) := pow_two q11EdgeS003G015082P01LogY
  have hBridge8 : (q11EdgeS003G015082P01LogY ^ 2) = N3.frac (201993778577874050089) (4898412295116039919197225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P01LogH3 = N3.frac (263947338712244988547448326098800123708138004932647) (1847572111996687211429636819600973735045810472948125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P01LogH4 = N3.frac (5987150354475959997513364) (53882535246276439111169475) := rfl
  have hInt19 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53882535246276439111169475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263938873142383887347090974228710533577972924706875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (201993778577874050089 : Int) * (5987150354475959997513364 : Int) * (263938873142383887347090974228710533577972924706875 : Int) = (1209367123014457193907410012798590023582889396 : Int) * 4898412295116039919197225 * 53882535246276439111169475 := rfl
  have hBridge23 : ((q11EdgeS003G015082P01LogY ^ 2) * q11EdgeS003G015082P01LogH4) = N3.frac (1209367123014457193907410012798590023582889396) (263938873142383887347090974228710533577972924706875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (263938873142383887347090974228710533577972924706875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1847572111996687211429636819600973735045810472948125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 263938873142383887347090974228710533577972924706875 + (1209367123014457193907410012798590023582889396 : Int) * 7) * (1847572111996687211429636819600973735045810472948125 : Int) = (263947338712244988547448326098800123708138004932647 : Int) * 7 * 263938873142383887347090974228710533577972924706875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082P01LogY ^ 2) * q11EdgeS003G015082P01LogH4)) = N3.frac (263947338712244988547448326098800123708138004932647) (1847572111996687211429636819600973735045810472948125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1847572111996687211429636819600973735045810472948125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1847572111996687211429636819600973735045810472948125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (263947338712244988547448326098800123708138004932647 : Int) * 1847572111996687211429636819600973735045810472948125 = (263947338712244988547448326098800123708138004932647 : Int) * 1847572111996687211429636819600973735045810472948125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082P01LogY ^ 2) * q11EdgeS003G015082P01LogH4)) = q11EdgeS003G015082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P01LogY ^ 2) 3 2 q11EdgeS003G015082P01LogH4 q11EdgeS003G015082P01LogH3 q11EdgeS003G015082P01LogH4_exact hBridge32
theorem q11EdgeS003G015082P01LogH2_exact : hsum (q11EdgeS003G015082P01LogY ^ 2) 2 4 = q11EdgeS003G015082P01LogH2 := by
  have hBridge1 : q11EdgeS003G015082P01LogY = N3.frac (14212451533) (2213235707085) := rfl
  have hInt2 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14212451533 : Int) * (14212451533 : Int) * (4898412295116039919197225 : Int) = (201993778577874050089 : Int) * 2213235707085 * 2213235707085 := rfl
  have hBridge6 : (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogY) = N3.frac (201993778577874050089) (4898412295116039919197225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P01LogY ^ 2) = (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogY) := pow_two q11EdgeS003G015082P01LogY
  have hBridge8 : (q11EdgeS003G015082P01LogY ^ 2) = N3.frac (201993778577874050089) (4898412295116039919197225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P01LogH2 = N3.frac (258583900803415487314628287606682120110246122633673342010465308046766163744) (1292881421359725964903334206655612043391513590744357964380219583818438421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P01LogH3 = N3.frac (263947338712244988547448326098800123708138004932647) (1847572111996687211429636819600973735045810472948125) := rfl
  have hInt19 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1847572111996687211429636819600973735045810472948125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1292881421359725964903334206655612043391513590744357964380219583818438421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (201993778577874050089 : Int) * (263947338712244988547448326098800123708138004932647 : Int) * (1292881421359725964903334206655612043391513590744357964380219583818438421875 : Int) = (7616531470294333961446275559711431943404484801749134421391283078479369 : Int) * 4898412295116039919197225 * 1847572111996687211429636819600973735045810472948125 := rfl
  have hBridge23 : ((q11EdgeS003G015082P01LogY ^ 2) * q11EdgeS003G015082P01LogH3) = N3.frac (7616531470294333961446275559711431943404484801749134421391283078479369) (1292881421359725964903334206655612043391513590744357964380219583818438421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1292881421359725964903334206655612043391513590744357964380219583818438421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1292881421359725964903334206655612043391513590744357964380219583818438421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1292881421359725964903334206655612043391513590744357964380219583818438421875 + (7616531470294333961446275559711431943404484801749134421391283078479369 : Int) * 5) * (1292881421359725964903334206655612043391513590744357964380219583818438421875 : Int) = (258583900803415487314628287606682120110246122633673342010465308046766163744 : Int) * 5 * 1292881421359725964903334206655612043391513590744357964380219583818438421875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082P01LogY ^ 2) * q11EdgeS003G015082P01LogH3)) = N3.frac (258583900803415487314628287606682120110246122633673342010465308046766163744) (1292881421359725964903334206655612043391513590744357964380219583818438421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1292881421359725964903334206655612043391513590744357964380219583818438421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1292881421359725964903334206655612043391513590744357964380219583818438421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (258583900803415487314628287606682120110246122633673342010465308046766163744 : Int) * 1292881421359725964903334206655612043391513590744357964380219583818438421875 = (258583900803415487314628287606682120110246122633673342010465308046766163744 : Int) * 1292881421359725964903334206655612043391513590744357964380219583818438421875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082P01LogY ^ 2) * q11EdgeS003G015082P01LogH3)) = q11EdgeS003G015082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P01LogY ^ 2) 2 3 q11EdgeS003G015082P01LogH3 q11EdgeS003G015082P01LogH2 q11EdgeS003G015082P01LogH3_exact hBridge32
theorem q11EdgeS003G015082P01LogH1_exact : hsum (q11EdgeS003G015082P01LogY ^ 2) 1 5 = q11EdgeS003G015082P01LogH1 := by
  have hBridge1 : q11EdgeS003G015082P01LogY = N3.frac (14212451533) (2213235707085) := rfl
  have hInt2 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14212451533 : Int) * (14212451533 : Int) * (4898412295116039919197225 : Int) = (201993778577874050089 : Int) * 2213235707085 * 2213235707085 := rfl
  have hBridge6 : (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogY) = N3.frac (201993778577874050089) (4898412295116039919197225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P01LogY ^ 2) = (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogY) := pow_two q11EdgeS003G015082P01LogY
  have hBridge8 : (q11EdgeS003G015082P01LogY ^ 2) = N3.frac (201993778577874050089) (4898412295116039919197225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P01LogH1 = N3.frac (2111074315844397068048767065948862263383117706138891670142611969389970445970911986191178652591538841) (6333066250515583139979406773533172561697370242879990062216505380004263378646291065724454345879296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P01LogH2 = N3.frac (258583900803415487314628287606682120110246122633673342010465308046766163744) (1292881421359725964903334206655612043391513590744357964380219583818438421875) := rfl
  have hInt19 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1292881421359725964903334206655612043391513590744357964380219583818438421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6333066250515583139979406773533172561697370242879990062216505380004263378646291065724454345879296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (201993778577874050089 : Int) * (258583900803415487314628287606682120110246122633673342010465308046766163744 : Int) * (6333066250515583139979406773533172561697370242879990062216505380004263378646291065724454345879296875 : Int) = (52232339202688055631474771138076150660958512228316070443509388549319755481630949693870631773216 : Int) * 4898412295116039919197225 * 1292881421359725964903334206655612043391513590744357964380219583818438421875 := rfl
  have hBridge23 : ((q11EdgeS003G015082P01LogY ^ 2) * q11EdgeS003G015082P01LogH2) = N3.frac (52232339202688055631474771138076150660958512228316070443509388549319755481630949693870631773216) (6333066250515583139979406773533172561697370242879990062216505380004263378646291065724454345879296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6333066250515583139979406773533172561697370242879990062216505380004263378646291065724454345879296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6333066250515583139979406773533172561697370242879990062216505380004263378646291065724454345879296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6333066250515583139979406773533172561697370242879990062216505380004263378646291065724454345879296875 + (52232339202688055631474771138076150660958512228316070443509388549319755481630949693870631773216 : Int) * 3) * (6333066250515583139979406773533172561697370242879990062216505380004263378646291065724454345879296875 : Int) = (2111074315844397068048767065948862263383117706138891670142611969389970445970911986191178652591538841 : Int) * 3 * 6333066250515583139979406773533172561697370242879990062216505380004263378646291065724454345879296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082P01LogY ^ 2) * q11EdgeS003G015082P01LogH2)) = N3.frac (2111074315844397068048767065948862263383117706138891670142611969389970445970911986191178652591538841) (6333066250515583139979406773533172561697370242879990062216505380004263378646291065724454345879296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6333066250515583139979406773533172561697370242879990062216505380004263378646291065724454345879296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6333066250515583139979406773533172561697370242879990062216505380004263378646291065724454345879296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2111074315844397068048767065948862263383117706138891670142611969389970445970911986191178652591538841 : Int) * 6333066250515583139979406773533172561697370242879990062216505380004263378646291065724454345879296875 = (2111074315844397068048767065948862263383117706138891670142611969389970445970911986191178652591538841 : Int) * 6333066250515583139979406773533172561697370242879990062216505380004263378646291065724454345879296875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082P01LogY ^ 2) * q11EdgeS003G015082P01LogH2)) = q11EdgeS003G015082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P01LogY ^ 2) 1 4 q11EdgeS003G015082P01LogH2 q11EdgeS003G015082P01LogH1 q11EdgeS003G015082P01LogH2_exact hBridge32
theorem q11EdgeS003G015082P01LogH0_exact : hsum (q11EdgeS003G015082P01LogY ^ 2) 0 6 = q11EdgeS003G015082P01LogH0 := by
  have hBridge1 : q11EdgeS003G015082P01LogY = N3.frac (14212451533) (2213235707085) := rfl
  have hInt2 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14212451533 : Int) * (14212451533 : Int) * (4898412295116039919197225 : Int) = (201993778577874050089 : Int) * 2213235707085 * 2213235707085 := rfl
  have hBridge6 : (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogY) = N3.frac (201993778577874050089) (4898412295116039919197225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P01LogY ^ 2) = (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogY) := pow_two q11EdgeS003G015082P01LogY
  have hBridge8 : (q11EdgeS003G015082P01LogY ^ 2) = N3.frac (201993778577874050089) (4898412295116039919197225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P01LogH0 = N3.frac (31022396011187887148039176313405609578830668869077729340409812249697213208259304388283908504259589678577960188261859074178724) (31021969587309971037950333153340084975026323655672944834216713125038945171158641828177443039791934512507615226517997451171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P01LogH1 = N3.frac (2111074315844397068048767065948862263383117706138891670142611969389970445970911986191178652591538841) (6333066250515583139979406773533172561697370242879990062216505380004263378646291065724454345879296875) := rfl
  have hInt19 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6333066250515583139979406773533172561697370242879990062216505380004263378646291065724454345879296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31021969587309971037950333153340084975026323655672944834216713125038945171158641828177443039791934512507615226517997451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (201993778577874050089 : Int) * (2111074315844397068048767065948862263383117706138891670142611969389970445970911986191178652591538841 : Int) * (31021969587309971037950333153340084975026323655672944834216713125038945171158641828177443039791934512507615226517997451171875 : Int) = (426423877916110088843160065524603804345213404784506193099124658268037100662560106465464467655166070344961743861623006849 : Int) * 4898412295116039919197225 * 6333066250515583139979406773533172561697370242879990062216505380004263378646291065724454345879296875 := rfl
  have hBridge23 : ((q11EdgeS003G015082P01LogY ^ 2) * q11EdgeS003G015082P01LogH1) = N3.frac (426423877916110088843160065524603804345213404784506193099124658268037100662560106465464467655166070344961743861623006849) (31021969587309971037950333153340084975026323655672944834216713125038945171158641828177443039791934512507615226517997451171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31021969587309971037950333153340084975026323655672944834216713125038945171158641828177443039791934512507615226517997451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31021969587309971037950333153340084975026323655672944834216713125038945171158641828177443039791934512507615226517997451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31021969587309971037950333153340084975026323655672944834216713125038945171158641828177443039791934512507615226517997451171875 + (426423877916110088843160065524603804345213404784506193099124658268037100662560106465464467655166070344961743861623006849 : Int) * 1) * (31021969587309971037950333153340084975026323655672944834216713125038945171158641828177443039791934512507615226517997451171875 : Int) = (31022396011187887148039176313405609578830668869077729340409812249697213208259304388283908504259589678577960188261859074178724 : Int) * 1 * 31021969587309971037950333153340084975026323655672944834216713125038945171158641828177443039791934512507615226517997451171875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082P01LogY ^ 2) * q11EdgeS003G015082P01LogH1)) = N3.frac (31022396011187887148039176313405609578830668869077729340409812249697213208259304388283908504259589678577960188261859074178724) (31021969587309971037950333153340084975026323655672944834216713125038945171158641828177443039791934512507615226517997451171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31021969587309971037950333153340084975026323655672944834216713125038945171158641828177443039791934512507615226517997451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31021969587309971037950333153340084975026323655672944834216713125038945171158641828177443039791934512507615226517997451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31022396011187887148039176313405609578830668869077729340409812249697213208259304388283908504259589678577960188261859074178724 : Int) * 31021969587309971037950333153340084975026323655672944834216713125038945171158641828177443039791934512507615226517997451171875 = (31022396011187887148039176313405609578830668869077729340409812249697213208259304388283908504259589678577960188261859074178724 : Int) * 31021969587309971037950333153340084975026323655672944834216713125038945171158641828177443039791934512507615226517997451171875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082P01LogY ^ 2) * q11EdgeS003G015082P01LogH1)) = q11EdgeS003G015082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P01LogY ^ 2) 0 5 q11EdgeS003G015082P01LogH1 q11EdgeS003G015082P01LogH0 q11EdgeS003G015082P01LogH1_exact hBridge32
theorem q11EdgeS003G015082P01LogP0_exact : (q11EdgeS003G015082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G015082P01LogP0 := by
  have hBridge1 : q11EdgeS003G015082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G015082P01LogP1_exact : (q11EdgeS003G015082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G015082P01LogP1 := by
  have hBridge1 : q11EdgeS003G015082P01LogP1 = N3.frac (201993778577874050089) (4898412295116039919197225) := rfl
  have hBridge2 : q11EdgeS003G015082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082P01LogY = N3.frac (14212451533) (2213235707085) := rfl
  have hInt4 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14212451533 : Int) * (14212451533 : Int) * (4898412295116039919197225 : Int) = (201993778577874050089 : Int) * 2213235707085 * 2213235707085 := rfl
  have hBridge8 : (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogY) = N3.frac (201993778577874050089) (4898412295116039919197225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P01LogY ^ 2) = (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogY) := pow_two q11EdgeS003G015082P01LogY
  have hBridge10 : (q11EdgeS003G015082P01LogY ^ 2) = N3.frac (201993778577874050089) (4898412295116039919197225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (201993778577874050089 : Int) * (4898412295116039919197225 : Int) = (201993778577874050089 : Int) * 1 * 4898412295116039919197225 := rfl
  have hBridge15 : (q11EdgeS003G015082P01LogP0 * (q11EdgeS003G015082P01LogY ^ 2)) = N3.frac (201993778577874050089) (4898412295116039919197225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (201993778577874050089 : Int) * 4898412295116039919197225 = (201993778577874050089 : Int) * 4898412295116039919197225 := rfl
  have hBridge19 : (q11EdgeS003G015082P01LogP0 * (q11EdgeS003G015082P01LogY ^ 2)) = q11EdgeS003G015082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P01LogY ^ 2) 0 q11EdgeS003G015082P01LogP0 q11EdgeS003G015082P01LogP1 q11EdgeS003G015082P01LogP0_exact hBridge19
theorem q11EdgeS003G015082P01LogP2_exact : (q11EdgeS003G015082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G015082P01LogP2 := by
  have hBridge1 : q11EdgeS003G015082P01LogP2 = N3.frac (40801486584167209505215110250264080907921) (23994443012943989758826452202610048507088447700625) := rfl
  have hBridge2 : q11EdgeS003G015082P01LogP1 = N3.frac (201993778577874050089) (4898412295116039919197225) := rfl
  have hBridge3 : q11EdgeS003G015082P01LogY = N3.frac (14212451533) (2213235707085) := rfl
  have hInt4 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14212451533 : Int) * (14212451533 : Int) * (4898412295116039919197225 : Int) = (201993778577874050089 : Int) * 2213235707085 * 2213235707085 := rfl
  have hBridge8 : (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogY) = N3.frac (201993778577874050089) (4898412295116039919197225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P01LogY ^ 2) = (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogY) := pow_two q11EdgeS003G015082P01LogY
  have hBridge10 : (q11EdgeS003G015082P01LogY ^ 2) = N3.frac (201993778577874050089) (4898412295116039919197225) := hBridge9.trans hBridge8
  have hInt11 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23994443012943989758826452202610048507088447700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (201993778577874050089 : Int) * (201993778577874050089 : Int) * (23994443012943989758826452202610048507088447700625 : Int) = (40801486584167209505215110250264080907921 : Int) * 4898412295116039919197225 * 4898412295116039919197225 := rfl
  have hBridge15 : (q11EdgeS003G015082P01LogP1 * (q11EdgeS003G015082P01LogY ^ 2)) = N3.frac (40801486584167209505215110250264080907921) (23994443012943989758826452202610048507088447700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23994443012943989758826452202610048507088447700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23994443012943989758826452202610048507088447700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40801486584167209505215110250264080907921 : Int) * 23994443012943989758826452202610048507088447700625 = (40801486584167209505215110250264080907921 : Int) * 23994443012943989758826452202610048507088447700625 := rfl
  have hBridge19 : (q11EdgeS003G015082P01LogP1 * (q11EdgeS003G015082P01LogY ^ 2)) = q11EdgeS003G015082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P01LogY ^ 2) 1 q11EdgeS003G015082P01LogP1 q11EdgeS003G015082P01LogP2 q11EdgeS003G015082P01LogP1_exact hBridge19
theorem q11EdgeS003G015082P01LogP3_exact : (q11EdgeS003G015082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G015082P01LogP3 := by
  have hBridge1 : q11EdgeS003G015082P01LogP3 = N3.frac (8241646446730369933720614362105400727769395731599488550854969) (117534674669065996809394018786873822126501235522214360398201780347130765625) := rfl
  have hBridge2 : q11EdgeS003G015082P01LogP2 = N3.frac (40801486584167209505215110250264080907921) (23994443012943989758826452202610048507088447700625) := rfl
  have hBridge3 : q11EdgeS003G015082P01LogY = N3.frac (14212451533) (2213235707085) := rfl
  have hInt4 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14212451533 : Int) * (14212451533 : Int) * (4898412295116039919197225 : Int) = (201993778577874050089 : Int) * 2213235707085 * 2213235707085 := rfl
  have hBridge8 : (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogY) = N3.frac (201993778577874050089) (4898412295116039919197225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P01LogY ^ 2) = (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogY) := pow_two q11EdgeS003G015082P01LogY
  have hBridge10 : (q11EdgeS003G015082P01LogY ^ 2) = N3.frac (201993778577874050089) (4898412295116039919197225) := hBridge9.trans hBridge8
  have hInt11 : (23994443012943989758826452202610048507088447700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (117534674669065996809394018786873822126501235522214360398201780347130765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40801486584167209505215110250264080907921 : Int) * (201993778577874050089 : Int) * (117534674669065996809394018786873822126501235522214360398201780347130765625 : Int) = (8241646446730369933720614362105400727769395731599488550854969 : Int) * 23994443012943989758826452202610048507088447700625 * 4898412295116039919197225 := rfl
  have hBridge15 : (q11EdgeS003G015082P01LogP2 * (q11EdgeS003G015082P01LogY ^ 2)) = N3.frac (8241646446730369933720614362105400727769395731599488550854969) (117534674669065996809394018786873822126501235522214360398201780347130765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (117534674669065996809394018786873822126501235522214360398201780347130765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (117534674669065996809394018786873822126501235522214360398201780347130765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8241646446730369933720614362105400727769395731599488550854969 : Int) * 117534674669065996809394018786873822126501235522214360398201780347130765625 = (8241646446730369933720614362105400727769395731599488550854969 : Int) * 117534674669065996809394018786873822126501235522214360398201780347130765625 := rfl
  have hBridge19 : (q11EdgeS003G015082P01LogP2 * (q11EdgeS003G015082P01LogY ^ 2)) = q11EdgeS003G015082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P01LogY ^ 2) 2 q11EdgeS003G015082P01LogP2 q11EdgeS003G015082P01LogP3 q11EdgeS003G015082P01LogP2_exact hBridge19
theorem q11EdgeS003G015082P01LogP4_exact : (q11EdgeS003G015082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G015082P01LogP4 := by
  have hBridge1 : q11EdgeS003G015082P01LogP4 = N3.frac (1664761307477976781823531156839095841225238880259283517498525965306428379680542241) (575733295501416649089036979412106596517942749352726369292409580000387579876935551429495849625390625) := rfl
  have hBridge2 : q11EdgeS003G015082P01LogP3 = N3.frac (8241646446730369933720614362105400727769395731599488550854969) (117534674669065996809394018786873822126501235522214360398201780347130765625) := rfl
  have hBridge3 : q11EdgeS003G015082P01LogY = N3.frac (14212451533) (2213235707085) := rfl
  have hInt4 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14212451533 : Int) * (14212451533 : Int) * (4898412295116039919197225 : Int) = (201993778577874050089 : Int) * 2213235707085 * 2213235707085 := rfl
  have hBridge8 : (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogY) = N3.frac (201993778577874050089) (4898412295116039919197225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P01LogY ^ 2) = (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogY) := pow_two q11EdgeS003G015082P01LogY
  have hBridge10 : (q11EdgeS003G015082P01LogY ^ 2) = N3.frac (201993778577874050089) (4898412295116039919197225) := hBridge9.trans hBridge8
  have hInt11 : (117534674669065996809394018786873822126501235522214360398201780347130765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (575733295501416649089036979412106596517942749352726369292409580000387579876935551429495849625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8241646446730369933720614362105400727769395731599488550854969 : Int) * (201993778577874050089 : Int) * (575733295501416649089036979412106596517942749352726369292409580000387579876935551429495849625390625 : Int) = (1664761307477976781823531156839095841225238880259283517498525965306428379680542241 : Int) * 117534674669065996809394018786873822126501235522214360398201780347130765625 * 4898412295116039919197225 := rfl
  have hBridge15 : (q11EdgeS003G015082P01LogP3 * (q11EdgeS003G015082P01LogY ^ 2)) = N3.frac (1664761307477976781823531156839095841225238880259283517498525965306428379680542241) (575733295501416649089036979412106596517942749352726369292409580000387579876935551429495849625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (575733295501416649089036979412106596517942749352726369292409580000387579876935551429495849625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (575733295501416649089036979412106596517942749352726369292409580000387579876935551429495849625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1664761307477976781823531156839095841225238880259283517498525965306428379680542241 : Int) * 575733295501416649089036979412106596517942749352726369292409580000387579876935551429495849625390625 = (1664761307477976781823531156839095841225238880259283517498525965306428379680542241 : Int) * 575733295501416649089036979412106596517942749352726369292409580000387579876935551429495849625390625 := rfl
  have hBridge19 : (q11EdgeS003G015082P01LogP3 * (q11EdgeS003G015082P01LogY ^ 2)) = q11EdgeS003G015082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P01LogY ^ 2) 3 q11EdgeS003G015082P01LogP3 q11EdgeS003G015082P01LogP4 q11EdgeS003G015082P01LogP3_exact hBridge19
theorem q11EdgeS003G015082P01LogP5_exact : (q11EdgeS003G015082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G015082P01LogP5 := by
  have hBridge1 : q11EdgeS003G015082P01LogP5 = N3.frac (336271426927718541140574272754509775559261935441727581094599845861537697757245230061381274794314309449) (2820179053391815548904575741212734997729665786879358621292428465912631379196240166197949367253812228409783202410727041015625) := rfl
  have hBridge2 : q11EdgeS003G015082P01LogP4 = N3.frac (1664761307477976781823531156839095841225238880259283517498525965306428379680542241) (575733295501416649089036979412106596517942749352726369292409580000387579876935551429495849625390625) := rfl
  have hBridge3 : q11EdgeS003G015082P01LogY = N3.frac (14212451533) (2213235707085) := rfl
  have hInt4 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14212451533 : Int) * (14212451533 : Int) * (4898412295116039919197225 : Int) = (201993778577874050089 : Int) * 2213235707085 * 2213235707085 := rfl
  have hBridge8 : (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogY) = N3.frac (201993778577874050089) (4898412295116039919197225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P01LogY ^ 2) = (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogY) := pow_two q11EdgeS003G015082P01LogY
  have hBridge10 : (q11EdgeS003G015082P01LogY ^ 2) = N3.frac (201993778577874050089) (4898412295116039919197225) := hBridge9.trans hBridge8
  have hInt11 : (575733295501416649089036979412106596517942749352726369292409580000387579876935551429495849625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2820179053391815548904575741212734997729665786879358621292428465912631379196240166197949367253812228409783202410727041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1664761307477976781823531156839095841225238880259283517498525965306428379680542241 : Int) * (201993778577874050089 : Int) * (2820179053391815548904575741212734997729665786879358621292428465912631379196240166197949367253812228409783202410727041015625 : Int) = (336271426927718541140574272754509775559261935441727581094599845861537697757245230061381274794314309449 : Int) * 575733295501416649089036979412106596517942749352726369292409580000387579876935551429495849625390625 * 4898412295116039919197225 := rfl
  have hBridge15 : (q11EdgeS003G015082P01LogP4 * (q11EdgeS003G015082P01LogY ^ 2)) = N3.frac (336271426927718541140574272754509775559261935441727581094599845861537697757245230061381274794314309449) (2820179053391815548904575741212734997729665786879358621292428465912631379196240166197949367253812228409783202410727041015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2820179053391815548904575741212734997729665786879358621292428465912631379196240166197949367253812228409783202410727041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2820179053391815548904575741212734997729665786879358621292428465912631379196240166197949367253812228409783202410727041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (336271426927718541140574272754509775559261935441727581094599845861537697757245230061381274794314309449 : Int) * 2820179053391815548904575741212734997729665786879358621292428465912631379196240166197949367253812228409783202410727041015625 = (336271426927718541140574272754509775559261935441727581094599845861537697757245230061381274794314309449 : Int) * 2820179053391815548904575741212734997729665786879358621292428465912631379196240166197949367253812228409783202410727041015625 := rfl
  have hBridge19 : (q11EdgeS003G015082P01LogP4 * (q11EdgeS003G015082P01LogY ^ 2)) = q11EdgeS003G015082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P01LogY ^ 2) 4 q11EdgeS003G015082P01LogP4 q11EdgeS003G015082P01LogP5 q11EdgeS003G015082P01LogP4_exact hBridge19
theorem q11EdgeS003G015082P01LogP6_exact : (q11EdgeS003G015082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G015082P01LogP6 := by
  have hBridge1 : q11EdgeS003G015082P01LogP6 = N3.frac (67924736152903332453560954068848120587111711273639732621423566801943265234210005804909648633306691620080868752940871990961) (13814399749563184086603640357878227652828187658156397213986865759838428522239865258385287302095679254584454524355692835963327649775393443398681640625) := rfl
  have hBridge2 : q11EdgeS003G015082P01LogP5 = N3.frac (336271426927718541140574272754509775559261935441727581094599845861537697757245230061381274794314309449) (2820179053391815548904575741212734997729665786879358621292428465912631379196240166197949367253812228409783202410727041015625) := rfl
  have hBridge3 : q11EdgeS003G015082P01LogY = N3.frac (14212451533) (2213235707085) := rfl
  have hInt4 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14212451533 : Int) * (14212451533 : Int) * (4898412295116039919197225 : Int) = (201993778577874050089 : Int) * 2213235707085 * 2213235707085 := rfl
  have hBridge8 : (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogY) = N3.frac (201993778577874050089) (4898412295116039919197225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P01LogY ^ 2) = (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogY) := pow_two q11EdgeS003G015082P01LogY
  have hBridge10 : (q11EdgeS003G015082P01LogY ^ 2) = N3.frac (201993778577874050089) (4898412295116039919197225) := hBridge9.trans hBridge8
  have hInt11 : (2820179053391815548904575741212734997729665786879358621292428465912631379196240166197949367253812228409783202410727041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13814399749563184086603640357878227652828187658156397213986865759838428522239865258385287302095679254584454524355692835963327649775393443398681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (336271426927718541140574272754509775559261935441727581094599845861537697757245230061381274794314309449 : Int) * (201993778577874050089 : Int) * (13814399749563184086603640357878227652828187658156397213986865759838428522239865258385287302095679254584454524355692835963327649775393443398681640625 : Int) = (67924736152903332453560954068848120587111711273639732621423566801943265234210005804909648633306691620080868752940871990961 : Int) * 2820179053391815548904575741212734997729665786879358621292428465912631379196240166197949367253812228409783202410727041015625 * 4898412295116039919197225 := rfl
  have hBridge15 : (q11EdgeS003G015082P01LogP5 * (q11EdgeS003G015082P01LogY ^ 2)) = N3.frac (67924736152903332453560954068848120587111711273639732621423566801943265234210005804909648633306691620080868752940871990961) (13814399749563184086603640357878227652828187658156397213986865759838428522239865258385287302095679254584454524355692835963327649775393443398681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13814399749563184086603640357878227652828187658156397213986865759838428522239865258385287302095679254584454524355692835963327649775393443398681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13814399749563184086603640357878227652828187658156397213986865759838428522239865258385287302095679254584454524355692835963327649775393443398681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67924736152903332453560954068848120587111711273639732621423566801943265234210005804909648633306691620080868752940871990961 : Int) * 13814399749563184086603640357878227652828187658156397213986865759838428522239865258385287302095679254584454524355692835963327649775393443398681640625 = (67924736152903332453560954068848120587111711273639732621423566801943265234210005804909648633306691620080868752940871990961 : Int) * 13814399749563184086603640357878227652828187658156397213986865759838428522239865258385287302095679254584454524355692835963327649775393443398681640625 := rfl
  have hBridge19 : (q11EdgeS003G015082P01LogP5 * (q11EdgeS003G015082P01LogY ^ 2)) = q11EdgeS003G015082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P01LogY ^ 2) 5 q11EdgeS003G015082P01LogP5 q11EdgeS003G015082P01LogP6 q11EdgeS003G015082P01LogP5_exact hBridge19
def q11EdgeS003G015082P01LogPositive : QI := ⟨((1538368148937 : Rat) / 1099511627776), ((1538368148939 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G015082P01LogPositive_exact : logPos q11EdgeS003G015082P01LogArgument q11EdgeS003G015082P01LogK = q11EdgeS003G015082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G015082P01LogArgument q11EdgeS003G015082P01LogK q11EdgeS003G015082P01LogDown q11EdgeS003G015082P01LogUp q11EdgeS003G015082P01LogY q11EdgeS003G015082P01LogH0 q11EdgeS003G015082P01LogP6 q11EdgeS003G015082P01LogPositive
    q11EdgeS003G015082P01LogDown_exact q11EdgeS003G015082P01LogUp_exact q11EdgeS003G015082P01LogY_exact q11EdgeS003G015082P01LogH0_exact q11EdgeS003G015082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P01LogDown = N3.frac (1113724079309) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G015082P01LogUp = N3.frac (556862039655) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G015082P01LogY = N3.frac (14212451533) (2213235707085) := rfl
  have hBridge7 : q11EdgeS003G015082P01LogH0 = N3.frac (31022396011187887148039176313405609578830668869077729340409812249697213208259304388283908504259589678577960188261859074178724) (31021969587309971037950333153340084975026323655672944834216713125038945171158641828177443039791934512507615226517997451171875) := rfl
  have hBridge8 : q11EdgeS003G015082P01LogP6 = N3.frac (67924736152903332453560954068848120587111711273639732621423566801943265234210005804909648633306691620080868752940871990961) (13814399749563184086603640357878227652828187658156397213986865759838428522239865258385287302095679254584454524355692835963327649775393443398681640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1113724079309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1113724079308 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G015082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2213235707085 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2213235707084 rfl
  have hInt15 : (0 : Int) * 2213235707085 ≤ (14212451533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14212451533 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G015082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31021969587309971037950333153340084975026323655672944834216713125038945171158641828177443039791934512507615226517997451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (68658930794739349393248876965743960699176370002551372131661825175420169834051842995294560223021213972069806562309672531322612527490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14212451533 : Int) * (31022396011187887148039176313405609578830668869077729340409812249697213208259304388283908504259589678577960188261859074178724 : Int) * (68658930794739349393248876965743960699176370002551372131661825175420169834051842995294560223021213972069806562309672531322612527490234375 : Int) = (440904299746540371848180389339518844309451424115739150660266514956451336647552798914779262660595942357256307537675227604241366629783892 : Int) * 2213235707085 * 31021969587309971037950333153340084975026323655672944834216713125038945171158641828177443039791934512507615226517997451171875 := rfl
  have hBridge21 : (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogH0) = N3.frac (440904299746540371848180389339518844309451424115739150660266514956451336647552798914779262660595942357256307537675227604241366629783892) (68658930794739349393248876965743960699176370002551372131661825175420169834051842995294560223021213972069806562309672531322612527490234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (68658930794739349393248876965743960699176370002551372131661825175420169834051842995294560223021213972069806562309672531322612527490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (68658930794739349393248876965743960699176370002551372131661825175420169834051842995294560223021213972069806562309672531322612527490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (440904299746540371848180389339518844309451424115739150660266514956451336647552798914779262660595942357256307537675227604241366629783892 : Int) * (68658930794739349393248876965743960699176370002551372131661825175420169834051842995294560223021213972069806562309672531322612527490234375 : Int) = (881808599493080743696360778679037688618902848231478301320533029912902673295105597829558525321191884714512615075350455208482733259567784 : Int) * 1 * 68658930794739349393248876965743960699176370002551372131661825175420169834051842995294560223021213972069806562309672531322612527490234375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogH0)) = N3.frac (881808599493080743696360778679037688618902848231478301320533029912902673295105597829558525321191884714512615075350455208482733259567784) (68658930794739349393248876965743960699176370002551372131661825175420169834051842995294560223021213972069806562309672531322612527490234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (13814399749563184086603640357878227652828187658156397213986865759838428522239865258385287302095679254584454524355692835963327649775393443398681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (30574522797679320651798227843603661629533793811618844055414344891878980145774779833117487567414602677343590937061399187848364388080174149134554086445479736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14212451533 : Int) * (67924736152903332453560954068848120587111711273639732621423566801943265234210005804909648633306691620080868752940871990961 : Int) * (30574522797679320651798227843603661629533793811618844055414344891878980145774779833117487567414602677343590937061399187848364388080174149134554086445479736328125 : Int) = (965377020464951489730421032964743058982464700933294400385061480636606467356973601045927034644931044174976596691706294386290426593213 : Int) * 2213235707085 * 13814399749563184086603640357878227652828187658156397213986865759838428522239865258385287302095679254584454524355692835963327649775393443398681640625 := rfl
  have hBridge31 : (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogP6) = N3.frac (965377020464951489730421032964743058982464700933294400385061480636606467356973601045927034644931044174976596691706294386290426593213) (30574522797679320651798227843603661629533793811618844055414344891878980145774779833117487567414602677343590937061399187848364388080174149134554086445479736328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2213235707085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (14212451533 : Int) * (14212451533 : Int) * (4898412295116039919197225 : Int) = (201993778577874050089 : Int) * 2213235707085 * 2213235707085 := rfl
  have hBridge36 : (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogY) = N3.frac (201993778577874050089) (4898412295116039919197225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G015082P01LogY ^ 2) = (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogY) := pow_two q11EdgeS003G015082P01LogY
  have hBridge38 : (q11EdgeS003G015082P01LogY ^ 2) = N3.frac (201993778577874050089) (4898412295116039919197225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4898412295116039919197225 - (201993778577874050089 : Int) * 1) * (4898412295116039919197225 : Int) = (4898210301337462045147136 : Int) * 1 * 4898412295116039919197225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G015082P01LogY ^ 2)) = N3.frac (4898210301337462045147136) (4898412295116039919197225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (30574522797679320651798227843603661629533793811618844055414344891878980145774779833117487567414602677343590937061399187848364388080174149134554086445479736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4898412295116039919197225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (30573262008873471001059833230901703322943934222496356208651085086955110486037833316640325190507404296428137104814030499011551900948796640760677636505600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4898210301337462045147136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (965377020464951489730421032964743058982464700933294400385061480636606467356973601045927034644931044174976596691706294386290426593213 : Int) * 4898412295116039919197225 * (30573262008873471001059833230901703322943934222496356208651085086955110486037833316640325190507404296428137104814030499011551900948796640760677636505600000000000 : Int) = (965377020464951489730421032964743058982464700933294400385061480636606467356973601045927034644931044174976596691706294386290426593213 : Int) * 30574522797679320651798227843603661629533793811618844055414344891878980145774779833117487567414602677343590937061399187848364388080174149134554086445479736328125 * (4898210301337462045147136 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogP6) / ((1 : Rat) - (q11EdgeS003G015082P01LogY ^ 2))) = N3.frac (965377020464951489730421032964743058982464700933294400385061480636606467356973601045927034644931044174976596691706294386290426593213) (30573262008873471001059833230901703322943934222496356208651085086955110486037833316640325190507404296428137104814030499011551900948796640760677636505600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (30573262008873471001059833230901703322943934222496356208651085086955110486037833316640325190507404296428137104814030499011551900948796640760677636505600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15286631004436735500529916615450851661471967111248178104325542543477555243018916658320162595253702148214068552407015249505775950474398320380338818252800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (965377020464951489730421032964743058982464700933294400385061480636606467356973601045927034644931044174976596691706294386290426593213 : Int) * (15286631004436735500529916615450851661471967111248178104325542543477555243018916658320162595253702148214068552407015249505775950474398320380338818252800000000000 : Int) = (965377020464951489730421032964743058982464700933294400385061480636606467356973601045927034644931044174976596691706294386290426593213 : Int) * 1 * 30573262008873471001059833230901703322943934222496356208651085086955110486037833316640325190507404296428137104814030499011551900948796640760677636505600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogP6) / ((1 : Rat) - (q11EdgeS003G015082P01LogY ^ 2)))) = N3.frac (965377020464951489730421032964743058982464700933294400385061480636606467356973601045927034644931044174976596691706294386290426593213) (15286631004436735500529916615450851661471967111248178104325542543477555243018916658320162595253702148214068552407015249505775950474398320380338818252800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G015082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G015082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G015082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G015082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((556862039655 : Int) * 1099511627776 - (1113724079309 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G015082P01LogUp - q11EdgeS003G015082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1113724079309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1113724079309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1113724079309 : Int) = (1 : Int) * 1099511627776 * (1113724079309 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G015082P01LogUp - q11EdgeS003G015082P01LogDown) / q11EdgeS003G015082P01LogDown) = N3.frac (1) (1113724079309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (68658930794739349393248876965743960699176370002551372131661825175420169834051842995294560223021213972069806562309672531322612527490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (15286631004436735500529916615450851661471967111248178104325542543477555243018916658320162595253702148214068552407015249505775950474398320380338818252800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (56050980349601363501943027589986456092063879407909986382526989326084369224402694413840596182596907876784918025492389248187845151739460508061242333593600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((881808599493080743696360778679037688618902848231478301320533029912902673295105597829558525321191884714512615075350455208482733259567784 : Int) * 15286631004436735500529916615450851661471967111248178104325542543477555243018916658320162595253702148214068552407015249505775950474398320380338818252800000000000 - (965377020464951489730421032964743058982464700933294400385061480636606467356973601045927034644931044174976596691706294386290426593213 : Int) * 68658930794739349393248876965743960699176370002551372131661825175420169834051842995294560223021213972069806562309672531322612527490234375) * (56050980349601363501943027589986456092063879407909986382526989326084369224402694413840596182596907876784918025492389248187845151739460508061242333593600000000000 : Int) = (719880660974161401735253657052109637444455969503588498822503280455006275786599883267592051379624696682855755130159547684954396103537891378253847191208110069323 : Int) * 68658930794739349393248876965743960699176370002551372131661825175420169834051842995294560223021213972069806562309672531322612527490234375 * 15286631004436735500529916615450851661471967111248178104325542543477555243018916658320162595253702148214068552407015249505775950474398320380338818252800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogP6) / ((1 : Rat) - (q11EdgeS003G015082P01LogY ^ 2))))) = N3.frac (719880660974161401735253657052109637444455969503588498822503280455006275786599883267592051379624696682855755130159547684954396103537891378253847191208110069323) (56050980349601363501943027589986456092063879407909986382526989326084369224402694413840596182596907876784918025492389248187845151739460508061242333593600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G015082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (56050980349601363501943027589986456092063879407909986382526989326084369224402694413840596182596907876784918025492389248187845151739460508061242333593600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (547372854976575815448662378808461485274061322342870960766865130137542668207057562635162072095672928484227715092699113751834425309955669024035569664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((719880660974161401735253657052109637444455969503588498822503280455006275786599883267592051379624696682855755130159547684954396103537891378253847191208110069323 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 56050980349601363501943027589986456092063879407909986382526989326084369224402694413840596182596907876784918025492389248187845151739460508061242333593600000000000) * (547372854976575815448662378808461485274061322342870960766865130137542668207057562635162072095672928484227715092699113751834425309955669024035569664000000000000000000000 : Int) = (765849986863948505300353188318123874252165241084270792919722024369947571648722327995988227924650277278020622756251424367764038410386622101608981335500615670940409873651 : Int) * 56050980349601363501943027589986456092063879407909986382526989326084369224402694413840596182596907876784918025492389248187845151739460508061242333593600000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogP6) / ((1 : Rat) - (q11EdgeS003G015082P01LogY ^ 2))))) + ((q11EdgeS003G015082P01LogK : Rat) * L2.lo)) = N3.frac (765849986863948505300353188318123874252165241084270792919722024369947571648722327995988227924650277278020622756251424367764038410386622101608981335500615670940409873651) (547372854976575815448662378808461485274061322342870960766865130137542668207057562635162072095672928484227715092699113751834425309955669024035569664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (68658930794739349393248876965743960699176370002551372131661825175420169834051842995294560223021213972069806562309672531322612527490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (15286631004436735500529916615450851661471967111248178104325542543477555243018916658320162595253702148214068552407015249505775950474398320380338818252800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (33630588209760818101165816553991873655238327644745991829516193595650621534641616648304357709558144726070950815295433548912707091043676304836745400156160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((881808599493080743696360778679037688618902848231478301320533029912902673295105597829558525321191884714512615075350455208482733259567784 : Int) * 15286631004436735500529916615450851661471967111248178104325542543477555243018916658320162595253702148214068552407015249505775950474398320380338818252800000000000 + (965377020464951489730421032964743058982464700933294400385061480636606467356973601045927034644931044174976596691706294386290426593213 : Int) * 68658930794739349393248876965743960699176370002551372131661825175420169834051842995294560223021213972069806562309672531322612527490234375) * (33630588209760818101165816553991873655238327644745991829516193595650621534641616648304357709558144726070950815295433548912707091043676304836745400156160000000000 : Int) = (431928396584496841041152198478924672512460136516005644338371427795848449578455291654825745628843274380397297680174681048669232032019760270460003614402743051731 : Int) * 68658930794739349393248876965743960699176370002551372131661825175420169834051842995294560223021213972069806562309672531322612527490234375 * 15286631004436735500529916615450851661471967111248178104325542543477555243018916658320162595253702148214068552407015249505775950474398320380338818252800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogP6) / ((1 : Rat) - (q11EdgeS003G015082P01LogY ^ 2))))) = N3.frac (431928396584496841041152198478924672512460136516005644338371427795848449578455291654825745628843274380397297680174681048669232032019760270460003614402743051731) (33630588209760818101165816553991873655238327644745991829516193595650621534641616648304357709558144726070950815295433548912707091043676304836745400156160000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (33630588209760818101165816553991873655238327644745991829516193595650621534641616648304357709558144726070950815295433548912707091043676304836745400156160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1113724079309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (33630588209760818101165816553991873655238327644745991829516193595650621534641616648304357709558144726070950815295433548912707091043676304836745400156160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((431928396584496841041152198478924672512460136516005644338371427795848449578455291654825745628843274380397297680174681048669232032019760270460003614402743051731 : Int) * 1113724079309 + (1 : Int) * 33630588209760818101165816553991873655238327644745991829516193595650621534641616648304357709558144726070950815295433548912707091043676304836745400156160000000000) * (33630588209760818101165816553991873655238327644745991829516193595650621534641616648304357709558144726070950815295433548912707091043676304836745400156160000000000 : Int) = (431928396614693358144945636634528780775535774123682756995979474374066776133089438726418031102974916548162144305378708093959853958061376288979090472642743051731 : Int) * 33630588209760818101165816553991873655238327644745991829516193595650621534641616648304357709558144726070950815295433548912707091043676304836745400156160000000000 * 1113724079309 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogP6) / ((1 : Rat) - (q11EdgeS003G015082P01LogY ^ 2))))) + ((q11EdgeS003G015082P01LogUp - q11EdgeS003G015082P01LogDown) / q11EdgeS003G015082P01LogDown)) = N3.frac (431928396614693358144945636634528780775535774123682756995979474374066776133089438726418031102974916548162144305378708093959853958061376288979090472642743051731) (33630588209760818101165816553991873655238327644745991829516193595650621534641616648304357709558144726070950815295433548912707091043676304836745400156160000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G015082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (33630588209760818101165816553991873655238327644745991829516193595650621534641616648304357709558144726070950815295433548912707091043676304836745400156160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1642118564929727446345987136425384455822183967028612882300595390412628004621172687905486216287018785452683145278097341255503275929867007072106708992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((431928396614693358144945636634528780775535774123682756995979474374066776133089438726418031102974916548162144305378708093959853958061376288979090472642743051731 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 33630588209760818101165816553991873655238327644745991829516193595650621534641616648304357709558144726070950815295433548912707091043676304836745400156160000000000) * (1642118564929727446345987136425384455822183967028612882300595390412628004621172687905486216287018785452683145278097341255503275929867007072106708992000000000000000000000 : Int) = (2297549960593319955216052466264077903738487609264995650488314225521490908028206139063998084327880682021320530702660487406765216692416189964975977030916164865351048507687 : Int) * 33630588209760818101165816553991873655238327644745991829516193595650621534641616648304357709558144726070950815295433548912707091043676304836745400156160000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogP6) / ((1 : Rat) - (q11EdgeS003G015082P01LogY ^ 2))))) + ((q11EdgeS003G015082P01LogUp - q11EdgeS003G015082P01LogDown) / q11EdgeS003G015082P01LogDown)) + ((q11EdgeS003G015082P01LogK : Rat) * L2.hi)) = N3.frac (2297549960593319955216052466264077903738487609264995650488314225521490908028206139063998084327880682021320530702660487406765216692416189964975977030916164865351048507687) (1642118564929727446345987136425384455822183967028612882300595390412628004621172687905486216287018785452683145278097341255503275929867007072106708992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (547372854976575815448662378808461485274061322342870960766865130137542668207057562635162072095672928484227715092699113751834425309955669024035569664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1538368148937 : Int) * 547372854976575815448662378808461485274061322342870960766865130137542668207057562635162072095672928484227715092699113751834425309955669024035569664000000000000000000000 ≤ (765849986863948505300353188318123874252165241084270792919722024369947571648722327995988227924650277278020622756251424367764038410386622101608981335500615670940409873651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 332352807033426035127857927490338324265170759964718454415868619717971655043979764356221285822830166874678301008863481889897338399240471203493265037864440874633502130176 rfl
  have hInt114 : (765849986863948505300353188318123874252165241084270792919722024369947571648722327995988227924650277278020622756251424367764038410386622101608981335500615670940409873651 : Int) * 1099511627776 < ((1538368148937 : Int)+1) * 547372854976575815448662378808461485274061322342870960766865130137542668207057562635162072095672928484227715092699113751834425309955669024035569664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215020047943149780320804451318123161008890562378152506350996510419571013163077798278940786272842761609549414083835631861937086910715197820542304626135559125366497869823 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogP6) / ((1 : Rat) - (q11EdgeS003G015082P01LogY ^ 2))))) + ((q11EdgeS003G015082P01LogK : Rat) * L2.lo))) = N3.frac (1538368148937) 1099511627776 := root129_rdn_cert (1538368148937 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1642118564929727446345987136425384455822183967028612882300595390412628004621172687905486216287018785452683145278097341255503275929867007072106708992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1538368148939 : Int)-1) * 1642118564929727446345987136425384455822183967028612882300595390412628004621172687905486216287018785452683145278097341255503275929867007072106708992000000000000000000000 < (2297549960593319955216052466264077903738487609264995650488314225521490908028206139063998084327880682021320530702660487406765216692416189964975977030916164865351048507687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 976103027455325979957661957006760849053202779418549724941255267423300667527943893559207294290062063032075460682096942311333364811819929964540057197311206355269018714111 rfl
  have hInt118 : (2297549960593319955216052466264077903738487609264995650488314225521490908028206139063998084327880682021320530702660487406765216692416189964975977030916164865351048507687 : Int) * 1099511627776 ≤ (1538368148939 : Int) * 1642118564929727446345987136425384455822183967028612882300595390412628004621172687905486216287018785452683145278097341255503275929867007072106708992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 666015537474401466388325179418623606768981187610063157359340122989327337093228794346278921996956722420607684596000398944169911118047077107566651794688793644730981285888 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogP6) / ((1 : Rat) - (q11EdgeS003G015082P01LogY ^ 2))))) + ((q11EdgeS003G015082P01LogUp - q11EdgeS003G015082P01LogDown) / q11EdgeS003G015082P01LogDown)) + ((q11EdgeS003G015082P01LogK : Rat) * L2.hi))) = N3.frac (1538368148939) 1099511627776 := root129_rup_cert (1538368148939 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G015082P01LogPositive.lo = N3.frac (1538368148937) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G015082P01LogPositive.hi = N3.frac (1538368148939) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1538368148937 : Int) * 1099511627776 = (1538368148937 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogP6) / ((1 : Rat) - (q11EdgeS003G015082P01LogY ^ 2))))) + ((q11EdgeS003G015082P01LogK : Rat) * L2.lo))) = q11EdgeS003G015082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1538368148939 : Int) * 1099511627776 = (1538368148939 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082P01LogY * q11EdgeS003G015082P01LogP6) / ((1 : Rat) - (q11EdgeS003G015082P01LogY ^ 2))))) + ((q11EdgeS003G015082P01LogUp - q11EdgeS003G015082P01LogDown) / q11EdgeS003G015082P01LogDown)) + ((q11EdgeS003G015082P01LogK : Rat) * L2.hi))) = q11EdgeS003G015082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G015082P01LogValue : QI := ⟨((1538368148937 : Rat) / 1099511627776), ((1538368148939 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G015082P01LogValue_exact : logI q11EdgeS003G015082P01LogArgument = q11EdgeS003G015082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G015082P01LogArgument q11EdgeS003G015082P01LogK q11EdgeS003G015082P01LogPositive q11EdgeS003G015082P01LogValue q11EdgeS003G015082P01LogK_exact q11EdgeS003G015082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P01LogArgument = N3.frac (26079841886972854383900367497323905194965009) (6436757976683940292625235348358588506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6436757976683940292625235348358588506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6436757976683940292625235348358588506249999 rfl
  have hInt7 : (0 : Int) * 6436757976683940292625235348358588506250000 < (26079841886972854383900367497323905194965009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26079841886972854383900367497323905194965008 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G015082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082P01LogPositive.lo = N3.frac (1538368148937) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G015082P01LogPositive.hi = N3.frac (1538368148939) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G015082P01LogValue.lo = N3.frac (1538368148937) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G015082P01LogValue.hi = N3.frac (1538368148939) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1538368148937 : Int) * 1099511627776 = (1538368148937 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G015082P01LogPositive.lo = q11EdgeS003G015082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1538368148939 : Int) * 1099511627776 = (1538368148939 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G015082P01LogPositive.hi = q11EdgeS003G015082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G015082P01AtanMagnitude : Rat := ((5059027338378406452503 : Rat) / 697197444425000000000)
def q11EdgeS003G015082P01AtanReduced : Rat := ((697197444425000000000 : Rat) / 5059027338378406452503)
def q11EdgeS003G015082P01AtanRatio : Rat := ((-2270237560678406452503 : Rat) / 20933306797938625810012)
def q11EdgeS003G015082P01AtanDown : Rat := ((-7452694347 : Rat) / 68719476736)
def q11EdgeS003G015082P01AtanUp : Rat := ((-119243109551 : Rat) / 1099511627776)
def q11EdgeS003G015082P01AtanIndex : Nat := 1
theorem q11EdgeS003G015082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G015082P01AtanArgument = q11EdgeS003G015082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G015082P01AtanArgument = N3.frac (5059027338378406452503) (697197444425000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (697197444425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 697197444424999999999 rfl
  have hInt5 : (0 : Int) * 697197444425000000000 ≤ (5059027338378406452503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5059027338378406452503 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G015082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G015082P01AtanMagnitude = N3.frac (5059027338378406452503) (697197444425000000000) := rfl
  have hInt8 : (697197444425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (697197444425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5059027338378406452503 : Int) * 697197444425000000000 = (5059027338378406452503 : Int) * 697197444425000000000 := rfl
  have hBridge11 : q11EdgeS003G015082P01AtanArgument = q11EdgeS003G015082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G015082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G015082P01AtanMagnitude = q11EdgeS003G015082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G015082P01AtanMagnitude = N3.frac (5059027338378406452503) (697197444425000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (697197444425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 697197444424999999999 rfl
  have hInt5 : (1 : Int) * 697197444425000000000 < (5059027338378406452503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4361829893953406452502 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G015082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (697197444425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5059027338378406452503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5059027338378406452503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 697197444425000000000 * (5059027338378406452503 : Int) = (697197444425000000000 : Int) * 1 * (5059027338378406452503 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G015082P01AtanMagnitude) = N3.frac (697197444425000000000) (5059027338378406452503) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G015082P01AtanReduced = N3.frac (697197444425000000000) (5059027338378406452503) := rfl
  have hInt14 : (5059027338378406452503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5059027338378406452503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (697197444425000000000 : Int) * 5059027338378406452503 = (697197444425000000000 : Int) * 5059027338378406452503 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G015082P01AtanMagnitude) = q11EdgeS003G015082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G015082P01AtanIndex_exact : atIdx q11EdgeS003G015082P01AtanReduced = q11EdgeS003G015082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G015082P01AtanReduced = N3.frac (697197444425000000000) (5059027338378406452503) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5059027338378406452503 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5059027338378406452502 rfl
  have hInt12 : (1 : Int) * 5059027338378406452503 ≤ (697197444425000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 518552217021593547497 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G015082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5059027338378406452503 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5059027338378406452502 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (697197444425000000000 : Int) * 8 < (3 : Int) * 5059027338378406452503 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9599502459735219357508 rfl
  have hBridge25 : q11EdgeS003G015082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G015082P01AtanIndex]
theorem q11EdgeS003G015082P01AtanRatio_exact : (q11EdgeS003G015082P01AtanReduced - (q11EdgeS003G015082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G015082P01AtanReduced * ((q11EdgeS003G015082P01AtanIndex : Rat) / 4)) = q11EdgeS003G015082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G015082P01AtanReduced = N3.frac (697197444425000000000) (5059027338378406452503) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G015082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G015082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G015082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G015082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5059027338378406452503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20236109353513625810012 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((697197444425000000000 : Int) * 4 - (1 : Int) * 5059027338378406452503) * (20236109353513625810012 : Int) = (-2270237560678406452503 : Int) * 5059027338378406452503 * 4 := rfl
  have hBridge16 : (q11EdgeS003G015082P01AtanReduced - ((q11EdgeS003G015082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2270237560678406452503) (20236109353513625810012) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5059027338378406452503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5059027338378406452503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (697197444425000000000 : Int) * (1 : Int) * (5059027338378406452503 : Int) = (174299361106250000000 : Int) * 5059027338378406452503 * 4 := rfl
  have hBridge22 : (q11EdgeS003G015082P01AtanReduced * ((q11EdgeS003G015082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (174299361106250000000) (5059027338378406452503) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5059027338378406452503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5059027338378406452503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5059027338378406452503 + (174299361106250000000 : Int) * 1) * (5059027338378406452503 : Int) = (5233326699484656452503 : Int) * 1 * 5059027338378406452503 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G015082P01AtanReduced * ((q11EdgeS003G015082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5233326699484656452503) (5059027338378406452503) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20236109353513625810012 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5059027338378406452503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20933306797938625810012 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5233326699484656452503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2270237560678406452503 : Int) * 5059027338378406452503 * (20933306797938625810012 : Int) = (-2270237560678406452503 : Int) * 20236109353513625810012 * (5233326699484656452503 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G015082P01AtanReduced - ((q11EdgeS003G015082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082P01AtanReduced * ((q11EdgeS003G015082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2270237560678406452503) (20933306797938625810012) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G015082P01AtanRatio = N3.frac (-2270237560678406452503) (20933306797938625810012) := rfl
  have hInt35 : (20933306797938625810012 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (20933306797938625810012 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2270237560678406452503 : Int) * 20933306797938625810012 = (-2270237560678406452503 : Int) * 20933306797938625810012 := rfl
  have hBridge38 : ((q11EdgeS003G015082P01AtanReduced - ((q11EdgeS003G015082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082P01AtanReduced * ((q11EdgeS003G015082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G015082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G015082P01AtanDown_exact : rdn q11EdgeS003G015082P01AtanRatio = q11EdgeS003G015082P01AtanDown := by
  have hBridge1 : q11EdgeS003G015082P01AtanRatio = N3.frac (-2270237560678406452503) (20933306797938625810012) := rfl
  have hInt2 : 0 < (20933306797938625810012 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-119243109552 : Int) * 20933306797938625810012 ≤ (-2270237560678406452503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12491635790280494911296 rfl
  have hInt4 : (-2270237560678406452503 : Int) * 1099511627776 < ((-119243109552 : Int)+1) * 20933306797938625810012 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8441671007658130898715 rfl
  have hBridge5 : (rdn q11EdgeS003G015082P01AtanRatio) = N3.frac (-119243109552) 1099511627776 := root129_rdn_cert (-119243109552 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082P01AtanDown = N3.frac (-7452694347) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-119243109552 : Int) * 68719476736 = (-7452694347 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G015082P01AtanRatio) = q11EdgeS003G015082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G015082P01AtanUp_exact : rup q11EdgeS003G015082P01AtanRatio = q11EdgeS003G015082P01AtanUp := by
  have hBridge1 : q11EdgeS003G015082P01AtanRatio = N3.frac (-2270237560678406452503) (20933306797938625810012) := rfl
  have hInt2 : 0 < (20933306797938625810012 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-119243109551 : Int)-1) * 20933306797938625810012 < (-2270237560678406452503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12491635790280494911295 rfl
  have hInt4 : (-2270237560678406452503 : Int) * 1099511627776 ≤ (-119243109551 : Int) * 20933306797938625810012 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8441671007658130898716 rfl
  have hBridge5 : (rup q11EdgeS003G015082P01AtanRatio) = N3.frac (-119243109551) 1099511627776 := root129_rup_cert (-119243109551 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082P01AtanUp = N3.frac (-119243109551) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-119243109551 : Int) * 1099511627776 = (-119243109551 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G015082P01AtanRatio) = q11EdgeS003G015082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G015082P01AtanH0 : Rat := ((128666970771649520104936509805826334127195698453912899646238457181730039459784491568291755099355567614903793731 : Rat) / (55 * 2 ^ 360))
def q11EdgeS003G015082P01AtanH1 : Rat := ((27161357271219246376131641548380330980808523396124143111633236772380592176090709192363183 : Rat) / (165 * 2 ^ 288))
def q11EdgeS003G015082P01AtanH2 : Rat := ((1148791189456369512040631448091394220099004065995893320811542124211 : Rat) / (55 * 2 ^ 216))
def q11EdgeS003G015082P01AtanH3 : Rat := ((243085731781987514767365715165556761639313751 : Rat) / (77 * 2 ^ 144))
def q11EdgeS003G015082P01AtanH4 : Rat := ((51446147434297845542975 : Rat) / (99 * 2 ^ 72))
def q11EdgeS003G015082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082P01AtanP1 : Rat := ((55542653029805756409 : Rat) / (1 * 2 ^ 72))
def q11EdgeS003G015082P01AtanP2 : Rat := ((3084986305589390572143609269112644575281 : Rat) / (1 * 2 ^ 144))
def q11EdgeS003G015082P01AtanP3 : Rat := ((171348323973053831379542166369980794398410972285620748725929 : Rat) / (1 * 2 ^ 216))
def q11EdgeS003G015082P01AtanP4 : Rat := ((9517140505674076712065679423498907116703083712900199272702528559518236876228961 : Rat) / (1 * 2 ^ 288))
def q11EdgeS003G015082P01AtanP5 : Rat := ((528607232942565345535993558254449115968161858693736040160407546453641807351555356099574494077161049 : Rat) / (1 * 2 ^ 360))
def q11EdgeS003G015082P01AtanP6 : Rat := ((29360248128374614338052412192972892493501634756293638711933756038421356107782887674989063943361481088736272476756913041 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS003G015082P01AtanH6_exact : hsum (-q11EdgeS003G015082P01AtanDown ^ 2) 6 0 = q11EdgeS003G015082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G015082P01AtanDown = N3.frac (-7452694347) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7452694347 : Int) * (-7452694347 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (55542653029805756409 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanDown) = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P01AtanDown ^ 2) = (q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanDown) := pow_two q11EdgeS003G015082P01AtanDown
  have hBridge8 : (q11EdgeS003G015082P01AtanDown ^ 2) = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P01AtanDown ^ 2)) = N3.frac (-55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G015082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G015082P01AtanH5_exact : hsum (-q11EdgeS003G015082P01AtanDown ^ 2) 5 1 = q11EdgeS003G015082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G015082P01AtanDown = N3.frac (-7452694347) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7452694347 : Int) * (-7452694347 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (55542653029805756409 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanDown) = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P01AtanDown ^ 2) = (q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanDown) := pow_two q11EdgeS003G015082P01AtanDown
  have hBridge8 : (q11EdgeS003G015082P01AtanDown ^ 2) = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P01AtanDown ^ 2)) = N3.frac (-55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-55542653029805756409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P01AtanDown ^ 2)) * q11EdgeS003G015082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082P01AtanDown ^ 2)) * q11EdgeS003G015082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082P01AtanDown ^ 2)) * q11EdgeS003G015082P01AtanH6)) = q11EdgeS003G015082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P01AtanDown ^ 2) 5 0 q11EdgeS003G015082P01AtanH6 q11EdgeS003G015082P01AtanH5 q11EdgeS003G015082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8c8d1df8759597a7 : q11EdgeS003G015082P01AtanH4 = N3.frac (51446147434297845542975) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G015082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P01AtanH4_exact : hsum (-q11EdgeS003G015082P01AtanDown ^ 2) 4 2 = q11EdgeS003G015082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G015082P01AtanDown = N3.frac (-7452694347) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7452694347 : Int) * (-7452694347 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (55542653029805756409 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanDown) = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P01AtanDown ^ 2) = (q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanDown) := pow_two q11EdgeS003G015082P01AtanDown
  have hBridge8 : (q11EdgeS003G015082P01AtanDown ^ 2) = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P01AtanDown ^ 2)) = N3.frac (-55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P01AtanH4 = N3.frac (51446147434297845542975) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_8c8d1df8759597a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-55542653029805756409 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-55542653029805756409 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P01AtanDown ^ 2)) * q11EdgeS003G015082P01AtanH5) = N3.frac (-55542653029805756409) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-55542653029805756409 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51446147434297845542975 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082P01AtanDown ^ 2)) * q11EdgeS003G015082P01AtanH5)) = N3.frac (51446147434297845542975) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51446147434297845542975 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51446147434297845542975 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082P01AtanDown ^ 2)) * q11EdgeS003G015082P01AtanH5)) = q11EdgeS003G015082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P01AtanDown ^ 2) 4 1 q11EdgeS003G015082P01AtanH5 q11EdgeS003G015082P01AtanH4 q11EdgeS003G015082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bff44995c5d6ee11 : q11EdgeS003G015082P01AtanH3 = N3.frac (243085731781987514767365715165556761639313751) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G015082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P01AtanH3_exact : hsum (-q11EdgeS003G015082P01AtanDown ^ 2) 3 3 = q11EdgeS003G015082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G015082P01AtanDown = N3.frac (-7452694347) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7452694347 : Int) * (-7452694347 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (55542653029805756409 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanDown) = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P01AtanDown ^ 2) = (q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanDown) := pow_two q11EdgeS003G015082P01AtanDown
  have hBridge8 : (q11EdgeS003G015082P01AtanDown ^ 2) = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P01AtanDown ^ 2)) = N3.frac (-55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P01AtanH3 = N3.frac (243085731781987514767365715165556761639313751) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_bff44995c5d6ee11
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P01AtanH4 = N3.frac (51446147434297845542975) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_8c8d1df8759597a7
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-55542653029805756409 : Int) * (51446147434297845542975 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-317495057407048541361026547653602132352975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P01AtanDown ^ 2)) * q11EdgeS003G015082P01AtanH4) = N3.frac (-317495057407048541361026547653602132352975) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-317495057407048541361026547653602132352975 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (243085731781987514767365715165556761639313751 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082P01AtanDown ^ 2)) * q11EdgeS003G015082P01AtanH4)) = N3.frac (243085731781987514767365715165556761639313751) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (243085731781987514767365715165556761639313751 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (243085731781987514767365715165556761639313751 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082P01AtanDown ^ 2)) * q11EdgeS003G015082P01AtanH4)) = q11EdgeS003G015082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P01AtanDown ^ 2) 3 2 q11EdgeS003G015082P01AtanH4 q11EdgeS003G015082P01AtanH3 q11EdgeS003G015082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7f2b0d4ef217b187 : q11EdgeS003G015082P01AtanH2 = N3.frac (1148791189456369512040631448091394220099004065995893320811542124211) (((55 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G015082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P01AtanH2_exact : hsum (-q11EdgeS003G015082P01AtanDown ^ 2) 2 4 = q11EdgeS003G015082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G015082P01AtanDown = N3.frac (-7452694347) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7452694347 : Int) * (-7452694347 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (55542653029805756409 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanDown) = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P01AtanDown ^ 2) = (q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanDown) := pow_two q11EdgeS003G015082P01AtanDown
  have hBridge8 : (q11EdgeS003G015082P01AtanDown ^ 2) = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P01AtanDown ^ 2)) = N3.frac (-55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P01AtanH2 = N3.frac (1148791189456369512040631448091394220099004065995893320811542124211) (((55 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_7f2b0d4ef217b187
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P01AtanH3 = N3.frac (243085731781987514767365715165556761639313751) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_bff44995c5d6ee11
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-55542653029805756409 : Int) * (243085731781987514767365715165556761639313751 : Int) * (((11 * 2 ^ 216 : Nat) : Int) : Int) = (-1928803779551908327293371285796107081768396682029380597175725737 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P01AtanDown ^ 2)) * q11EdgeS003G015082P01AtanH3) = N3.frac (-1928803779551908327293371285796107081768396682029380597175725737) (((11 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 216 : Nat) : Int) + (-1928803779551908327293371285796107081768396682029380597175725737 : Int) * 5) * (((55 * 2 ^ 216 : Nat) : Int) : Int) = (1148791189456369512040631448091394220099004065995893320811542124211 : Int) * 5 * ((11 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082P01AtanDown ^ 2)) * q11EdgeS003G015082P01AtanH3)) = N3.frac (1148791189456369512040631448091394220099004065995893320811542124211) (((55 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (1148791189456369512040631448091394220099004065995893320811542124211 : Int) * ((55 * 2 ^ 216 : Nat) : Int) = (1148791189456369512040631448091394220099004065995893320811542124211 : Int) * ((55 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082P01AtanDown ^ 2)) * q11EdgeS003G015082P01AtanH3)) = q11EdgeS003G015082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P01AtanDown ^ 2) 2 3 q11EdgeS003G015082P01AtanH3 q11EdgeS003G015082P01AtanH2 q11EdgeS003G015082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_785c17ecf2771cd0 : q11EdgeS003G015082P01AtanH1 = N3.frac (27161357271219246376131641548380330980808523396124143111633236772380592176090709192363183) (((165 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G015082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P01AtanH1_exact : hsum (-q11EdgeS003G015082P01AtanDown ^ 2) 1 5 = q11EdgeS003G015082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G015082P01AtanDown = N3.frac (-7452694347) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7452694347 : Int) * (-7452694347 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (55542653029805756409 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanDown) = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P01AtanDown ^ 2) = (q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanDown) := pow_two q11EdgeS003G015082P01AtanDown
  have hBridge8 : (q11EdgeS003G015082P01AtanDown ^ 2) = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P01AtanDown ^ 2)) = N3.frac (-55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P01AtanH1 = N3.frac (27161357271219246376131641548380330980808523396124143111633236772380592176090709192363183) (((165 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_785c17ecf2771cd0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P01AtanH2 = N3.frac (1148791189456369512040631448091394220099004065995893320811542124211) (((55 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_7f2b0d4ef217b187
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-55542653029805756409 : Int) * (1148791189456369512040631448091394220099004065995893320811542124211 : Int) * (((55 * 2 ^ 288 : Nat) : Int) : Int) = (-63806910439672980804794033231605074905521632576660449197427318914393386532875487318299 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((55 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P01AtanDown ^ 2)) * q11EdgeS003G015082P01AtanH2) = N3.frac (-63806910439672980804794033231605074905521632576660449197427318914393386532875487318299) (((55 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 288 : Nat) : Int) + (-63806910439672980804794033231605074905521632576660449197427318914393386532875487318299 : Int) * 3) * (((165 * 2 ^ 288 : Nat) : Int) : Int) = (27161357271219246376131641548380330980808523396124143111633236772380592176090709192363183 : Int) * 3 * ((55 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082P01AtanDown ^ 2)) * q11EdgeS003G015082P01AtanH2)) = N3.frac (27161357271219246376131641548380330980808523396124143111633236772380592176090709192363183) (((165 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (27161357271219246376131641548380330980808523396124143111633236772380592176090709192363183 : Int) * ((165 * 2 ^ 288 : Nat) : Int) = (27161357271219246376131641548380330980808523396124143111633236772380592176090709192363183 : Int) * ((165 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082P01AtanDown ^ 2)) * q11EdgeS003G015082P01AtanH2)) = q11EdgeS003G015082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P01AtanDown ^ 2) 1 4 q11EdgeS003G015082P01AtanH2 q11EdgeS003G015082P01AtanH1 q11EdgeS003G015082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_02816aa739ff23d6 : q11EdgeS003G015082P01AtanH0 = N3.frac (128666970771649520104936509805826334127195698453912899646238457181730039459784491568291755099355567614903793731) (((55 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G015082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P01AtanH0_exact : hsum (-q11EdgeS003G015082P01AtanDown ^ 2) 0 6 = q11EdgeS003G015082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G015082P01AtanDown = N3.frac (-7452694347) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7452694347 : Int) * (-7452694347 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (55542653029805756409 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanDown) = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P01AtanDown ^ 2) = (q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanDown) := pow_two q11EdgeS003G015082P01AtanDown
  have hBridge8 : (q11EdgeS003G015082P01AtanDown ^ 2) = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P01AtanDown ^ 2)) = N3.frac (-55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P01AtanH0 = N3.frac (128666970771649520104936509805826334127195698453912899646238457181730039459784491568291755099355567614903793731) (((55 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_02816aa739ff23d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P01AtanH1 = N3.frac (27161357271219246376131641548380330980808523396124143111633236772380592176090709192363183) (((165 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_785c17ecf2771cd0
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-55542653029805756409 : Int) * (27161357271219246376131641548380330980808523396124143111633236772380592176090709192363183 : Int) * (((55 * 2 ^ 360 : Nat) : Int) : Int) = (-502871280911307428984923017587202378466841736044693242662546252541456921518972822211689811806711051852629949 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((165 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P01AtanDown ^ 2)) * q11EdgeS003G015082P01AtanH1) = N3.frac (-502871280911307428984923017587202378466841736044693242662546252541456921518972822211689811806711051852629949) (((55 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 360 : Nat) : Int) + (-502871280911307428984923017587202378466841736044693242662546252541456921518972822211689811806711051852629949 : Int) * 1) * (((55 * 2 ^ 360 : Nat) : Int) : Int) = (128666970771649520104936509805826334127195698453912899646238457181730039459784491568291755099355567614903793731 : Int) * 1 * ((55 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082P01AtanDown ^ 2)) * q11EdgeS003G015082P01AtanH1)) = N3.frac (128666970771649520104936509805826334127195698453912899646238457181730039459784491568291755099355567614903793731) (((55 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (128666970771649520104936509805826334127195698453912899646238457181730039459784491568291755099355567614903793731 : Int) * ((55 * 2 ^ 360 : Nat) : Int) = (128666970771649520104936509805826334127195698453912899646238457181730039459784491568291755099355567614903793731 : Int) * ((55 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082P01AtanDown ^ 2)) * q11EdgeS003G015082P01AtanH1)) = q11EdgeS003G015082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P01AtanDown ^ 2) 0 5 q11EdgeS003G015082P01AtanH1 q11EdgeS003G015082P01AtanH0 q11EdgeS003G015082P01AtanH1_exact hBridge33
theorem q11EdgeS003G015082P01AtanP0_exact : (q11EdgeS003G015082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G015082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G015082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9b843eacc84520ab : q11EdgeS003G015082P01AtanP1 = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G015082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P01AtanP1_exact : (q11EdgeS003G015082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G015082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G015082P01AtanP1 = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_9b843eacc84520ab
  have hBridge2 : q11EdgeS003G015082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082P01AtanDown = N3.frac (-7452694347) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7452694347 : Int) * (-7452694347 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (55542653029805756409 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanDown) = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P01AtanDown ^ 2) = (q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanDown) := pow_two q11EdgeS003G015082P01AtanDown
  have hBridge10 : (q11EdgeS003G015082P01AtanDown ^ 2) = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (55542653029805756409 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (55542653029805756409 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P01AtanP0 * (q11EdgeS003G015082P01AtanDown ^ 2)) = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55542653029805756409 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (55542653029805756409 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P01AtanP0 * (q11EdgeS003G015082P01AtanDown ^ 2)) = q11EdgeS003G015082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P01AtanDown ^ 2) 0 q11EdgeS003G015082P01AtanP0 q11EdgeS003G015082P01AtanP1 q11EdgeS003G015082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9825ac14ff7431af : q11EdgeS003G015082P01AtanP2 = N3.frac (3084986305589390572143609269112644575281) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G015082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P01AtanP2_exact : (q11EdgeS003G015082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G015082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G015082P01AtanP2 = N3.frac (3084986305589390572143609269112644575281) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_9825ac14ff7431af
  have hBridge2 : q11EdgeS003G015082P01AtanP1 = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_9b843eacc84520ab
  have hBridge3 : q11EdgeS003G015082P01AtanDown = N3.frac (-7452694347) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7452694347 : Int) * (-7452694347 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (55542653029805756409 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanDown) = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P01AtanDown ^ 2) = (q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanDown) := pow_two q11EdgeS003G015082P01AtanDown
  have hBridge10 : (q11EdgeS003G015082P01AtanDown ^ 2) = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55542653029805756409 : Int) * (55542653029805756409 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (3084986305589390572143609269112644575281 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P01AtanP1 * (q11EdgeS003G015082P01AtanDown ^ 2)) = N3.frac (3084986305589390572143609269112644575281) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3084986305589390572143609269112644575281 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (3084986305589390572143609269112644575281 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P01AtanP1 * (q11EdgeS003G015082P01AtanDown ^ 2)) = q11EdgeS003G015082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P01AtanDown ^ 2) 1 q11EdgeS003G015082P01AtanP1 q11EdgeS003G015082P01AtanP2 q11EdgeS003G015082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_721fcea09d189a08 : q11EdgeS003G015082P01AtanP3 = N3.frac (171348323973053831379542166369980794398410972285620748725929) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G015082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P01AtanP3_exact : (q11EdgeS003G015082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G015082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G015082P01AtanP3 = N3.frac (171348323973053831379542166369980794398410972285620748725929) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_721fcea09d189a08
  have hBridge2 : q11EdgeS003G015082P01AtanP2 = N3.frac (3084986305589390572143609269112644575281) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_9825ac14ff7431af
  have hBridge3 : q11EdgeS003G015082P01AtanDown = N3.frac (-7452694347) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7452694347 : Int) * (-7452694347 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (55542653029805756409 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanDown) = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P01AtanDown ^ 2) = (q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanDown) := pow_two q11EdgeS003G015082P01AtanDown
  have hBridge10 : (q11EdgeS003G015082P01AtanDown ^ 2) = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3084986305589390572143609269112644575281 : Int) * (55542653029805756409 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (171348323973053831379542166369980794398410972285620748725929 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P01AtanP2 * (q11EdgeS003G015082P01AtanDown ^ 2)) = N3.frac (171348323973053831379542166369980794398410972285620748725929) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (171348323973053831379542166369980794398410972285620748725929 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (171348323973053831379542166369980794398410972285620748725929 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P01AtanP2 * (q11EdgeS003G015082P01AtanDown ^ 2)) = q11EdgeS003G015082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P01AtanDown ^ 2) 2 q11EdgeS003G015082P01AtanP2 q11EdgeS003G015082P01AtanP3 q11EdgeS003G015082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1722884f44389568 : q11EdgeS003G015082P01AtanP4 = N3.frac (9517140505674076712065679423498907116703083712900199272702528559518236876228961) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G015082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P01AtanP4_exact : (q11EdgeS003G015082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G015082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G015082P01AtanP4 = N3.frac (9517140505674076712065679423498907116703083712900199272702528559518236876228961) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_1722884f44389568
  have hBridge2 : q11EdgeS003G015082P01AtanP3 = N3.frac (171348323973053831379542166369980794398410972285620748725929) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_721fcea09d189a08
  have hBridge3 : q11EdgeS003G015082P01AtanDown = N3.frac (-7452694347) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7452694347 : Int) * (-7452694347 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (55542653029805756409 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanDown) = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P01AtanDown ^ 2) = (q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanDown) := pow_two q11EdgeS003G015082P01AtanDown
  have hBridge10 : (q11EdgeS003G015082P01AtanDown ^ 2) = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (171348323973053831379542166369980794398410972285620748725929 : Int) * (55542653029805756409 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (9517140505674076712065679423498907116703083712900199272702528559518236876228961 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P01AtanP3 * (q11EdgeS003G015082P01AtanDown ^ 2)) = N3.frac (9517140505674076712065679423498907116703083712900199272702528559518236876228961) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9517140505674076712065679423498907116703083712900199272702528559518236876228961 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (9517140505674076712065679423498907116703083712900199272702528559518236876228961 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P01AtanP3 * (q11EdgeS003G015082P01AtanDown ^ 2)) = q11EdgeS003G015082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P01AtanDown ^ 2) 3 q11EdgeS003G015082P01AtanP3 q11EdgeS003G015082P01AtanP4 q11EdgeS003G015082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a3e3a9269ac58630 : q11EdgeS003G015082P01AtanP5 = N3.frac (528607232942565345535993558254449115968161858693736040160407546453641807351555356099574494077161049) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G015082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P01AtanP5_exact : (q11EdgeS003G015082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G015082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G015082P01AtanP5 = N3.frac (528607232942565345535993558254449115968161858693736040160407546453641807351555356099574494077161049) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_a3e3a9269ac58630
  have hBridge2 : q11EdgeS003G015082P01AtanP4 = N3.frac (9517140505674076712065679423498907116703083712900199272702528559518236876228961) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_1722884f44389568
  have hBridge3 : q11EdgeS003G015082P01AtanDown = N3.frac (-7452694347) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7452694347 : Int) * (-7452694347 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (55542653029805756409 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanDown) = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P01AtanDown ^ 2) = (q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanDown) := pow_two q11EdgeS003G015082P01AtanDown
  have hBridge10 : (q11EdgeS003G015082P01AtanDown ^ 2) = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9517140505674076712065679423498907116703083712900199272702528559518236876228961 : Int) * (55542653029805756409 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (528607232942565345535993558254449115968161858693736040160407546453641807351555356099574494077161049 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P01AtanP4 * (q11EdgeS003G015082P01AtanDown ^ 2)) = N3.frac (528607232942565345535993558254449115968161858693736040160407546453641807351555356099574494077161049) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (528607232942565345535993558254449115968161858693736040160407546453641807351555356099574494077161049 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (528607232942565345535993558254449115968161858693736040160407546453641807351555356099574494077161049 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P01AtanP4 * (q11EdgeS003G015082P01AtanDown ^ 2)) = q11EdgeS003G015082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P01AtanDown ^ 2) 4 q11EdgeS003G015082P01AtanP4 q11EdgeS003G015082P01AtanP5 q11EdgeS003G015082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3a1ba5b514df38d2 : q11EdgeS003G015082P01AtanP6 = N3.frac (29360248128374614338052412192972892493501634756293638711933756038421356107782887674989063943361481088736272476756913041) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS003G015082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P01AtanP6_exact : (q11EdgeS003G015082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G015082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G015082P01AtanP6 = N3.frac (29360248128374614338052412192972892493501634756293638711933756038421356107782887674989063943361481088736272476756913041) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_3a1ba5b514df38d2
  have hBridge2 : q11EdgeS003G015082P01AtanP5 = N3.frac (528607232942565345535993558254449115968161858693736040160407546453641807351555356099574494077161049) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_a3e3a9269ac58630
  have hBridge3 : q11EdgeS003G015082P01AtanDown = N3.frac (-7452694347) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7452694347 : Int) * (-7452694347 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (55542653029805756409 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanDown) = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P01AtanDown ^ 2) = (q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanDown) := pow_two q11EdgeS003G015082P01AtanDown
  have hBridge10 : (q11EdgeS003G015082P01AtanDown ^ 2) = N3.frac (55542653029805756409) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (528607232942565345535993558254449115968161858693736040160407546453641807351555356099574494077161049 : Int) * (55542653029805756409 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (29360248128374614338052412192972892493501634756293638711933756038421356107782887674989063943361481088736272476756913041 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P01AtanP5 * (q11EdgeS003G015082P01AtanDown ^ 2)) = N3.frac (29360248128374614338052412192972892493501634756293638711933756038421356107782887674989063943361481088736272476756913041) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29360248128374614338052412192972892493501634756293638711933756038421356107782887674989063943361481088736272476756913041 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (29360248128374614338052412192972892493501634756293638711933756038421356107782887674989063943361481088736272476756913041 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P01AtanP5 * (q11EdgeS003G015082P01AtanDown ^ 2)) = q11EdgeS003G015082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P01AtanDown ^ 2) 5 q11EdgeS003G015082P01AtanP5 q11EdgeS003G015082P01AtanP6 q11EdgeS003G015082P01AtanP5_exact hBridge19
def q11EdgeS003G015082P01AtanSeries : QI := ⟨((-58868561912320987997568683505705992547777419733378828157836442338644023155226895242209066935620299259854151738753532249191778318213804785959021 : Rat) / (715 * 2 ^ 468)), ((-58868561911801303864666773819513045092834412396998403610178831410203246133034769488337271136037243868047910508956990625673675856930854214533011 : Rat) / (715 * 2 ^ 468))⟩
def q11EdgeS003G015082P01AtanShifted : QI := ⟨((7117144943599109507236259974359348996287899331801455462298006728695295065322360730150983248882065592716074289696539070585765056395866215009942755347687427363 : Rat) / (68187713623046875 * 2 ^ 468)), ((7117144943648670448359438261340144243449712460737058113378730340959660289225279630051336696919227543706874146176457375618854188279178627810708993480676979421 : Rat) / (68187713623046875 * 2 ^ 468))⟩
def q11EdgeS003G015082P01AtanPositive : QI := ⟨((74515520334503023420888356423889215182354016850892788650092079903137892559376525080219577638159805359871625384310009592967646361250590114614852619441627614499 : Rat) / (68187713623046875 * 2 ^ 468)), ((74515520334552584362271379554805689892887213241148352922204230301847973989830076726327009631697507068451538541420098372688708094608142686026857477656846906077 : Rat) / (68187713623046875 * 2 ^ 468))⟩
def q11EdgeS003G015082P01AtanValue : QI := ⟨((1576530821559 : Rat) / 1099511627776), ((1576530821561 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_551ec9e189b4367d : q11EdgeS003G015082P01AtanSeries.lo = N3.frac (-58868561912320987997568683505705992547777419733378828157836442338644023155226895242209066935620299259854151738753532249191778318213804785959021) (((715 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G015082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_368d3013fdb5fcb5 : q11EdgeS003G015082P01AtanSeries.hi = N3.frac (-58868561911801303864666773819513045092834412396998403610178831410203246133034769488337271136037243868047910508956990625673675856930854214533011) (((715 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G015082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P01AtanSeries_exact : atser q11EdgeS003G015082P01AtanRatio = q11EdgeS003G015082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G015082P01AtanRatio q11EdgeS003G015082P01AtanDown q11EdgeS003G015082P01AtanUp q11EdgeS003G015082P01AtanH0 q11EdgeS003G015082P01AtanP6 q11EdgeS003G015082P01AtanSeries
    q11EdgeS003G015082P01AtanDown_exact q11EdgeS003G015082P01AtanUp_exact q11EdgeS003G015082P01AtanH0_exact q11EdgeS003G015082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P01AtanDown = N3.frac (-7452694347) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G015082P01AtanUp = N3.frac (-119243109551) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G015082P01AtanH0 = N3.frac (128666970771649520104936509805826334127195698453912899646238457181730039459784491568291755099355567614903793731) (((55 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_02816aa739ff23d6
  have hBridge7 : q11EdgeS003G015082P01AtanP6 = N3.frac (29360248128374614338052412192972892493501634756293638711933756038421356107782887674989063943361481088736272476756913041) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_3a1ba5b514df38d2
  have hInt8 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-7452694347 : Int) * 1 < (0 : Int) * 68719476736 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7452694346 rfl
  have hBridge11 : q11EdgeS003G015082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (-7452694347 : Int) * (128666970771649520104936509805826334127195698453912899646238457181730039459784491568291755099355567614903793731 : Int) * (((55 * 2 ^ 396 : Nat) : Int) : Int) = (-958915605715486606351323173423791988013484560830193307223899649652281016762022814149277127675675662106569776487877738657 : Int) * 68719476736 * ((55 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanH0) = N3.frac (-958915605715486606351323173423791988013484560830193307223899649652281016762022814149277127675675662106569776487877738657) (((55 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G015082P01AtanDown) = N3.frac (7452694347) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-7452694347) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (7452694347 : Int) * (29360248128374614338052412192972892493501634756293638711933756038421356107782887674989063943361481088736272476756913041 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (218812955252854818575508359340282949010558367583488323900489065066019955468547449678726970137511638287572223261377934713831279227 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G015082P01AtanDown) * q11EdgeS003G015082P01AtanP6) = N3.frac (218812955252854818575508359340282949010558367583488323900489065066019955468547449678726970137511638287572223261377934713831279227) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (218812955252854818575508359340282949010558367583488323900489065066019955468547449678726970137511638287572223261377934713831279227 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (218812955252854818575508359340282949010558367583488323900489065066019955468547449678726970137511638287572223261377934713831279227 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G015082P01AtanDown) * q11EdgeS003G015082P01AtanP6) / (13 : Rat)) = N3.frac (218812955252854818575508359340282949010558367583488323900489065066019955468547449678726970137511638287572223261377934713831279227) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((55 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((715 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt33 : ((-958915605715486606351323173423791988013484560830193307223899649652281016762022814149277127675675662106569776487877738657 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (218812955252854818575508359340282949010558367583488323900489065066019955468547449678726970137511638287572223261377934713831279227 : Int) * ((55 * 2 ^ 396 : Nat) : Int)) * (((715 * 2 ^ 468 : Nat) : Int) : Int) = (-58868561912320987997568683505705992547777419733378828157836442338644023155226895242209066935620299259854151738753532249191778318213804785959021 : Int) * ((55 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanH0) - (((-q11EdgeS003G015082P01AtanDown) * q11EdgeS003G015082P01AtanP6) / (13 : Rat))) = N3.frac (-58868561912320987997568683505705992547777419733378828157836442338644023155226895242209066935620299259854151738753532249191778318213804785959021) (((715 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((55 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((715 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt38 : ((-958915605715486606351323173423791988013484560830193307223899649652281016762022814149277127675675662106569776487877738657 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (218812955252854818575508359340282949010558367583488323900489065066019955468547449678726970137511638287572223261377934713831279227 : Int) * ((55 * 2 ^ 396 : Nat) : Int)) * (((715 * 2 ^ 468 : Nat) : Int) : Int) = (-58868561912296918572490869475662686628249988608987666737402258623014969358069633047107526716155639293139025458541899304633026745395283345244051 : Int) * ((55 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanH0) + (((-q11EdgeS003G015082P01AtanDown) * q11EdgeS003G015082P01AtanP6) / (13 : Rat))) = N3.frac (-58868561912296918572490869475662686628249988608987666737402258623014969358069633047107526716155639293139025458541899304633026745395283345244051) (((715 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-119243109551 : Int) * 68719476736 - (-7452694347 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge44 : (q11EdgeS003G015082P01AtanUp - q11EdgeS003G015082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((715 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((715 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt48 : ((-58868561912296918572490869475662686628249988608987666737402258623014969358069633047107526716155639293139025458541899304633026745395283345244051 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 468 : Nat) : Int)) * (((715 * 2 ^ 468 : Nat) : Int) : Int) = (-58868561911801303864666773819513045092834412396998403610178831410203246133034769488337271136037243868047910508956990625673675856930854214533011 : Int) * ((715 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanH0) + (((-q11EdgeS003G015082P01AtanDown) * q11EdgeS003G015082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G015082P01AtanUp - q11EdgeS003G015082P01AtanDown)) = N3.frac (-58868561911801303864666773819513045092834412396998403610178831410203246133034769488337271136037243868047910508956990625673675856930854214533011) (((715 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G015082P01AtanSeries.lo = N3.frac (-58868561912320987997568683505705992547777419733378828157836442338644023155226895242209066935620299259854151738753532249191778318213804785959021) (((715 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_551ec9e189b4367d
  have hBridge53 : q11EdgeS003G015082P01AtanSeries.hi = N3.frac (-58868561911801303864666773819513045092834412396998403610178831410203246133034769488337271136037243868047910508956990625673675856930854214533011) (((715 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_368d3013fdb5fcb5
  have hInt54 : (((715 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (((715 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt56 : (-58868561912320987997568683505705992547777419733378828157836442338644023155226895242209066935620299259854151738753532249191778318213804785959021 : Int) * ((715 * 2 ^ 468 : Nat) : Int) = (-58868561912320987997568683505705992547777419733378828157836442338644023155226895242209066935620299259854151738753532249191778318213804785959021 : Int) * ((715 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanH0) - (((-q11EdgeS003G015082P01AtanDown) * q11EdgeS003G015082P01AtanP6) / (13 : Rat))) = q11EdgeS003G015082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((715 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (((715 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt60 : (-58868561911801303864666773819513045092834412396998403610178831410203246133034769488337271136037243868047910508956990625673675856930854214533011 : Int) * ((715 * 2 ^ 468 : Nat) : Int) = (-58868561911801303864666773819513045092834412396998403610178831410203246133034769488337271136037243868047910508956990625673675856930854214533011 : Int) * ((715 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G015082P01AtanDown * q11EdgeS003G015082P01AtanH0) + (((-q11EdgeS003G015082P01AtanDown) * q11EdgeS003G015082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G015082P01AtanUp - q11EdgeS003G015082P01AtanDown)) = q11EdgeS003G015082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b75c7ba3cf1f5905 : q11EdgeS003G015082P01AtanShifted.lo = N3.frac (7117144943599109507236259974359348996287899331801455462298006728695295065322360730150983248882065592716074289696539070585765056395866215009942755347687427363) (((68187713623046875 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G015082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8133d674932f681 : q11EdgeS003G015082P01AtanShifted.hi = N3.frac (7117144943648670448359438261340144243449712460737058113378730340959660289225279630051336696919227543706874146176457375618854188279178627810708993480676979421) (((68187713623046875 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G015082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P01AtanShifted_exact : atanS q11EdgeS003G015082P01AtanReduced = q11EdgeS003G015082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G015082P01AtanReduced q11EdgeS003G015082P01AtanRatio q11EdgeS003G015082P01AtanIndex q11EdgeS003G015082P01AtanSeries q11EdgeS003G015082P01AtanShifted
    q11EdgeS003G015082P01AtanIndex_exact q11EdgeS003G015082P01AtanRatio_exact q11EdgeS003G015082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G015082P01AtanSeries.lo = N3.frac (-58868561912320987997568683505705992547777419733378828157836442338644023155226895242209066935620299259854151738753532249191778318213804785959021) (((715 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_551ec9e189b4367d
  have hBridge9 : q11EdgeS003G015082P01AtanSeries.hi = N3.frac (-58868561911801303864666773819513045092834412396998403610178831410203246133034769488337271136037243868047910508956990625673675856930854214533011) (((715 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_368d3013fdb5fcb5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((244978663126864154172 : Int) * ((715 * 2 ^ 468 : Nat) : Int) + (-58868561912320987997568683505705992547777419733378828157836442338644023155226895242209066935620299259854151738753532249191778318213804785959021 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 468 : Nat) : Int) : Int) = (7117144943599109507236259974359348996287899331801455462298006728695295065322360730150983248882065592716074289696539070585765056395866215009942755347687427363 : Int) * 1000000000000000000000 * ((715 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G015082P01AtanSeries.lo) = N3.frac (7117144943599109507236259974359348996287899331801455462298006728695295065322360730150983248882065592716074289696539070585765056395866215009942755347687427363) (((68187713623046875 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((244978663126864154174 : Int) * ((715 * 2 ^ 468 : Nat) : Int) + (-58868561911801303864666773819513045092834412396998403610178831410203246133034769488337271136037243868047910508956990625673675856930854214533011 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 468 : Nat) : Int) : Int) = (7117144943648670448359438261340144243449712460737058113378730340959660289225279630051336696919227543706874146176457375618854188279178627810708993480676979421 : Int) * 1000000000000000000000 * ((715 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G015082P01AtanSeries.hi) = N3.frac (7117144943648670448359438261340144243449712460737058113378730340959660289225279630051336696919227543706874146176457375618854188279178627810708993480676979421) (((68187713623046875 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G015082P01AtanShifted.lo = N3.frac (7117144943599109507236259974359348996287899331801455462298006728695295065322360730150983248882065592716074289696539070585765056395866215009942755347687427363) (((68187713623046875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b75c7ba3cf1f5905
  have hBridge21 : q11EdgeS003G015082P01AtanShifted.hi = N3.frac (7117144943648670448359438261340144243449712460737058113378730340959660289225279630051336696919227543706874146176457375618854188279178627810708993480676979421) (((68187713623046875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e8133d674932f681
  have hInt22 : (((68187713623046875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (7117144943599109507236259974359348996287899331801455462298006728695295065322360730150983248882065592716074289696539070585765056395866215009942755347687427363 : Int) * ((68187713623046875 * 2 ^ 468 : Nat) : Int) = (7117144943599109507236259974359348996287899331801455462298006728695295065322360730150983248882065592716074289696539070585765056395866215009942755347687427363 : Int) * ((68187713623046875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G015082P01AtanSeries.lo) = q11EdgeS003G015082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (7117144943648670448359438261340144243449712460737058113378730340959660289225279630051336696919227543706874146176457375618854188279178627810708993480676979421 : Int) * ((68187713623046875 * 2 ^ 468 : Nat) : Int) = (7117144943648670448359438261340144243449712460737058113378730340959660289225279630051336696919227543706874146176457375618854188279178627810708993480676979421 : Int) * ((68187713623046875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G015082P01AtanSeries.hi) = q11EdgeS003G015082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G015082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a467859ce3d4f174 : q11EdgeS003G015082P01AtanPositive.lo = N3.frac (74515520334503023420888356423889215182354016850892788650092079903137892559376525080219577638159805359871625384310009592967646361250590114614852619441627614499) (((68187713623046875 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G015082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_24dd6ce144657f88 : q11EdgeS003G015082P01AtanPositive.hi = N3.frac (74515520334552584362271379554805689892887213241148352922204230301847973989830076726327009631697507068451538541420098372688708094608142686026857477656846906077) (((68187713623046875 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G015082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P01AtanPositive_exact : atanP q11EdgeS003G015082P01AtanMagnitude = q11EdgeS003G015082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G015082P01AtanMagnitude q11EdgeS003G015082P01AtanReduced q11EdgeS003G015082P01AtanShifted q11EdgeS003G015082P01AtanPositive
    q11EdgeS003G015082P01AtanReduced_exact q11EdgeS003G015082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P01AtanMagnitude = N3.frac (5059027338378406452503) (697197444425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (697197444425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 697197444424999999999 rfl
  have hInt7 : (1 : Int) * 697197444425000000000 < (5059027338378406452503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4361829893953406452502 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G015082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G015082P01AtanShifted.lo = N3.frac (7117144943599109507236259974359348996287899331801455462298006728695295065322360730150983248882065592716074289696539070585765056395866215009942755347687427363) (((68187713623046875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b75c7ba3cf1f5905
  have hBridge24 : q11EdgeS003G015082P01AtanShifted.hi = N3.frac (7117144943648670448359438261340144243449712460737058113378730340959660289225279630051336696919227543706874146176457375618854188279178627810708993480676979421) (((68187713623046875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e8133d674932f681
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((68187713623046875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt32 : (((68187713623046875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt33 : ((157079632679489661923 : Int) * ((68187713623046875 * 2 ^ 468 : Nat) : Int) - (7117144943648670448359438261340144243449712460737058113378730340959660289225279630051336696919227543706874146176457375618854188279178627810708993480676979421 : Int) * 100000000000000000000) * (((68187713623046875 * 2 ^ 468 : Nat) : Int) : Int) = (74515520334503023420888356423889215182354016850892788650092079903137892559376525080219577638159805359871625384310009592967646361250590114614852619441627614499 : Int) * 100000000000000000000 * ((68187713623046875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082P01AtanShifted.hi) = N3.frac (74515520334503023420888356423889215182354016850892788650092079903137892559376525080219577638159805359871625384310009592967646361250590114614852619441627614499) (((68187713623046875 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 468 : Nat) : Int) - (7117144943599109507236259974359348996287899331801455462298006728695295065322360730150983248882065592716074289696539070585765056395866215009942755347687427363 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 468 : Nat) : Int) : Int) = (74515520334552584362271379554805689892887213241148352922204230301847973989830076726327009631697507068451538541420098372688708094608142686026857477656846906077 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082P01AtanShifted.lo) = N3.frac (74515520334552584362271379554805689892887213241148352922204230301847973989830076726327009631697507068451538541420098372688708094608142686026857477656846906077) (((68187713623046875 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G015082P01AtanPositive.lo = N3.frac (74515520334503023420888356423889215182354016850892788650092079903137892559376525080219577638159805359871625384310009592967646361250590114614852619441627614499) (((68187713623046875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a467859ce3d4f174
  have hBridge46 : q11EdgeS003G015082P01AtanPositive.hi = N3.frac (74515520334552584362271379554805689892887213241148352922204230301847973989830076726327009631697507068451538541420098372688708094608142686026857477656846906077) (((68187713623046875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_24dd6ce144657f88
  have hInt47 : (((68187713623046875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt48 : (((68187713623046875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt49 : (74515520334503023420888356423889215182354016850892788650092079903137892559376525080219577638159805359871625384310009592967646361250590114614852619441627614499 : Int) * ((68187713623046875 * 2 ^ 468 : Nat) : Int) = (74515520334503023420888356423889215182354016850892788650092079903137892559376525080219577638159805359871625384310009592967646361250590114614852619441627614499 : Int) * ((68187713623046875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082P01AtanShifted.hi) = q11EdgeS003G015082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (74515520334552584362271379554805689892887213241148352922204230301847973989830076726327009631697507068451538541420098372688708094608142686026857477656846906077 : Int) * ((68187713623046875 * 2 ^ 468 : Nat) : Int) = (74515520334552584362271379554805689892887213241148352922204230301847973989830076726327009631697507068451538541420098372688708094608142686026857477656846906077 : Int) * ((68187713623046875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082P01AtanShifted.lo) = q11EdgeS003G015082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G015082P01AtanValue_exact : atanI q11EdgeS003G015082P01AtanArgument = q11EdgeS003G015082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G015082P01AtanArgument q11EdgeS003G015082P01AtanMagnitude q11EdgeS003G015082P01AtanPositive q11EdgeS003G015082P01AtanValue
    q11EdgeS003G015082P01AtanMagnitude_exact q11EdgeS003G015082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P01AtanArgument = N3.frac (5059027338378406452503) (697197444425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (697197444425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 697197444424999999999 rfl
  have hInt7 : (0 : Int) * 697197444425000000000 ≤ (5059027338378406452503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5059027338378406452503 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G015082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082P01AtanPositive.lo = N3.frac (74515520334503023420888356423889215182354016850892788650092079903137892559376525080219577638159805359871625384310009592967646361250590114614852619441627614499) (((68187713623046875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a467859ce3d4f174
  have hBridge10 : q11EdgeS003G015082P01AtanPositive.hi = N3.frac (74515520334552584362271379554805689892887213241148352922204230301847973989830076726327009631697507068451538541420098372688708094608142686026857477656846906077) (((68187713623046875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_24dd6ce144657f88
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (1576530821559 : Int) * ((68187713623046875 * 2 ^ 468 : Nat) : Int) ≤ (74515520334503023420888356423889215182354016850892788650092079903137892559376525080219577638159805359871625384310009592967646361250590114614852619441627614499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7670629140188551791721003636260820572420193636684284757824562304540440653217389072934948036888381044313852044734011396734191551116948572601442632627308724224 rfl
  have hInt13 : (74515520334503023420888356423889215182354016850892788650092079903137892559376525080219577638159805359871625384310009592967646361250590114614852619441627614499 : Int) * 1099511627776 < ((1576530821559 : Int)+1) * ((68187713623046875 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 44298339646947340882555648627731503633865163652458956552301986936875268446890562444887712089145713893280668250114020325513532465328999331398557367372691275775 rfl
  have hBridge14 : (rdn q11EdgeS003G015082P01AtanPositive.lo) = N3.frac (1576530821559) 1099511627776 := root129_rdn_cert (1576530821559 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1576530821561 : Int)-1) * ((68187713623046875 * 2 ^ 468 : Nat) : Int) < (74515520334552584362271379554805689892887213241148352922204230301847973989830076726327009631697507068451538541420098372688708094608142686026857477656846906077 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10194491687211342483277411046161672300317653818960129961147057362619839925176282940971406337490986857552273972864065349433173151378945072437292052351656394751 rfl
  have hInt17 : (74515520334552584362271379554805689892887213241148352922204230301847973989830076726327009631697507068451538541420098372688708094608142686026857477656846906077 : Int) * 1099511627776 ≤ (1576530821561 : Int) * ((68187713623046875 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 41774477099924550190999241217830651905967703470183111348979491878795869174931668576851253788543108080042246321983966372814550865067002831562707947648343605248 rfl
  have hBridge18 : (rup q11EdgeS003G015082P01AtanPositive.hi) = N3.frac (1576530821561) 1099511627776 := root129_rup_cert (1576530821561 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G015082P01AtanValue.lo = N3.frac (1576530821559) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G015082P01AtanValue.hi = N3.frac (1576530821561) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1576530821559 : Int) * 1099511627776 = (1576530821559 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G015082P01AtanPositive.lo) = q11EdgeS003G015082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1576530821561 : Int) * 1099511627776 = (1576530821561 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G015082P01AtanPositive.hi) = q11EdgeS003G015082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G015082P01 : EV := ⟨⟨((-112724789137 : Rat) / 549755813888), ((-112724789135 : Rat) / 549755813888)⟩, ⟨((1538368148937 : Rat) / 2199023255552), ((1538368148939 : Rat) / 2199023255552)⟩, ⟨((1576530821559 : Rat) / 1099511627776), ((1576530821561 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G015082P01AtU_exact : edge q11EdgeS003G015082P01U q11EdgeS003G015082Y = q11EdgeS003G015082P01 := by
  refine q11Edge082_exact q11EdgeS003G015082P01U q11EdgeS003G015082Y q11EdgeS003G015082P01LogArgument q11EdgeS003G015082P01AtanArgument q11EdgeS003G015082P01LogValue q11EdgeS003G015082P01AtanValue q11EdgeS003G015082P01
    q11EdgeS003G015082P01LogArgument_exact q11EdgeS003G015082P01AtanArgument_exact q11EdgeS003G015082P01LogValue_exact q11EdgeS003G015082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P01U = N3.frac (5059027338378406452503) (2537076659599378422500) := rfl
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
  have hInt17 : 0 < (2537076659599378422500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2537076659599378422499 rfl
  have hInt18 : (0 : Int) * 2537076659599378422500 ≤ (5059027338378406452503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5059027338378406452503 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G015082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1014830663839751369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1014830663839751368 rfl
  have hInt22 : (0 : Int) * 1014830663839751369 ≤ (278878977770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 278878977770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G015082P01LogValue.lo = N3.frac (1538368148937) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G015082P01LogValue.hi = N3.frac (1538368148939) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1538368148937 : Int) * (2199023255552 : Int) = (1538368148937 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P01LogValue.lo) = N3.frac (1538368148937) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1538368148939 : Int) * (2199023255552 : Int) = (1538368148939 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P01LogValue.hi) = N3.frac (1538368148939) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G015082P01AtanValue.lo = N3.frac (1576530821559) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G015082P01AtanValue.hi = N3.frac (1576530821561) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1538368148937 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-660655106615 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P01LogValue.lo) - (1 : Rat)) = N3.frac (-660655106615) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2537076659599378422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1115818115115443690144314425344000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5059027338378406452503 : Int) * (-660655106615 : Int) * (1115818115115443690144314425344000 : Int) = (-668454449120917159218434679721469 : Int) * 2537076659599378422500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P01LogValue.lo) - (1 : Rat))) = N3.frac (-668454449120917159218434679721469) (1115818115115443690144314425344000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (278878977770000000 : Int) * (1576530821559 : Int) * (8717329024339403829252456448 : Int) = (3434853937025564044870546875 : Int) * 1014830663839751369 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G015082Y * q11EdgeS003G015082P01AtanValue.lo) = N3.frac (3434853937025564044870546875) (8717329024339403829252456448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1115818115115443690144314425344000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1115818115115443690144314425344000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-668454449120917159218434679721469 : Int) * 8717329024339403829252456448 + (3434853937025564044870546875 : Int) * 1115818115115443690144314425344000) * (1115818115115443690144314425344000 : Int) = (-228793145181644961475004679721469 : Int) * 1115818115115443690144314425344000 * 8717329024339403829252456448 := rfl
  have hBridge57 : ((q11EdgeS003G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P01AtanValue.lo)) = N3.frac (-228793145181644961475004679721469) (1115818115115443690144314425344000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1538368148939 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-660655106613 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P01LogValue.hi) - (1 : Rat)) = N3.frac (-660655106613) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2537076659599378422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5579090575577218450721572126720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5059027338378406452503 : Int) * (-660655106613 : Int) * (5579090575577218450721572126720000 : Int) = (-3342272245594467741415416585702339 : Int) * 2537076659599378422500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3342272245594467741415416585702339) (5579090575577218450721572126720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (278878977770000000 : Int) * (1576530821561 : Int) * (8717329024339403829252456448 : Int) = (3434853937029921528898203125 : Int) * 1014830663839751369 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G015082Y * q11EdgeS003G015082P01AtanValue.hi) = N3.frac (3434853937029921528898203125) (8717329024339403829252456448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5579090575577218450721572126720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5579090575577218450721572126720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3342272245594467741415416585702339 : Int) * 8717329024339403829252456448 + (3434853937029921528898203125 : Int) * 5579090575577218450721572126720000) * (5579090575577218450721572126720000 : Int) = (-1143965725895317962920566585702339 : Int) * 5579090575577218450721572126720000 * 8717329024339403829252456448 := rfl
  have hBridge77 : ((q11EdgeS003G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P01AtanValue.hi)) = N3.frac (-1143965725895317962920566585702339) (5579090575577218450721572126720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1115818115115443690144314425344000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-225449578274 : Int) * 1115818115115443690144314425344000 ≤ (-228793145181644961475004679721469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 605221978738812054889538892333056 rfl
  have hInt80 : (-228793145181644961475004679721469 : Int) * 1099511627776 < ((-225449578274 : Int)+1) * 1115818115115443690144314425344000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 510596136376631635254775533010943 rfl
  have hBridge81 : (rdn ((q11EdgeS003G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P01AtanValue.lo))) = N3.frac (-225449578274) 1099511627776 := root129_rdn_cert (-225449578274 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5579090575577218450721572126720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-225449578270 : Int)-1) * 5579090575577218450721572126720000 < (-1143965725895317962920566585702339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 480063722533853977359208400551935 rfl
  have hInt84 : (-1143965725895317962920566585702339 : Int) * 1099511627776 ≤ (-225449578270 : Int) * 5579090575577218450721572126720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5099026853043364473362363726168064 rfl
  have hBridge85 : (rup ((q11EdgeS003G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P01AtanValue.hi))) = N3.frac (-225449578270) 1099511627776 := root129_rup_cert (-225449578270 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G015082P01.g.lo = N3.frac (-112724789137) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-225449578274 : Int) * 549755813888 = (-112724789137 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P01AtanValue.lo))) = q11EdgeS003G015082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G015082P01.g.hi = N3.frac (-112724789135) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-225449578270 : Int) * 549755813888 = (-112724789135 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P01AtanValue.hi))) = q11EdgeS003G015082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G015082P01.l.lo = N3.frac (1538368148937) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1538368148937 : Int) * 2199023255552 = (1538368148937 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P01LogValue.lo) = q11EdgeS003G015082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G015082P01.l.hi = N3.frac (1538368148939) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1538368148939 : Int) * 2199023255552 = (1538368148939 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P01LogValue.hi) = q11EdgeS003G015082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G015082P01.a.lo = N3.frac (1576530821559) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1576530821559 : Int) * 1099511627776 = (1576530821559 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G015082P01AtanValue.lo = q11EdgeS003G015082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G015082P01.a.hi = N3.frac (1576530821561) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1576530821561 : Int) * 1099511627776 = (1576530821561 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G015082P01AtanValue.hi = q11EdgeS003G015082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G015082P01_exact : edge (q11EdgeS003G015082X - pinnedEdge 1) q11EdgeS003G015082Y = q11EdgeS003G015082P01 := by
  rw [q11EdgeS003G015082P01U_exact]
  exact q11EdgeS003G015082P01AtU_exact

end Li2Lean.P0.Q11Data
end
