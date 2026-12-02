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
def q11EdgeS003G015082F04U : Rat := ((34854552107850752524381 : Rat) / 5074153319198756845000)
def q11EdgeS003G015082F04LogArgument : Rat := ((1216784139744934339686444984699274643999433161 : Rat) / 25747031906735761170500941393434354025000000)
def q11EdgeS003G015082F04AtanArgument : Rat := ((34854552107850752524381 : Rat) / 1394394888850000000000)
theorem q11EdgeS003G015082F04U_exact : q11EdgeS003G015082X + frequencyEdge 4 = q11EdgeS003G015082F04U := by
  have hBridge1 : q11EdgeS003G015082X = N3.frac (12020862171456346721881) (5074153319198756845000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12020862171456346721881 : Int) * 2 + (9 : Int) * 5074153319198756845000) * (5074153319198756845000 : Int) = (34854552107850752524381 : Int) * 5074153319198756845000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G015082X + frequencyEdge 4) = N3.frac (34854552107850752524381) (5074153319198756845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G015082F04U = N3.frac (34854552107850752524381) (5074153319198756845000) := rfl
  have hInt9 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34854552107850752524381 : Int) * 5074153319198756845000 = (34854552107850752524381 : Int) * 5074153319198756845000 := rfl
  have hBridge12 : (q11EdgeS003G015082X + frequencyEdge 4) = q11EdgeS003G015082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G015082F04LogArgument_exact : q11EdgeS003G015082F04U ^ 2 + q11EdgeS003G015082Y ^ 2 = q11EdgeS003G015082F04LogArgument := by
  have hBridge1 : q11EdgeS003G015082F04U = N3.frac (34854552107850752524381) (5074153319198756845000) := rfl
  have hInt2 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34854552107850752524381 : Int) * (34854552107850752524381 : Int) * (25747031906735761170500941393434354025000000 : Int) = (1214839802638883335832122484699274643999433161 : Int) * 5074153319198756845000 * 5074153319198756845000 := rfl
  have hBridge6 : (q11EdgeS003G015082F04U * q11EdgeS003G015082F04U) = N3.frac (1214839802638883335832122484699274643999433161) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F04U ^ 2) = (q11EdgeS003G015082F04U * q11EdgeS003G015082F04U) := pow_two q11EdgeS003G015082F04U
  have hBridge8 : (q11EdgeS003G015082F04U ^ 2) = N3.frac (1214839802638883335832122484699274643999433161) (25747031906735761170500941393434354025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1214839802638883335832122484699274643999433161 : Int) * 1029881276269430446820037655737374161 + (77773484242040154172900000000000000 : Int) * 25747031906735761170500941393434354025000000) * (25747031906735761170500941393434354025000000 : Int) = (1216784139744934339686444984699274643999433161 : Int) * 25747031906735761170500941393434354025000000 * 1029881276269430446820037655737374161 := rfl
  have hBridge21 : ((q11EdgeS003G015082F04U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = N3.frac (1216784139744934339686444984699274643999433161) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G015082F04LogArgument = N3.frac (1216784139744934339686444984699274643999433161) (25747031906735761170500941393434354025000000) := rfl
  have hInt23 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1216784139744934339686444984699274643999433161 : Int) * 25747031906735761170500941393434354025000000 = (1216784139744934339686444984699274643999433161 : Int) * 25747031906735761170500941393434354025000000 := rfl
  have hBridge26 : ((q11EdgeS003G015082F04U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = q11EdgeS003G015082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G015082F04AtanArgument_exact : q11EdgeS003G015082F04U / q11EdgeS003G015082Y = q11EdgeS003G015082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G015082F04U = N3.frac (34854552107850752524381) (5074153319198756845000) := rfl
  have hBridge2 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (278878977770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34854552107850752524381 : Int) * 1014830663839751369 * (1394394888850000000000 : Int) = (34854552107850752524381 : Int) * 5074153319198756845000 * (278878977770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G015082F04U / q11EdgeS003G015082Y) = N3.frac (34854552107850752524381) (1394394888850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G015082F04AtanArgument = N3.frac (34854552107850752524381) (1394394888850000000000) := rfl
  have hInt10 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34854552107850752524381 : Int) * 1394394888850000000000 = (34854552107850752524381 : Int) * 1394394888850000000000 := rfl
  have hBridge13 : (q11EdgeS003G015082F04U / q11EdgeS003G015082Y) = q11EdgeS003G015082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G015082F04LogK : Int := 6
def q11EdgeS003G015082F04LogDown : Rat := ((811906880051 : Rat) / 1099511627776)
def q11EdgeS003G015082F04LogUp : Rat := ((202976720013 : Rat) / 274877906944)
def q11EdgeS003G015082F04LogY : Rat := ((-287604747725 : Rat) / 1911418507827)
theorem q11EdgeS003G015082F04LogK_exact : logRed q11EdgeS003G015082F04LogArgument = q11EdgeS003G015082F04LogK := by
  have hBridge1 : q11EdgeS003G015082F04LogArgument = N3.frac (1216784139744934339686444984699274643999433161) (25747031906735761170500941393434354025000000) := rfl
  have hInt2 : (25747031906735761170500941393434354025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9978891964293289128429778816058075519583559 : Int) * 1216784139744934339686444984699274643999433161 + (471594454784658119566613814721208858005480671 : Int) * 25747031906735761170500941393434354025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G015082F04LogArgument.num = (1216784139744934339686444984699274643999433161 : Int) ∧ q11EdgeS003G015082F04LogArgument.den = (25747031906735761170500941393434354025000000 : Nat) := N3.canonical hInt2 (-9978891964293289128429778816058075519583559) (471594454784658119566613814721208858005480671) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1216784139744934339686444984699274643999433161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1216784139744934339686444984699274643999433161 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1216784139744934339686444984699274643999433161 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25747031906735761170500941393434354025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25747031906735761170500941393434354025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25747031906735761170500941393434354025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (823905021015544357456030124589899328800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1216784139744934339686444984699274643999433161 : Int) * 1 * (823905021015544357456030124589899328800000000 : Int) = (1216784139744934339686444984699274643999433161 : Int) * 25747031906735761170500941393434354025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G015082F04LogArgument / pow2z (5 : Int)) = N3.frac (1216784139744934339686444984699274643999433161) (823905021015544357456030124589899328800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (823905021015544357456030124589899328800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 823905021015544357456030124589899328799999999 rfl
  have hInt41 : (4 : Int) * 823905021015544357456030124589899328800000000 < (1216784139744934339686444984699274643999433161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354732335172625589235214455738226616798299482 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G015082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G015082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G015082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1216784139744934339686444984699274643999433161 : Int) - (Nat.log2 25747031906735761170500941393434354025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G015082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G015082F04LogDown_exact : rdn (q11EdgeS003G015082F04LogArgument / pow2z q11EdgeS003G015082F04LogK) = q11EdgeS003G015082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G015082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G015082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F04LogArgument = N3.frac (1216784139744934339686444984699274643999433161) (25747031906735761170500941393434354025000000) := rfl
  have hInt10 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1647810042031088714912060249179798657600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1216784139744934339686444984699274643999433161 : Int) * 1 * (1647810042031088714912060249179798657600000000 : Int) = (1216784139744934339686444984699274643999433161 : Int) * 25747031906735761170500941393434354025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F04LogArgument / pow2z q11EdgeS003G015082F04LogK) = N3.frac (1216784139744934339686444984699274643999433161) (1647810042031088714912060249179798657600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1647810042031088714912060249179798657600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (811906880051 : Int) * 1647810042031088714912060249179798657600000000 ≤ (1216784139744934339686444984699274643999433161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 804199607837006825262917841925646134823079936 rfl
  have hInt18 : (1216784139744934339686444984699274643999433161 : Int) * 1099511627776 < ((811906880051 : Int)+1) * 1647810042031088714912060249179798657600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 843610434194081889649142407254152522776920063 rfl
  have hBridge19 : (rdn (q11EdgeS003G015082F04LogArgument / pow2z q11EdgeS003G015082F04LogK)) = N3.frac (811906880051) 1099511627776 := root129_rdn_cert (811906880051 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082F04LogDown = N3.frac (811906880051) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (811906880051 : Int) * 1099511627776 = (811906880051 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G015082F04LogArgument / pow2z q11EdgeS003G015082F04LogK)) = q11EdgeS003G015082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082F04LogUp_exact : rup (q11EdgeS003G015082F04LogArgument / pow2z q11EdgeS003G015082F04LogK) = q11EdgeS003G015082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G015082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G015082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F04LogArgument = N3.frac (1216784139744934339686444984699274643999433161) (25747031906735761170500941393434354025000000) := rfl
  have hInt10 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1647810042031088714912060249179798657600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1216784139744934339686444984699274643999433161 : Int) * 1 * (1647810042031088714912060249179798657600000000 : Int) = (1216784139744934339686444984699274643999433161 : Int) * 25747031906735761170500941393434354025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F04LogArgument / pow2z q11EdgeS003G015082F04LogK) = N3.frac (1216784139744934339686444984699274643999433161) (1647810042031088714912060249179798657600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1647810042031088714912060249179798657600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((811906880052 : Int)-1) * 1647810042031088714912060249179798657600000000 < (1216784139744934339686444984699274643999433161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 804199607837006825262917841925646134823079935 rfl
  have hInt18 : (1216784139744934339686444984699274643999433161 : Int) * 1099511627776 ≤ (811906880052 : Int) * 1647810042031088714912060249179798657600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 843610434194081889649142407254152522776920064 rfl
  have hBridge19 : (rup (q11EdgeS003G015082F04LogArgument / pow2z q11EdgeS003G015082F04LogK)) = N3.frac (811906880052) 1099511627776 := root129_rup_cert (811906880052 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082F04LogUp = N3.frac (202976720013) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (811906880052 : Int) * 274877906944 = (202976720013 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G015082F04LogArgument / pow2z q11EdgeS003G015082F04LogK)) = q11EdgeS003G015082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082F04LogY_exact : logCoordinate q11EdgeS003G015082F04LogDown = q11EdgeS003G015082F04LogY := by
  have hBridge1 : q11EdgeS003G015082F04LogDown = N3.frac (811906880051) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((811906880051 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-287604747725 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G015082F04LogDown - (1 : Rat)) = N3.frac (-287604747725) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((811906880051 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1911418507827 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G015082F04LogDown + (1 : Rat)) = N3.frac (1911418507827) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-287604747725 : Int) * 1099511627776 * (1911418507827 : Int) = (-287604747725 : Int) * 1099511627776 * (1911418507827 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G015082F04LogDown - (1 : Rat)) / (q11EdgeS003G015082F04LogDown + (1 : Rat))) = N3.frac (-287604747725) (1911418507827) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G015082F04LogDown = ((q11EdgeS003G015082F04LogDown - (1 : Rat)) / (q11EdgeS003G015082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G015082F04LogDown = N3.frac (-287604747725) (1911418507827) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G015082F04LogY = N3.frac (-287604747725) (1911418507827) := rfl
  have hInt23 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-287604747725 : Int) * 1911418507827 = (-287604747725 : Int) * 1911418507827 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G015082F04LogDown = q11EdgeS003G015082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G015082F04LogH0 : Rat := ((50507829859120288833405308178000175825067159578621476177535814232988320262595144349176491943885616294052749452639865229684348 : Rat) / 50124331533416072348222503858889621601834885911686598638788739255526049249520591785187730767382146065260447980081773756809973)
def q11EdgeS003G015082F04LogH1 : Rat := ((4636298293929313946381082235139177165948396445288509279076934853724929767472871739649458788483410479 : Rat) / 13719460072556878860320282160106801346521202112832477716912326224815091566979333136273261817738643437)
def q11EdgeS003G015082F04LogH2 : Rat := ((3816949662192253452926379234328835412009555777574979277154927407405321189728 : Rat) / 18775670310635521220388354955764498909589533847982435155093356611491399214265)
def q11EdgeS003G015082F04LogH3 : Rat := ((149463787407151647856690848630777705295890538918951 : Rat) / 1027812446697781371173317590071150243405189883680157)
def q11EdgeS003G015082F04LogH4 : Rat := ((4548130694547243988551316 : Rat) / 40188727832699547862881219)
def q11EdgeS003G015082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082F04LogP1 : Rat := ((82716490913960892675625 : Rat) / 3653520712063595260261929)
def q11EdgeS003G015082F04LogP2 : Rat := ((6842017869119374914113330452925319771469140625 : Rat) / 13348213593477680145108020650274678485781686801041)
def q11EdgeS003G015082F04LogP3 : Rat := ((565947708904170843252427631085313249817737610791247336697275634765625 : Rat) / 48767974832819535637372350534453243921011776228525805597645082107769868089)
def q11EdgeS003G015082F04LogP4 : Rat := ((46813208521348831751961744870153367420017639060491171002273048001637327632603686676025390625 : Rat) / 178174806137102322861302365715672744760015611854967243076783457465131059311419910860691711918683681)
def q11EdgeS003G015082F04LogP5 : Rat := ((3872224337309507277304979468351775858485164583071156255907778549903310382294984002597520702065453090763092041015625 : Rat) / 650965344589819121405487063102462618205647868982942839464788821500338301941825867340100399576391507341044778962100957880649)
def q11EdgeS003G015082F04LogP6 : Rat := ((320296809213880097575802280285011229446281118094294821229794597903595172809788174834626458354998934530732068730712842087805271148681640625 : Rat) / 2378315369294519614899275377614718401675338102504277879517100280173291642097950901051132190009362099235096812989288015168060603973521063920460511921)
theorem q11EdgeS003G015082F04LogH6_exact : hsum (q11EdgeS003G015082F04LogY ^ 2) 6 0 = q11EdgeS003G015082F04LogH6 := by
  have hBridge1 : q11EdgeS003G015082F04LogY = N3.frac (-287604747725) (1911418507827) := rfl
  have hInt2 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-287604747725 : Int) * (-287604747725 : Int) * (3653520712063595260261929 : Int) = (82716490913960892675625 : Int) * 1911418507827 * 1911418507827 := rfl
  have hBridge6 : (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogY) = N3.frac (82716490913960892675625) (3653520712063595260261929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F04LogY ^ 2) = (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogY) := pow_two q11EdgeS003G015082F04LogY
  have hBridge8 : (q11EdgeS003G015082F04LogY ^ 2) = N3.frac (82716490913960892675625) (3653520712063595260261929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G015082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G015082F04LogH5_exact : hsum (q11EdgeS003G015082F04LogY ^ 2) 5 1 = q11EdgeS003G015082F04LogH5 := by
  have hBridge1 : q11EdgeS003G015082F04LogY = N3.frac (-287604747725) (1911418507827) := rfl
  have hInt2 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-287604747725 : Int) * (-287604747725 : Int) * (3653520712063595260261929 : Int) = (82716490913960892675625 : Int) * 1911418507827 * 1911418507827 := rfl
  have hBridge6 : (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogY) = N3.frac (82716490913960892675625) (3653520712063595260261929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F04LogY ^ 2) = (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogY) := pow_two q11EdgeS003G015082F04LogY
  have hBridge8 : (q11EdgeS003G015082F04LogY ^ 2) = N3.frac (82716490913960892675625) (3653520712063595260261929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82716490913960892675625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3653520712063595260261929 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G015082F04LogY ^ 2) * q11EdgeS003G015082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082F04LogY ^ 2) * q11EdgeS003G015082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082F04LogY ^ 2) * q11EdgeS003G015082F04LogH6)) = q11EdgeS003G015082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F04LogY ^ 2) 5 0 q11EdgeS003G015082F04LogH6 q11EdgeS003G015082F04LogH5 q11EdgeS003G015082F04LogH6_exact hBridge32
theorem q11EdgeS003G015082F04LogH4_exact : hsum (q11EdgeS003G015082F04LogY ^ 2) 4 2 = q11EdgeS003G015082F04LogH4 := by
  have hBridge1 : q11EdgeS003G015082F04LogY = N3.frac (-287604747725) (1911418507827) := rfl
  have hInt2 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-287604747725 : Int) * (-287604747725 : Int) * (3653520712063595260261929 : Int) = (82716490913960892675625 : Int) * 1911418507827 * 1911418507827 := rfl
  have hBridge6 : (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogY) = N3.frac (82716490913960892675625) (3653520712063595260261929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F04LogY ^ 2) = (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogY) := pow_two q11EdgeS003G015082F04LogY
  have hBridge8 : (q11EdgeS003G015082F04LogY ^ 2) = N3.frac (82716490913960892675625) (3653520712063595260261929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F04LogH4 = N3.frac (4548130694547243988551316) (40188727832699547862881219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40188727832699547862881219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82716490913960892675625 : Int) * (1 : Int) * (40188727832699547862881219 : Int) = (82716490913960892675625 : Int) * 3653520712063595260261929 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G015082F04LogY ^ 2) * q11EdgeS003G015082F04LogH5) = N3.frac (82716490913960892675625) (40188727832699547862881219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40188727832699547862881219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40188727832699547862881219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40188727832699547862881219 + (82716490913960892675625 : Int) * 9) * (40188727832699547862881219 : Int) = (4548130694547243988551316 : Int) * 9 * 40188727832699547862881219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082F04LogY ^ 2) * q11EdgeS003G015082F04LogH5)) = N3.frac (4548130694547243988551316) (40188727832699547862881219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40188727832699547862881219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40188727832699547862881219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4548130694547243988551316 : Int) * 40188727832699547862881219 = (4548130694547243988551316 : Int) * 40188727832699547862881219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082F04LogY ^ 2) * q11EdgeS003G015082F04LogH5)) = q11EdgeS003G015082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F04LogY ^ 2) 4 1 q11EdgeS003G015082F04LogH5 q11EdgeS003G015082F04LogH4 q11EdgeS003G015082F04LogH5_exact hBridge32
theorem q11EdgeS003G015082F04LogH3_exact : hsum (q11EdgeS003G015082F04LogY ^ 2) 3 3 = q11EdgeS003G015082F04LogH3 := by
  have hBridge1 : q11EdgeS003G015082F04LogY = N3.frac (-287604747725) (1911418507827) := rfl
  have hInt2 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-287604747725 : Int) * (-287604747725 : Int) * (3653520712063595260261929 : Int) = (82716490913960892675625 : Int) * 1911418507827 * 1911418507827 := rfl
  have hBridge6 : (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogY) = N3.frac (82716490913960892675625) (3653520712063595260261929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F04LogY ^ 2) = (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogY) := pow_two q11EdgeS003G015082F04LogY
  have hBridge8 : (q11EdgeS003G015082F04LogY ^ 2) = N3.frac (82716490913960892675625) (3653520712063595260261929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F04LogH3 = N3.frac (149463787407151647856690848630777705295890538918951) (1027812446697781371173317590071150243405189883680157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F04LogH4 = N3.frac (4548130694547243988551316) (40188727832699547862881219) := rfl
  have hInt19 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40188727832699547862881219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (146830349528254481596188227153021463343598554811451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82716490913960892675625 : Int) * (4548130694547243988551316 : Int) * (146830349528254481596188227153021463343598554811451 : Int) = (376205411271023751500374496822320278898854872500 : Int) * 3653520712063595260261929 * 40188727832699547862881219 := rfl
  have hBridge23 : ((q11EdgeS003G015082F04LogY ^ 2) * q11EdgeS003G015082F04LogH4) = N3.frac (376205411271023751500374496822320278898854872500) (146830349528254481596188227153021463343598554811451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (146830349528254481596188227153021463343598554811451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1027812446697781371173317590071150243405189883680157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 146830349528254481596188227153021463343598554811451 + (376205411271023751500374496822320278898854872500 : Int) * 7) * (1027812446697781371173317590071150243405189883680157 : Int) = (149463787407151647856690848630777705295890538918951 : Int) * 7 * 146830349528254481596188227153021463343598554811451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082F04LogY ^ 2) * q11EdgeS003G015082F04LogH4)) = N3.frac (149463787407151647856690848630777705295890538918951) (1027812446697781371173317590071150243405189883680157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1027812446697781371173317590071150243405189883680157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1027812446697781371173317590071150243405189883680157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (149463787407151647856690848630777705295890538918951 : Int) * 1027812446697781371173317590071150243405189883680157 = (149463787407151647856690848630777705295890538918951 : Int) * 1027812446697781371173317590071150243405189883680157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082F04LogY ^ 2) * q11EdgeS003G015082F04LogH4)) = q11EdgeS003G015082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F04LogY ^ 2) 3 2 q11EdgeS003G015082F04LogH4 q11EdgeS003G015082F04LogH3 q11EdgeS003G015082F04LogH4_exact hBridge32
theorem q11EdgeS003G015082F04LogH2_exact : hsum (q11EdgeS003G015082F04LogY ^ 2) 2 4 = q11EdgeS003G015082F04LogH2 := by
  have hBridge1 : q11EdgeS003G015082F04LogY = N3.frac (-287604747725) (1911418507827) := rfl
  have hInt2 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-287604747725 : Int) * (-287604747725 : Int) * (3653520712063595260261929 : Int) = (82716490913960892675625 : Int) * 1911418507827 * 1911418507827 := rfl
  have hBridge6 : (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogY) = N3.frac (82716490913960892675625) (3653520712063595260261929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F04LogY ^ 2) = (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogY) := pow_two q11EdgeS003G015082F04LogY
  have hBridge8 : (q11EdgeS003G015082F04LogY ^ 2) = N3.frac (82716490913960892675625) (3653520712063595260261929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F04LogH2 = N3.frac (3816949662192253452926379234328835412009555777574979277154927407405321189728) (18775670310635521220388354955764498909589533847982435155093356611491399214265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F04LogH3 = N3.frac (149463787407151647856690848630777705295890538918951) (1027812446697781371173317590071150243405189883680157) := rfl
  have hInt19 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1027812446697781371173317590071150243405189883680157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3755134062127104244077670991152899781917906769596487031018671322298279842853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82716490913960892675625 : Int) * (149463787407151647856690848630777705295890538918951 : Int) * (3755134062127104244077670991152899781917906769596487031018671322298279842853 : Int) = (12363120013029841769741648635187126018329801595698449227251217021408269375 : Int) * 3653520712063595260261929 * 1027812446697781371173317590071150243405189883680157 := rfl
  have hBridge23 : ((q11EdgeS003G015082F04LogY ^ 2) * q11EdgeS003G015082F04LogH3) = N3.frac (12363120013029841769741648635187126018329801595698449227251217021408269375) (3755134062127104244077670991152899781917906769596487031018671322298279842853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3755134062127104244077670991152899781917906769596487031018671322298279842853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18775670310635521220388354955764498909589533847982435155093356611491399214265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3755134062127104244077670991152899781917906769596487031018671322298279842853 + (12363120013029841769741648635187126018329801595698449227251217021408269375 : Int) * 5) * (18775670310635521220388354955764498909589533847982435155093356611491399214265 : Int) = (3816949662192253452926379234328835412009555777574979277154927407405321189728 : Int) * 5 * 3755134062127104244077670991152899781917906769596487031018671322298279842853 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082F04LogY ^ 2) * q11EdgeS003G015082F04LogH3)) = N3.frac (3816949662192253452926379234328835412009555777574979277154927407405321189728) (18775670310635521220388354955764498909589533847982435155093356611491399214265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18775670310635521220388354955764498909589533847982435155093356611491399214265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18775670310635521220388354955764498909589533847982435155093356611491399214265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3816949662192253452926379234328835412009555777574979277154927407405321189728 : Int) * 18775670310635521220388354955764498909589533847982435155093356611491399214265 = (3816949662192253452926379234328835412009555777574979277154927407405321189728 : Int) * 18775670310635521220388354955764498909589533847982435155093356611491399214265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082F04LogY ^ 2) * q11EdgeS003G015082F04LogH3)) = q11EdgeS003G015082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F04LogY ^ 2) 2 3 q11EdgeS003G015082F04LogH3 q11EdgeS003G015082F04LogH2 q11EdgeS003G015082F04LogH3_exact hBridge32
theorem q11EdgeS003G015082F04LogH1_exact : hsum (q11EdgeS003G015082F04LogY ^ 2) 1 5 = q11EdgeS003G015082F04LogH1 := by
  have hBridge1 : q11EdgeS003G015082F04LogY = N3.frac (-287604747725) (1911418507827) := rfl
  have hInt2 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-287604747725 : Int) * (-287604747725 : Int) * (3653520712063595260261929 : Int) = (82716490913960892675625 : Int) * 1911418507827 * 1911418507827 := rfl
  have hBridge6 : (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogY) = N3.frac (82716490913960892675625) (3653520712063595260261929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F04LogY ^ 2) = (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogY) := pow_two q11EdgeS003G015082F04LogY
  have hBridge8 : (q11EdgeS003G015082F04LogY ^ 2) = N3.frac (82716490913960892675625) (3653520712063595260261929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F04LogH1 = N3.frac (4636298293929313946381082235139177165948396445288509279076934853724929767472871739649458788483410479) (13719460072556878860320282160106801346521202112832477716912326224815091566979333136273261817738643437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F04LogH2 = N3.frac (3816949662192253452926379234328835412009555777574979277154927407405321189728) (18775670310635521220388354955764498909589533847982435155093356611491399214265) := rfl
  have hInt19 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18775670310635521220388354955764498909589533847982435155093356611491399214265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13719460072556878860320282160106801346521202112832477716912326224815091566979333136273261817738643437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82716490913960892675625 : Int) * (3816949662192253452926379234328835412009555777574979277154927407405321189728 : Int) * (13719460072556878860320282160106801346521202112832477716912326224815091566979333136273261817738643437 : Int) = (63144936410354326274321515103576717107995741011016706772826112119899245146427360891704849237196000 : Int) * 3653520712063595260261929 * 18775670310635521220388354955764498909589533847982435155093356611491399214265 := rfl
  have hBridge23 : ((q11EdgeS003G015082F04LogY ^ 2) * q11EdgeS003G015082F04LogH2) = N3.frac (63144936410354326274321515103576717107995741011016706772826112119899245146427360891704849237196000) (13719460072556878860320282160106801346521202112832477716912326224815091566979333136273261817738643437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13719460072556878860320282160106801346521202112832477716912326224815091566979333136273261817738643437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13719460072556878860320282160106801346521202112832477716912326224815091566979333136273261817738643437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13719460072556878860320282160106801346521202112832477716912326224815091566979333136273261817738643437 + (63144936410354326274321515103576717107995741011016706772826112119899245146427360891704849237196000 : Int) * 3) * (13719460072556878860320282160106801346521202112832477716912326224815091566979333136273261817738643437 : Int) = (4636298293929313946381082235139177165948396445288509279076934853724929767472871739649458788483410479 : Int) * 3 * 13719460072556878860320282160106801346521202112832477716912326224815091566979333136273261817738643437 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082F04LogY ^ 2) * q11EdgeS003G015082F04LogH2)) = N3.frac (4636298293929313946381082235139177165948396445288509279076934853724929767472871739649458788483410479) (13719460072556878860320282160106801346521202112832477716912326224815091566979333136273261817738643437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13719460072556878860320282160106801346521202112832477716912326224815091566979333136273261817738643437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13719460072556878860320282160106801346521202112832477716912326224815091566979333136273261817738643437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4636298293929313946381082235139177165948396445288509279076934853724929767472871739649458788483410479 : Int) * 13719460072556878860320282160106801346521202112832477716912326224815091566979333136273261817738643437 = (4636298293929313946381082235139177165948396445288509279076934853724929767472871739649458788483410479 : Int) * 13719460072556878860320282160106801346521202112832477716912326224815091566979333136273261817738643437 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082F04LogY ^ 2) * q11EdgeS003G015082F04LogH2)) = q11EdgeS003G015082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F04LogY ^ 2) 1 4 q11EdgeS003G015082F04LogH2 q11EdgeS003G015082F04LogH1 q11EdgeS003G015082F04LogH2_exact hBridge32
theorem q11EdgeS003G015082F04LogH0_exact : hsum (q11EdgeS003G015082F04LogY ^ 2) 0 6 = q11EdgeS003G015082F04LogH0 := by
  have hBridge1 : q11EdgeS003G015082F04LogY = N3.frac (-287604747725) (1911418507827) := rfl
  have hInt2 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-287604747725 : Int) * (-287604747725 : Int) * (3653520712063595260261929 : Int) = (82716490913960892675625 : Int) * 1911418507827 * 1911418507827 := rfl
  have hBridge6 : (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogY) = N3.frac (82716490913960892675625) (3653520712063595260261929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F04LogY ^ 2) = (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogY) := pow_two q11EdgeS003G015082F04LogY
  have hBridge8 : (q11EdgeS003G015082F04LogY ^ 2) = N3.frac (82716490913960892675625) (3653520712063595260261929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F04LogH0 = N3.frac (50507829859120288833405308178000175825067159578621476177535814232988320262595144349176491943885616294052749452639865229684348) (50124331533416072348222503858889621601834885911686598638788739255526049249520591785187730767382146065260447980081773756809973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F04LogH1 = N3.frac (4636298293929313946381082235139177165948396445288509279076934853724929767472871739649458788483410479) (13719460072556878860320282160106801346521202112832477716912326224815091566979333136273261817738643437) := rfl
  have hInt19 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13719460072556878860320282160106801346521202112832477716912326224815091566979333136273261817738643437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50124331533416072348222503858889621601834885911686598638788739255526049249520591785187730767382146065260447980081773756809973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82716490913960892675625 : Int) * (4636298293929313946381082235139177165948396445288509279076934853724929767472871739649458788483410479 : Int) * (50124331533416072348222503858889621601834885911686598638788739255526049249520591785187730767382146065260447980081773756809973 : Int) = (383498325704216485182804319110554223232273666934877538747074977462271013074552563988761176503470228792301472558091472874375 : Int) * 3653520712063595260261929 * 13719460072556878860320282160106801346521202112832477716912326224815091566979333136273261817738643437 := rfl
  have hBridge23 : ((q11EdgeS003G015082F04LogY ^ 2) * q11EdgeS003G015082F04LogH1) = N3.frac (383498325704216485182804319110554223232273666934877538747074977462271013074552563988761176503470228792301472558091472874375) (50124331533416072348222503858889621601834885911686598638788739255526049249520591785187730767382146065260447980081773756809973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50124331533416072348222503858889621601834885911686598638788739255526049249520591785187730767382146065260447980081773756809973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50124331533416072348222503858889621601834885911686598638788739255526049249520591785187730767382146065260447980081773756809973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50124331533416072348222503858889621601834885911686598638788739255526049249520591785187730767382146065260447980081773756809973 + (383498325704216485182804319110554223232273666934877538747074977462271013074552563988761176503470228792301472558091472874375 : Int) * 1) * (50124331533416072348222503858889621601834885911686598638788739255526049249520591785187730767382146065260447980081773756809973 : Int) = (50507829859120288833405308178000175825067159578621476177535814232988320262595144349176491943885616294052749452639865229684348 : Int) * 1 * 50124331533416072348222503858889621601834885911686598638788739255526049249520591785187730767382146065260447980081773756809973 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082F04LogY ^ 2) * q11EdgeS003G015082F04LogH1)) = N3.frac (50507829859120288833405308178000175825067159578621476177535814232988320262595144349176491943885616294052749452639865229684348) (50124331533416072348222503858889621601834885911686598638788739255526049249520591785187730767382146065260447980081773756809973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50124331533416072348222503858889621601834885911686598638788739255526049249520591785187730767382146065260447980081773756809973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50124331533416072348222503858889621601834885911686598638788739255526049249520591785187730767382146065260447980081773756809973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50507829859120288833405308178000175825067159578621476177535814232988320262595144349176491943885616294052749452639865229684348 : Int) * 50124331533416072348222503858889621601834885911686598638788739255526049249520591785187730767382146065260447980081773756809973 = (50507829859120288833405308178000175825067159578621476177535814232988320262595144349176491943885616294052749452639865229684348 : Int) * 50124331533416072348222503858889621601834885911686598638788739255526049249520591785187730767382146065260447980081773756809973 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082F04LogY ^ 2) * q11EdgeS003G015082F04LogH1)) = q11EdgeS003G015082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F04LogY ^ 2) 0 5 q11EdgeS003G015082F04LogH1 q11EdgeS003G015082F04LogH0 q11EdgeS003G015082F04LogH1_exact hBridge32
theorem q11EdgeS003G015082F04LogP0_exact : (q11EdgeS003G015082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G015082F04LogP0 := by
  have hBridge1 : q11EdgeS003G015082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G015082F04LogP1_exact : (q11EdgeS003G015082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G015082F04LogP1 := by
  have hBridge1 : q11EdgeS003G015082F04LogP1 = N3.frac (82716490913960892675625) (3653520712063595260261929) := rfl
  have hBridge2 : q11EdgeS003G015082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082F04LogY = N3.frac (-287604747725) (1911418507827) := rfl
  have hInt4 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-287604747725 : Int) * (-287604747725 : Int) * (3653520712063595260261929 : Int) = (82716490913960892675625 : Int) * 1911418507827 * 1911418507827 := rfl
  have hBridge8 : (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogY) = N3.frac (82716490913960892675625) (3653520712063595260261929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F04LogY ^ 2) = (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogY) := pow_two q11EdgeS003G015082F04LogY
  have hBridge10 : (q11EdgeS003G015082F04LogY ^ 2) = N3.frac (82716490913960892675625) (3653520712063595260261929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (82716490913960892675625 : Int) * (3653520712063595260261929 : Int) = (82716490913960892675625 : Int) * 1 * 3653520712063595260261929 := rfl
  have hBridge15 : (q11EdgeS003G015082F04LogP0 * (q11EdgeS003G015082F04LogY ^ 2)) = N3.frac (82716490913960892675625) (3653520712063595260261929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82716490913960892675625 : Int) * 3653520712063595260261929 = (82716490913960892675625 : Int) * 3653520712063595260261929 := rfl
  have hBridge19 : (q11EdgeS003G015082F04LogP0 * (q11EdgeS003G015082F04LogY ^ 2)) = q11EdgeS003G015082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F04LogY ^ 2) 0 q11EdgeS003G015082F04LogP0 q11EdgeS003G015082F04LogP1 q11EdgeS003G015082F04LogP0_exact hBridge19
theorem q11EdgeS003G015082F04LogP2_exact : (q11EdgeS003G015082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G015082F04LogP2 := by
  have hBridge1 : q11EdgeS003G015082F04LogP2 = N3.frac (6842017869119374914113330452925319771469140625) (13348213593477680145108020650274678485781686801041) := rfl
  have hBridge2 : q11EdgeS003G015082F04LogP1 = N3.frac (82716490913960892675625) (3653520712063595260261929) := rfl
  have hBridge3 : q11EdgeS003G015082F04LogY = N3.frac (-287604747725) (1911418507827) := rfl
  have hInt4 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-287604747725 : Int) * (-287604747725 : Int) * (3653520712063595260261929 : Int) = (82716490913960892675625 : Int) * 1911418507827 * 1911418507827 := rfl
  have hBridge8 : (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogY) = N3.frac (82716490913960892675625) (3653520712063595260261929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F04LogY ^ 2) = (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogY) := pow_two q11EdgeS003G015082F04LogY
  have hBridge10 : (q11EdgeS003G015082F04LogY ^ 2) = N3.frac (82716490913960892675625) (3653520712063595260261929) := hBridge9.trans hBridge8
  have hInt11 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13348213593477680145108020650274678485781686801041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82716490913960892675625 : Int) * (82716490913960892675625 : Int) * (13348213593477680145108020650274678485781686801041 : Int) = (6842017869119374914113330452925319771469140625 : Int) * 3653520712063595260261929 * 3653520712063595260261929 := rfl
  have hBridge15 : (q11EdgeS003G015082F04LogP1 * (q11EdgeS003G015082F04LogY ^ 2)) = N3.frac (6842017869119374914113330452925319771469140625) (13348213593477680145108020650274678485781686801041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13348213593477680145108020650274678485781686801041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13348213593477680145108020650274678485781686801041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6842017869119374914113330452925319771469140625 : Int) * 13348213593477680145108020650274678485781686801041 = (6842017869119374914113330452925319771469140625 : Int) * 13348213593477680145108020650274678485781686801041 := rfl
  have hBridge19 : (q11EdgeS003G015082F04LogP1 * (q11EdgeS003G015082F04LogY ^ 2)) = q11EdgeS003G015082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F04LogY ^ 2) 1 q11EdgeS003G015082F04LogP1 q11EdgeS003G015082F04LogP2 q11EdgeS003G015082F04LogP1_exact hBridge19
theorem q11EdgeS003G015082F04LogP3_exact : (q11EdgeS003G015082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G015082F04LogP3 := by
  have hBridge1 : q11EdgeS003G015082F04LogP3 = N3.frac (565947708904170843252427631085313249817737610791247336697275634765625) (48767974832819535637372350534453243921011776228525805597645082107769868089) := rfl
  have hBridge2 : q11EdgeS003G015082F04LogP2 = N3.frac (6842017869119374914113330452925319771469140625) (13348213593477680145108020650274678485781686801041) := rfl
  have hBridge3 : q11EdgeS003G015082F04LogY = N3.frac (-287604747725) (1911418507827) := rfl
  have hInt4 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-287604747725 : Int) * (-287604747725 : Int) * (3653520712063595260261929 : Int) = (82716490913960892675625 : Int) * 1911418507827 * 1911418507827 := rfl
  have hBridge8 : (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogY) = N3.frac (82716490913960892675625) (3653520712063595260261929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F04LogY ^ 2) = (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogY) := pow_two q11EdgeS003G015082F04LogY
  have hBridge10 : (q11EdgeS003G015082F04LogY ^ 2) = N3.frac (82716490913960892675625) (3653520712063595260261929) := hBridge9.trans hBridge8
  have hInt11 : (13348213593477680145108020650274678485781686801041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (48767974832819535637372350534453243921011776228525805597645082107769868089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6842017869119374914113330452925319771469140625 : Int) * (82716490913960892675625 : Int) * (48767974832819535637372350534453243921011776228525805597645082107769868089 : Int) = (565947708904170843252427631085313249817737610791247336697275634765625 : Int) * 13348213593477680145108020650274678485781686801041 * 3653520712063595260261929 := rfl
  have hBridge15 : (q11EdgeS003G015082F04LogP2 * (q11EdgeS003G015082F04LogY ^ 2)) = N3.frac (565947708904170843252427631085313249817737610791247336697275634765625) (48767974832819535637372350534453243921011776228525805597645082107769868089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48767974832819535637372350534453243921011776228525805597645082107769868089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (48767974832819535637372350534453243921011776228525805597645082107769868089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (565947708904170843252427631085313249817737610791247336697275634765625 : Int) * 48767974832819535637372350534453243921011776228525805597645082107769868089 = (565947708904170843252427631085313249817737610791247336697275634765625 : Int) * 48767974832819535637372350534453243921011776228525805597645082107769868089 := rfl
  have hBridge19 : (q11EdgeS003G015082F04LogP2 * (q11EdgeS003G015082F04LogY ^ 2)) = q11EdgeS003G015082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F04LogY ^ 2) 2 q11EdgeS003G015082F04LogP2 q11EdgeS003G015082F04LogP3 q11EdgeS003G015082F04LogP2_exact hBridge19
theorem q11EdgeS003G015082F04LogP4_exact : (q11EdgeS003G015082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G015082F04LogP4 := by
  have hBridge1 : q11EdgeS003G015082F04LogP4 = N3.frac (46813208521348831751961744870153367420017639060491171002273048001637327632603686676025390625) (178174806137102322861302365715672744760015611854967243076783457465131059311419910860691711918683681) := rfl
  have hBridge2 : q11EdgeS003G015082F04LogP3 = N3.frac (565947708904170843252427631085313249817737610791247336697275634765625) (48767974832819535637372350534453243921011776228525805597645082107769868089) := rfl
  have hBridge3 : q11EdgeS003G015082F04LogY = N3.frac (-287604747725) (1911418507827) := rfl
  have hInt4 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-287604747725 : Int) * (-287604747725 : Int) * (3653520712063595260261929 : Int) = (82716490913960892675625 : Int) * 1911418507827 * 1911418507827 := rfl
  have hBridge8 : (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogY) = N3.frac (82716490913960892675625) (3653520712063595260261929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F04LogY ^ 2) = (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogY) := pow_two q11EdgeS003G015082F04LogY
  have hBridge10 : (q11EdgeS003G015082F04LogY ^ 2) = N3.frac (82716490913960892675625) (3653520712063595260261929) := hBridge9.trans hBridge8
  have hInt11 : (48767974832819535637372350534453243921011776228525805597645082107769868089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178174806137102322861302365715672744760015611854967243076783457465131059311419910860691711918683681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (565947708904170843252427631085313249817737610791247336697275634765625 : Int) * (82716490913960892675625 : Int) * (178174806137102322861302365715672744760015611854967243076783457465131059311419910860691711918683681 : Int) = (46813208521348831751961744870153367420017639060491171002273048001637327632603686676025390625 : Int) * 48767974832819535637372350534453243921011776228525805597645082107769868089 * 3653520712063595260261929 := rfl
  have hBridge15 : (q11EdgeS003G015082F04LogP3 * (q11EdgeS003G015082F04LogY ^ 2)) = N3.frac (46813208521348831751961744870153367420017639060491171002273048001637327632603686676025390625) (178174806137102322861302365715672744760015611854967243076783457465131059311419910860691711918683681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (178174806137102322861302365715672744760015611854967243076783457465131059311419910860691711918683681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (178174806137102322861302365715672744760015611854967243076783457465131059311419910860691711918683681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46813208521348831751961744870153367420017639060491171002273048001637327632603686676025390625 : Int) * 178174806137102322861302365715672744760015611854967243076783457465131059311419910860691711918683681 = (46813208521348831751961744870153367420017639060491171002273048001637327632603686676025390625 : Int) * 178174806137102322861302365715672744760015611854967243076783457465131059311419910860691711918683681 := rfl
  have hBridge19 : (q11EdgeS003G015082F04LogP3 * (q11EdgeS003G015082F04LogY ^ 2)) = q11EdgeS003G015082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F04LogY ^ 2) 3 q11EdgeS003G015082F04LogP3 q11EdgeS003G015082F04LogP4 q11EdgeS003G015082F04LogP3_exact hBridge19
theorem q11EdgeS003G015082F04LogP5_exact : (q11EdgeS003G015082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G015082F04LogP5 := by
  have hBridge1 : q11EdgeS003G015082F04LogP5 = N3.frac (3872224337309507277304979468351775858485164583071156255907778549903310382294984002597520702065453090763092041015625) (650965344589819121405487063102462618205647868982942839464788821500338301941825867340100399576391507341044778962100957880649) := rfl
  have hBridge2 : q11EdgeS003G015082F04LogP4 = N3.frac (46813208521348831751961744870153367420017639060491171002273048001637327632603686676025390625) (178174806137102322861302365715672744760015611854967243076783457465131059311419910860691711918683681) := rfl
  have hBridge3 : q11EdgeS003G015082F04LogY = N3.frac (-287604747725) (1911418507827) := rfl
  have hInt4 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-287604747725 : Int) * (-287604747725 : Int) * (3653520712063595260261929 : Int) = (82716490913960892675625 : Int) * 1911418507827 * 1911418507827 := rfl
  have hBridge8 : (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogY) = N3.frac (82716490913960892675625) (3653520712063595260261929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F04LogY ^ 2) = (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogY) := pow_two q11EdgeS003G015082F04LogY
  have hBridge10 : (q11EdgeS003G015082F04LogY ^ 2) = N3.frac (82716490913960892675625) (3653520712063595260261929) := hBridge9.trans hBridge8
  have hInt11 : (178174806137102322861302365715672744760015611854967243076783457465131059311419910860691711918683681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (650965344589819121405487063102462618205647868982942839464788821500338301941825867340100399576391507341044778962100957880649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46813208521348831751961744870153367420017639060491171002273048001637327632603686676025390625 : Int) * (82716490913960892675625 : Int) * (650965344589819121405487063102462618205647868982942839464788821500338301941825867340100399576391507341044778962100957880649 : Int) = (3872224337309507277304979468351775858485164583071156255907778549903310382294984002597520702065453090763092041015625 : Int) * 178174806137102322861302365715672744760015611854967243076783457465131059311419910860691711918683681 * 3653520712063595260261929 := rfl
  have hBridge15 : (q11EdgeS003G015082F04LogP4 * (q11EdgeS003G015082F04LogY ^ 2)) = N3.frac (3872224337309507277304979468351775858485164583071156255907778549903310382294984002597520702065453090763092041015625) (650965344589819121405487063102462618205647868982942839464788821500338301941825867340100399576391507341044778962100957880649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (650965344589819121405487063102462618205647868982942839464788821500338301941825867340100399576391507341044778962100957880649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (650965344589819121405487063102462618205647868982942839464788821500338301941825867340100399576391507341044778962100957880649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3872224337309507277304979468351775858485164583071156255907778549903310382294984002597520702065453090763092041015625 : Int) * 650965344589819121405487063102462618205647868982942839464788821500338301941825867340100399576391507341044778962100957880649 = (3872224337309507277304979468351775858485164583071156255907778549903310382294984002597520702065453090763092041015625 : Int) * 650965344589819121405487063102462618205647868982942839464788821500338301941825867340100399576391507341044778962100957880649 := rfl
  have hBridge19 : (q11EdgeS003G015082F04LogP4 * (q11EdgeS003G015082F04LogY ^ 2)) = q11EdgeS003G015082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F04LogY ^ 2) 4 q11EdgeS003G015082F04LogP4 q11EdgeS003G015082F04LogP5 q11EdgeS003G015082F04LogP4_exact hBridge19
theorem q11EdgeS003G015082F04LogP6_exact : (q11EdgeS003G015082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G015082F04LogP6 := by
  have hBridge1 : q11EdgeS003G015082F04LogP6 = N3.frac (320296809213880097575802280285011229446281118094294821229794597903595172809788174834626458354998934530732068730712842087805271148681640625) (2378315369294519614899275377614718401675338102504277879517100280173291642097950901051132190009362099235096812989288015168060603973521063920460511921) := rfl
  have hBridge2 : q11EdgeS003G015082F04LogP5 = N3.frac (3872224337309507277304979468351775858485164583071156255907778549903310382294984002597520702065453090763092041015625) (650965344589819121405487063102462618205647868982942839464788821500338301941825867340100399576391507341044778962100957880649) := rfl
  have hBridge3 : q11EdgeS003G015082F04LogY = N3.frac (-287604747725) (1911418507827) := rfl
  have hInt4 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-287604747725 : Int) * (-287604747725 : Int) * (3653520712063595260261929 : Int) = (82716490913960892675625 : Int) * 1911418507827 * 1911418507827 := rfl
  have hBridge8 : (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogY) = N3.frac (82716490913960892675625) (3653520712063595260261929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F04LogY ^ 2) = (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogY) := pow_two q11EdgeS003G015082F04LogY
  have hBridge10 : (q11EdgeS003G015082F04LogY ^ 2) = N3.frac (82716490913960892675625) (3653520712063595260261929) := hBridge9.trans hBridge8
  have hInt11 : (650965344589819121405487063102462618205647868982942839464788821500338301941825867340100399576391507341044778962100957880649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2378315369294519614899275377614718401675338102504277879517100280173291642097950901051132190009362099235096812989288015168060603973521063920460511921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3872224337309507277304979468351775858485164583071156255907778549903310382294984002597520702065453090763092041015625 : Int) * (82716490913960892675625 : Int) * (2378315369294519614899275377614718401675338102504277879517100280173291642097950901051132190009362099235096812989288015168060603973521063920460511921 : Int) = (320296809213880097575802280285011229446281118094294821229794597903595172809788174834626458354998934530732068730712842087805271148681640625 : Int) * 650965344589819121405487063102462618205647868982942839464788821500338301941825867340100399576391507341044778962100957880649 * 3653520712063595260261929 := rfl
  have hBridge15 : (q11EdgeS003G015082F04LogP5 * (q11EdgeS003G015082F04LogY ^ 2)) = N3.frac (320296809213880097575802280285011229446281118094294821229794597903595172809788174834626458354998934530732068730712842087805271148681640625) (2378315369294519614899275377614718401675338102504277879517100280173291642097950901051132190009362099235096812989288015168060603973521063920460511921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2378315369294519614899275377614718401675338102504277879517100280173291642097950901051132190009362099235096812989288015168060603973521063920460511921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2378315369294519614899275377614718401675338102504277879517100280173291642097950901051132190009362099235096812989288015168060603973521063920460511921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (320296809213880097575802280285011229446281118094294821229794597903595172809788174834626458354998934530732068730712842087805271148681640625 : Int) * 2378315369294519614899275377614718401675338102504277879517100280173291642097950901051132190009362099235096812989288015168060603973521063920460511921 = (320296809213880097575802280285011229446281118094294821229794597903595172809788174834626458354998934530732068730712842087805271148681640625 : Int) * 2378315369294519614899275377614718401675338102504277879517100280173291642097950901051132190009362099235096812989288015168060603973521063920460511921 := rfl
  have hBridge19 : (q11EdgeS003G015082F04LogP5 * (q11EdgeS003G015082F04LogY ^ 2)) = q11EdgeS003G015082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F04LogY ^ 2) 5 q11EdgeS003G015082F04LogP5 q11EdgeS003G015082F04LogP6 q11EdgeS003G015082F04LogP5_exact hBridge19
def q11EdgeS003G015082F04LogPositive : QI := ⟨((2119664547907 : Rat) / 549755813888), ((1059832273977 : Rat) / 274877906944)⟩
theorem q11EdgeS003G015082F04LogPositive_exact : logPos q11EdgeS003G015082F04LogArgument q11EdgeS003G015082F04LogK = q11EdgeS003G015082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G015082F04LogArgument q11EdgeS003G015082F04LogK q11EdgeS003G015082F04LogDown q11EdgeS003G015082F04LogUp q11EdgeS003G015082F04LogY q11EdgeS003G015082F04LogH0 q11EdgeS003G015082F04LogP6 q11EdgeS003G015082F04LogPositive
    q11EdgeS003G015082F04LogDown_exact q11EdgeS003G015082F04LogUp_exact q11EdgeS003G015082F04LogY_exact q11EdgeS003G015082F04LogH0_exact q11EdgeS003G015082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F04LogDown = N3.frac (811906880051) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G015082F04LogUp = N3.frac (202976720013) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G015082F04LogY = N3.frac (-287604747725) (1911418507827) := rfl
  have hBridge7 : q11EdgeS003G015082F04LogH0 = N3.frac (50507829859120288833405308178000175825067159578621476177535814232988320262595144349176491943885616294052749452639865229684348) (50124331533416072348222503858889621601834885911686598638788739255526049249520591785187730767382146065260447980081773756809973) := rfl
  have hBridge8 : q11EdgeS003G015082F04LogP6 = N3.frac (320296809213880097575802280285011229446281118094294821229794597903595172809788174834626458354998934530732068730712842087805271148681640625) (2378315369294519614899275377614718401675338102504277879517100280173291642097950901051132190009362099235096812989288015168060603973521063920460511921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (811906880051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 811906880050 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G015082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1911418507827 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1911418507826 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-287604747725 : Int) * 1 < (0 : Int) * 1911418507827 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 287604747724 rfl
  have hBridge16 : q11EdgeS003G015082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G015082F04LogY) = N3.frac (287604747725) (1911418507827) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-287604747725) (1911418507827))
  have hInt18 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50124331533416072348222503858889621601834885911686598638788739255526049249520591785187730767382146065260447980081773756809973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95808574985427991795778534261740549891275903154548782871026621350488179920447162745153526464457799275141084840209460211681126571252158671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-287604747725 : Int) * (50507829859120288833405308178000175825067159578621476177535814232988320262595144349176491943885616294052749452639865229684348 : Int) * (95808574985427991795778534261740549891275903154548782871026621350488179920447162745153526464457799275141084840209460211681126571252158671 : Int) = (-14526291664769512960360668211209619963174084161791746959307285164631070221995182244354864277021717530507190424169120274661366087921108300 : Int) * 1911418507827 * 50124331533416072348222503858889621601834885911686598638788739255526049249520591785187730767382146065260447980081773756809973 := rfl
  have hBridge22 : (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogH0) = N3.frac (-14526291664769512960360668211209619963174084161791746959307285164631070221995182244354864277021717530507190424169120274661366087921108300) (95808574985427991795778534261740549891275903154548782871026621350488179920447162745153526464457799275141084840209460211681126571252158671) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (95808574985427991795778534261740549891275903154548782871026621350488179920447162745153526464457799275141084840209460211681126571252158671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (95808574985427991795778534261740549891275903154548782871026621350488179920447162745153526464457799275141084840209460211681126571252158671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14526291664769512960360668211209619963174084161791746959307285164631070221995182244354864277021717530507190424169120274661366087921108300 : Int) * (95808574985427991795778534261740549891275903154548782871026621350488179920447162745153526464457799275141084840209460211681126571252158671 : Int) = (-29052583329539025920721336422419239926348168323583493918614570329262140443990364488709728554043435061014380848338240549322732175842216600 : Int) * 1 * 95808574985427991795778534261740549891275903154548782871026621350488179920447162745153526464457799275141084840209460211681126571252158671 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogH0)) = N3.frac (-29052583329539025920721336422419239926348168323583493918614570329262140443990364488709728554043435061014380848338240549322732175842216600) (95808574985427991795778534261740549891275903154548782871026621350488179920447162745153526464457799275141084840209460211681126571252158671) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2378315369294519614899275377614718401675338102504277879517100280173291642097950901051132190009362099235096812989288015168060603973521063920460511921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4545956014318951135999555619183887005843073172794444396350739504858756743517755847061465216456621540880077048351868169287668942276572019018000118310714365305667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (287604747725 : Int) * (320296809213880097575802280285011229446281118094294821229794597903595172809788174834626458354998934530732068730712842087805271148681640625 : Int) * (4545956014318951135999555619183887005843073172794444396350739504858756743517755847061465216456621540880077048351868169287668942276572019018000118310714365305667 : Int) = (92118883011080441031686998885850395743689772408940594821569049583631303546486907434000936149799687058354987886864027908080997307641804218292236328125 : Int) * 1911418507827 * 2378315369294519614899275377614718401675338102504277879517100280173291642097950901051132190009362099235096812989288015168060603973521063920460511921 := rfl
  have hBridge32 : ((-q11EdgeS003G015082F04LogY) * q11EdgeS003G015082F04LogP6) = N3.frac (92118883011080441031686998885850395743689772408940594821569049583631303546486907434000936149799687058354987886864027908080997307641804218292236328125) (4545956014318951135999555619183887005843073172794444396350739504858756743517755847061465216456621540880077048351868169287668942276572019018000118310714365305667) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1911418507827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-287604747725 : Int) * (-287604747725 : Int) * (3653520712063595260261929 : Int) = (82716490913960892675625 : Int) * 1911418507827 * 1911418507827 := rfl
  have hBridge37 : (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogY) = N3.frac (82716490913960892675625) (3653520712063595260261929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G015082F04LogY ^ 2) = (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogY) := pow_two q11EdgeS003G015082F04LogY
  have hBridge39 : (q11EdgeS003G015082F04LogY ^ 2) = N3.frac (82716490913960892675625) (3653520712063595260261929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3653520712063595260261929 - (82716490913960892675625 : Int) * 1) * (3653520712063595260261929 : Int) = (3570804221149634367586304 : Int) * 1 * 3653520712063595260261929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G015082F04LogY ^ 2)) = N3.frac (3570804221149634367586304) (3653520712063595260261929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4545956014318951135999555619183887005843073172794444396350739504858756743517755847061465216456621540880077048351868169287668942276572019018000118310714365305667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3653520712063595260261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4443034597146721326275439774645651453336423159907253625722249292731727194660825312799000038788519476422154676505263787791855553233808106208496606290260673953792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3570804221149634367586304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (92118883011080441031686998885850395743689772408940594821569049583631303546486907434000936149799687058354987886864027908080997307641804218292236328125 : Int) * 3653520712063595260261929 * (4443034597146721326275439774645651453336423159907253625722249292731727194660825312799000038788519476422154676505263787791855553233808106208496606290260673953792 : Int) = (92118883011080441031686998885850395743689772408940594821569049583631303546486907434000936149799687058354987886864027908080997307641804218292236328125 : Int) * 4545956014318951135999555619183887005843073172794444396350739504858756743517755847061465216456621540880077048351868169287668942276572019018000118310714365305667 * (3570804221149634367586304 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G015082F04LogY) * q11EdgeS003G015082F04LogP6) / ((1 : Rat) - (q11EdgeS003G015082F04LogY ^ 2))) = N3.frac (92118883011080441031686998885850395743689772408940594821569049583631303546486907434000936149799687058354987886864027908080997307641804218292236328125) (4443034597146721326275439774645651453336423159907253625722249292731727194660825312799000038788519476422154676505263787791855553233808106208496606290260673953792) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4443034597146721326275439774645651453336423159907253625722249292731727194660825312799000038788519476422154676505263787791855553233808106208496606290260673953792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2221517298573360663137719887322825726668211579953626812861124646365863597330412656399500019394259738211077338252631893895927776616904053104248303145130336976896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (92118883011080441031686998885850395743689772408940594821569049583631303546486907434000936149799687058354987886864027908080997307641804218292236328125 : Int) * (2221517298573360663137719887322825726668211579953626812861124646365863597330412656399500019394259738211077338252631893895927776616904053104248303145130336976896 : Int) = (92118883011080441031686998885850395743689772408940594821569049583631303546486907434000936149799687058354987886864027908080997307641804218292236328125 : Int) * 1 * 4443034597146721326275439774645651453336423159907253625722249292731727194660825312799000038788519476422154676505263787791855553233808106208496606290260673953792 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G015082F04LogY) * q11EdgeS003G015082F04LogP6) / ((1 : Rat) - (q11EdgeS003G015082F04LogY ^ 2)))) = N3.frac (92118883011080441031686998885850395743689772408940594821569049583631303546486907434000936149799687058354987886864027908080997307641804218292236328125) (2221517298573360663137719887322825726668211579953626812861124646365863597330412656399500019394259738211077338252631893895927776616904053104248303145130336976896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G015082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G015082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G015082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G015082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((202976720013 : Int) * 1099511627776 - (811906880051 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G015082F04LogUp - q11EdgeS003G015082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (811906880051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (811906880051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (811906880051 : Int) = (1 : Int) * 1099511627776 * (811906880051 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G015082F04LogUp - q11EdgeS003G015082F04LogDown) / q11EdgeS003G015082F04LogDown) = N3.frac (1) (811906880051) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (95808574985427991795778534261740549891275903154548782871026621350488179920447162745153526464457799275141084840209460211681126571252158671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2221517298573360663137719887322825726668211579953626812861124646365863597330412656399500019394259738211077338252631893895927776616904053104248303145130336976896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (171056831990148771061604431323857580953452291656429264590306597770171496994441774542761501493357999842252955045452655829986438799501612089027119342175035947220992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-29052583329539025920721336422419239926348168323583493918614570329262140443990364488709728554043435061014380848338240549322732175842216600 : Int) * 2221517298573360663137719887322825726668211579953626812861124646365863597330412656399500019394259738211077338252631893895927776616904053104248303145130336976896 - (92118883011080441031686998885850395743689772408940594821569049583631303546486907434000936149799687058354987886864027908080997307641804218292236328125 : Int) * 95808574985427991795778534261740549891275903154548782871026621350488179920447162745153526464457799275141084840209460211681126571252158671) * (171056831990148771061604431323857580953452291656429264590306597770171496994441774542761501493357999842252955045452655829986438799501612089027119342175035947220992 : Int) = (-51870543601302880329455258871350618600711039757404491857990046785651391057715173675250748222309677120196639433972396864981511108995058972762952194029945777988825 : Int) * 95808574985427991795778534261740549891275903154548782871026621350488179920447162745153526464457799275141084840209460211681126571252158671 * 2221517298573360663137719887322825726668211579953626812861124646365863597330412656399500019394259738211077338252631893895927776616904053104248303145130336976896 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082F04LogY) * q11EdgeS003G015082F04LogP6) / ((1 : Rat) - (q11EdgeS003G015082F04LogY ^ 2))))) = N3.frac (-51870543601302880329455258871350618600711039757404491857990046785651391057715173675250748222309677120196639433972396864981511108995058972762952194029945777988825) (171056831990148771061604431323857580953452291656429264590306597770171496994441774542761501493357999842252955045452655829986438799501612089027119342175035947220992) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G015082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (171056831990148771061604431323857580953452291656429264590306597770171496994441774542761501493357999842252955045452655829986438799501612089027119342175035947220992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (81566253657411942988207069074562826611257692173208839697984026799283741471501242896443129297904014512182691118933036723130435371161275906098899527633207296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-51870543601302880329455258871350618600711039757404491857990046785651391057715173675250748222309677120196639433972396864981511108995058972762952194029945777988825 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 171056831990148771061604431323857580953452291656429264590306597770171496994441774542761501493357999842252955045452655829986438799501612089027119342175035947220992) * (81566253657411942988207069074562826611257692173208839697984026799283741471501242896443129297904014512182691118933036723130435371161275906098899527633207296000000000000000000000 : Int) = (314490709903537938414163052207077507187321912863672335538349755670279748084369193717029336293713806492993813103054377092010458874218321084986006421454491693806957081343601360467 : Int) * 171056831990148771061604431323857580953452291656429264590306597770171496994441774542761501493357999842252955045452655829986438799501612089027119342175035947220992 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082F04LogY) * q11EdgeS003G015082F04LogP6) / ((1 : Rat) - (q11EdgeS003G015082F04LogY ^ 2))))) + ((q11EdgeS003G015082F04LogK : Rat) * L2.lo)) = N3.frac (314490709903537938414163052207077507187321912863672335538349755670279748084369193717029336293713806492993813103054377092010458874218321084986006421454491693806957081343601360467) (81566253657411942988207069074562826611257692173208839697984026799283741471501242896443129297904014512182691118933036723130435371161275906098899527633207296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (95808574985427991795778534261740549891275903154548782871026621350488179920447162745153526464457799275141084840209460211681126571252158671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2221517298573360663137719887322825726668211579953626812861124646365863597330412656399500019394259738211077338252631893895927776616904053104248303145130336976896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (57018943996716257020534810441285860317817430552143088196768865923390498998147258180920500497785999947417651681817551943328812933167204029675706447391678649073664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-29052583329539025920721336422419239926348168323583493918614570329262140443990364488709728554043435061014380848338240549322732175842216600 : Int) * 2221517298573360663137719887322825726668211579953626812861124646365863597330412656399500019394259738211077338252631893895927776616904053104248303145130336976896 + (92118883011080441031686998885850395743689772408940594821569049583631303546486907434000936149799687058354987886864027908080997307641804218292236328125 : Int) * 95808574985427991795778534261740549891275903154548782871026621350488179920447162745153526464457799275141084840209460211681126571252158671) * (57018943996716257020534810441285860317817430552143088196768865923390498998147258180920500497785999947417651681817551943328812933167204029675706447391678649073664 : Int) = (-17290181195705524115249623650823606924096692937625422302337731727709919140611984309697254825824510984375829208995242910134816937050195129128704781470980461152525 : Int) * 95808574985427991795778534261740549891275903154548782871026621350488179920447162745153526464457799275141084840209460211681126571252158671 * 2221517298573360663137719887322825726668211579953626812861124646365863597330412656399500019394259738211077338252631893895927776616904053104248303145130336976896 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082F04LogY) * q11EdgeS003G015082F04LogP6) / ((1 : Rat) - (q11EdgeS003G015082F04LogY ^ 2))))) = N3.frac (-17290181195705524115249623650823606924096692937625422302337731727709919140611984309697254825824510984375829208995242910134816937050195129128704781470980461152525) (57018943996716257020534810441285860317817430552143088196768865923390498998147258180920500497785999947417651681817551943328812933167204029675706447391678649073664) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (57018943996716257020534810441285860317817430552143088196768865923390498998147258180920500497785999947417651681817551943328812933167204029675706447391678649073664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (811906880051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (57018943996716257020534810441285860317817430552143088196768865923390498998147258180920500497785999947417651681817551943328812933167204029675706447391678649073664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-17290181195705524115249623650823606924096692937625422302337731727709919140611984309697254825824510984375829208995242910134816937050195129128704781470980461152525 : Int) * 811906880051 + (1 : Int) * 57018943996716257020534810441285860317817430552143088196768865923390498998147258180920500497785999947417651681817551943328812933167204029675706447391678649073664) * (57018943996716257020534810441285860317817430552143088196768865923390498998147258180920500497785999947417651681817551943328812933167204029675706447391678649073664 : Int) = (-17290181195635295687091539059663999437715809111992127563605076750674371095872447740286202547094027958683854082935063545411674790080768581791494817053043765922061 : Int) * 57018943996716257020534810441285860317817430552143088196768865923390498998147258180920500497785999947417651681817551943328812933167204029675706447391678649073664 * 811906880051 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082F04LogY) * q11EdgeS003G015082F04LogP6) / ((1 : Rat) - (q11EdgeS003G015082F04LogY ^ 2))))) + ((q11EdgeS003G015082F04LogUp - q11EdgeS003G015082F04LogDown) / q11EdgeS003G015082F04LogDown)) = N3.frac (-17290181195635295687091539059663999437715809111992127563605076750674371095872447740286202547094027958683854082935063545411674790080768581791494817053043765922061) (57018943996716257020534810441285860317817430552143088196768865923390498998147258180920500497785999947417651681817551943328812933167204029675706447391678649073664) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G015082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (57018943996716257020534810441285860317817430552143088196768865923390498998147258180920500497785999947417651681817551943328812933167204029675706447391678649073664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (27188751219137314329402356358187608870419230724402946565994675599761247157167080965481043099301338170727563706311012241043478457053758635366299842544402432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-17290181195635295687091539059663999437715809111992127563605076750674371095872447740286202547094027958683854082935063545411674790080768581791494817053043765922061 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 57018943996716257020534810441285860317817430552143088196768865923390498998147258180920500497785999947417651681817551943328812933167204029675706447391678649073664) * (27188751219137314329402356358187608870419230724402946565994675599761247157167080965481043099301338170727563706311012241043478457053758635366299842544402432000000000000000000000 : Int) = (104830236636800986590440409333940588834578158571759449715903090967656035043759456218571452495261627929337280167074846785078672141712533579252395584493311932469598829445353586831 : Int) * 57018943996716257020534810441285860317817430552143088196768865923390498998147258180920500497785999947417651681817551943328812933167204029675706447391678649073664 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082F04LogY) * q11EdgeS003G015082F04LogP6) / ((1 : Rat) - (q11EdgeS003G015082F04LogY ^ 2))))) + ((q11EdgeS003G015082F04LogUp - q11EdgeS003G015082F04LogDown) / q11EdgeS003G015082F04LogDown)) + ((q11EdgeS003G015082F04LogK : Rat) * L2.hi)) = N3.frac (104830236636800986590440409333940588834578158571759449715903090967656035043759456218571452495261627929337280167074846785078672141712533579252395584493311932469598829445353586831) (27188751219137314329402356358187608870419230724402946565994675599761247157167080965481043099301338170727563706311012241043478457053758635366299842544402432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (81566253657411942988207069074562826611257692173208839697984026799283741471501242896443129297904014512182691118933036723130435371161275906098899527633207296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4239329095814 : Int) * 81566253657411942988207069074562826611257692173208839697984026799283741471501242896443129297904014512182691118933036723130435371161275906098899527633207296000000000000000000000 ≤ (314490709903537938414163052207077507187321912863672335538349755670279748084369193717029336293713806492993813103054377092010458874218321084986006421454491693806957081343601360467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57259819606866180010789870089525928848628153023899960218883566321692068604155716290063726104523155628797285996338919599195377581955052093300458171850899877473173009119305531392 rfl
  have hInt115 : (314490709903537938414163052207077507187321912863672335538349755670279748084369193717029336293713806492993813103054377092010458874218321084986006421454491693806957081343601360467 : Int) * 1099511627776 < ((4239329095814 : Int)+1) * 81566253657411942988207069074562826611257692173208839697984026799283741471501242896443129297904014512182691118933036723130435371161275906098899527633207296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24306434050545762977417198985036897762629539149308879479100460477591672867345526606379403193380858883385405122594117123935057789206223812798441355782307418526826990880694468607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082F04LogY) * q11EdgeS003G015082F04LogP6) / ((1 : Rat) - (q11EdgeS003G015082F04LogY ^ 2))))) + ((q11EdgeS003G015082F04LogK : Rat) * L2.lo))) = N3.frac (4239329095814) 1099511627776 := root129_rdn_cert (4239329095814 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (27188751219137314329402356358187608870419230724402946565994675599761247157167080965481043099301338170727563706311012241043478457053758635366299842544402432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4239329095908 : Int)-1) * 27188751219137314329402356358187608870419230724402946565994675599761247157167080965481043099301338170727563706311012241043478457053758635366299842544402432000000000000000000000 < (104830236636800986590440409333940588834578158571759449715903090967656035043759456218571452495261627929337280167074846785078672141712533579252395584493311932469598829445353586831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6589678864515339897851824258471022582299713457589883205689162386163812739084256921326280911545361940816435106791749134830021421250982984078330500840750773164921496432967417855 rfl
  have hInt119 : (104830236636800986590440409333940588834578158571759449715903090967656035043759456218571452495261627929337280167074846785078672141712533579252395584493311932469598829445353586831 : Int) * 1099511627776 ≤ (4239329095908 : Int) * 27188751219137314329402356358187608870419230724402946565994675599761247157167080965481043099301338170727563706311012241043478457053758635366299842544402432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20599072354621974431550532099716586288119517266813063360305513213597434418082824044154762187755976229911128599519263106213457035802775651287969341703651658835078503567032582144 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082F04LogY) * q11EdgeS003G015082F04LogP6) / ((1 : Rat) - (q11EdgeS003G015082F04LogY ^ 2))))) + ((q11EdgeS003G015082F04LogUp - q11EdgeS003G015082F04LogDown) / q11EdgeS003G015082F04LogDown)) + ((q11EdgeS003G015082F04LogK : Rat) * L2.hi))) = N3.frac (4239329095908) 1099511627776 := root129_rup_cert (4239329095908 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G015082F04LogPositive.lo = N3.frac (2119664547907) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G015082F04LogPositive.hi = N3.frac (1059832273977) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4239329095814 : Int) * 549755813888 = (2119664547907 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082F04LogY) * q11EdgeS003G015082F04LogP6) / ((1 : Rat) - (q11EdgeS003G015082F04LogY ^ 2))))) + ((q11EdgeS003G015082F04LogK : Rat) * L2.lo))) = q11EdgeS003G015082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4239329095908 : Int) * 274877906944 = (1059832273977 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G015082F04LogY * q11EdgeS003G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082F04LogY) * q11EdgeS003G015082F04LogP6) / ((1 : Rat) - (q11EdgeS003G015082F04LogY ^ 2))))) + ((q11EdgeS003G015082F04LogUp - q11EdgeS003G015082F04LogDown) / q11EdgeS003G015082F04LogDown)) + ((q11EdgeS003G015082F04LogK : Rat) * L2.hi))) = q11EdgeS003G015082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G015082F04LogValue : QI := ⟨((2119664547907 : Rat) / 549755813888), ((1059832273977 : Rat) / 274877906944)⟩
theorem q11EdgeS003G015082F04LogValue_exact : logI q11EdgeS003G015082F04LogArgument = q11EdgeS003G015082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G015082F04LogArgument q11EdgeS003G015082F04LogK q11EdgeS003G015082F04LogPositive q11EdgeS003G015082F04LogValue q11EdgeS003G015082F04LogK_exact q11EdgeS003G015082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F04LogArgument = N3.frac (1216784139744934339686444984699274643999433161) (25747031906735761170500941393434354025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25747031906735761170500941393434354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25747031906735761170500941393434354024999999 rfl
  have hInt7 : (0 : Int) * 25747031906735761170500941393434354025000000 < (1216784139744934339686444984699274643999433161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1216784139744934339686444984699274643999433160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G015082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082F04LogPositive.lo = N3.frac (2119664547907) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G015082F04LogPositive.hi = N3.frac (1059832273977) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G015082F04LogValue.lo = N3.frac (2119664547907) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G015082F04LogValue.hi = N3.frac (1059832273977) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2119664547907 : Int) * 549755813888 = (2119664547907 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G015082F04LogPositive.lo = q11EdgeS003G015082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1059832273977 : Int) * 274877906944 = (1059832273977 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G015082F04LogPositive.hi = q11EdgeS003G015082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G015082F04AtanMagnitude : Rat := ((34854552107850752524381 : Rat) / 1394394888850000000000)
def q11EdgeS003G015082F04AtanReduced : Rat := ((1394394888850000000000 : Rat) / 34854552107850752524381)
def q11EdgeS003G015082F04AtanRatio : Rat := ((1394394888850000000000 : Rat) / 34854552107850752524381)
def q11EdgeS003G015082F04AtanDown : Rat := ((43987178181 : Rat) / 1099511627776)
def q11EdgeS003G015082F04AtanUp : Rat := ((21993589091 : Rat) / 549755813888)
def q11EdgeS003G015082F04AtanIndex : Nat := 0
theorem q11EdgeS003G015082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G015082F04AtanArgument = q11EdgeS003G015082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G015082F04AtanArgument = N3.frac (34854552107850752524381) (1394394888850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt5 : (0 : Int) * 1394394888850000000000 ≤ (34854552107850752524381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34854552107850752524381 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G015082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G015082F04AtanMagnitude = N3.frac (34854552107850752524381) (1394394888850000000000) := rfl
  have hInt8 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34854552107850752524381 : Int) * 1394394888850000000000 = (34854552107850752524381 : Int) * 1394394888850000000000 := rfl
  have hBridge11 : q11EdgeS003G015082F04AtanArgument = q11EdgeS003G015082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G015082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G015082F04AtanMagnitude = q11EdgeS003G015082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G015082F04AtanMagnitude = N3.frac (34854552107850752524381) (1394394888850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt5 : (1 : Int) * 1394394888850000000000 < (34854552107850752524381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33460157219000752524380 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G015082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34854552107850752524381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34854552107850752524381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1394394888850000000000 * (34854552107850752524381 : Int) = (1394394888850000000000 : Int) * 1 * (34854552107850752524381 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G015082F04AtanMagnitude) = N3.frac (1394394888850000000000) (34854552107850752524381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G015082F04AtanReduced = N3.frac (1394394888850000000000) (34854552107850752524381) := rfl
  have hInt14 : (34854552107850752524381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34854552107850752524381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1394394888850000000000 : Int) * 34854552107850752524381 = (1394394888850000000000 : Int) * 34854552107850752524381 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G015082F04AtanMagnitude) = q11EdgeS003G015082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G015082F04AtanIndex_exact : atIdx q11EdgeS003G015082F04AtanReduced = q11EdgeS003G015082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G015082F04AtanReduced = N3.frac (1394394888850000000000) (34854552107850752524381) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34854552107850752524381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34854552107850752524380 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1394394888850000000000 : Int) * 8 < (1 : Int) * 34854552107850752524381 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23699392997050752524380 rfl
  have hBridge13 : q11EdgeS003G015082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G015082F04AtanIndex]
theorem q11EdgeS003G015082F04AtanRatio_exact : (q11EdgeS003G015082F04AtanReduced - (q11EdgeS003G015082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G015082F04AtanReduced * ((q11EdgeS003G015082F04AtanIndex : Rat) / 4)) = q11EdgeS003G015082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G015082F04AtanReduced = N3.frac (1394394888850000000000) (34854552107850752524381) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G015082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G015082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G015082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G015082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34854552107850752524381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34854552107850752524381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1394394888850000000000 : Int) * 1 - (0 : Int) * 34854552107850752524381) * (34854552107850752524381 : Int) = (1394394888850000000000 : Int) * 34854552107850752524381 * 1 := rfl
  have hBridge16 : (q11EdgeS003G015082F04AtanReduced - ((q11EdgeS003G015082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1394394888850000000000) (34854552107850752524381) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34854552107850752524381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1394394888850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34854552107850752524381 * 1 := rfl
  have hBridge22 : (q11EdgeS003G015082F04AtanReduced * ((q11EdgeS003G015082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G015082F04AtanReduced * ((q11EdgeS003G015082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34854552107850752524381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34854552107850752524381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1394394888850000000000 : Int) * 1 * (34854552107850752524381 : Int) = (1394394888850000000000 : Int) * 34854552107850752524381 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G015082F04AtanReduced - ((q11EdgeS003G015082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082F04AtanReduced * ((q11EdgeS003G015082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1394394888850000000000) (34854552107850752524381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G015082F04AtanRatio = N3.frac (1394394888850000000000) (34854552107850752524381) := rfl
  have hInt35 : (34854552107850752524381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34854552107850752524381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1394394888850000000000 : Int) * 34854552107850752524381 = (1394394888850000000000 : Int) * 34854552107850752524381 := rfl
  have hBridge38 : ((q11EdgeS003G015082F04AtanReduced - ((q11EdgeS003G015082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082F04AtanReduced * ((q11EdgeS003G015082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G015082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G015082F04AtanDown_exact : rdn q11EdgeS003G015082F04AtanRatio = q11EdgeS003G015082F04AtanDown := by
  have hBridge1 : q11EdgeS003G015082F04AtanRatio = N3.frac (1394394888850000000000) (34854552107850752524381) := rfl
  have hInt2 : 0 < (34854552107850752524381 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (43987178181 : Int) * 34854552107850752524381 ≤ (1394394888850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15017912452717406269039 rfl
  have hInt4 : (1394394888850000000000 : Int) * 1099511627776 < ((43987178181 : Int)+1) * 34854552107850752524381 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19836639655133346255341 rfl
  have hBridge5 : (rdn q11EdgeS003G015082F04AtanRatio) = N3.frac (43987178181) 1099511627776 := root129_rdn_cert (43987178181 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082F04AtanDown = N3.frac (43987178181) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43987178181 : Int) * 1099511627776 = (43987178181 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G015082F04AtanRatio) = q11EdgeS003G015082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G015082F04AtanUp_exact : rup q11EdgeS003G015082F04AtanRatio = q11EdgeS003G015082F04AtanUp := by
  have hBridge1 : q11EdgeS003G015082F04AtanRatio = N3.frac (1394394888850000000000) (34854552107850752524381) := rfl
  have hInt2 : 0 < (34854552107850752524381 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((43987178182 : Int)-1) * 34854552107850752524381 < (1394394888850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15017912452717406269038 rfl
  have hInt4 : (1394394888850000000000 : Int) * 1099511627776 ≤ (43987178182 : Int) * 34854552107850752524381 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19836639655133346255342 rfl
  have hBridge5 : (rup q11EdgeS003G015082F04AtanRatio) = N3.frac (43987178182) 1099511627776 := root129_rup_cert (43987178182 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082F04AtanUp = N3.frac (21993589091) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43987178182 : Int) * 549755813888 = (21993589091 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G015082F04AtanRatio) = q11EdgeS003G015082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G015082F04AtanH0 : Rat := ((993636327954991404929953201141641345365158183058875641084983434173573553044735790497785554716631659898162660667552129616757 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G015082F04AtanH1 : Rat := ((821566208669538746770424039304865331340547785058358134448969970633293682718317682680990437919434569 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G015082F04AtanH2 : Rat := ((135891887331687568641312259864908406411008649763194379165818542428347639877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G015082F04AtanH3 : Rat := ((16056531775317817653245129969732376132049639639575 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G015082F04AtanH4 : Rat := ((13280770169161977539549087 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G015082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082F04AtanP1 : Rat := ((1934871844327042468761 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G015082F04AtanP2 : Rat := ((3743729053969530865302773706941289660875121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G015082F04AtanP3 : Rat := ((7243635939314760097345771761725816394734578915770928043564595081 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G015082F04AtanP4 : Rat := ((14015507229535598546368437235095972870485177841043421395190643402407252297863556764641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G015082F04AtanP5 : Rat := ((27118210322390540908340583300606543189344893144300175911974545496843349323111761899423493398244454471879801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G015082F04AtanP6 : Rat := ((52470261621332426827693015604738056317670528223448563980526243872437927465423970859540866094686951850384968441084280571489396561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G015082F04AtanH6_exact : hsum (-q11EdgeS003G015082F04AtanDown ^ 2) 6 0 = q11EdgeS003G015082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G015082F04AtanDown = N3.frac (43987178181) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43987178181 : Int) * (43987178181 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1934871844327042468761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanDown) = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F04AtanDown ^ 2) = (q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanDown) := pow_two q11EdgeS003G015082F04AtanDown
  have hBridge8 : (q11EdgeS003G015082F04AtanDown ^ 2) = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F04AtanDown ^ 2)) = N3.frac (-1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G015082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G015082F04AtanH5_exact : hsum (-q11EdgeS003G015082F04AtanDown ^ 2) 5 1 = q11EdgeS003G015082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G015082F04AtanDown = N3.frac (43987178181) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43987178181 : Int) * (43987178181 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1934871844327042468761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanDown) = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F04AtanDown ^ 2) = (q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanDown) := pow_two q11EdgeS003G015082F04AtanDown
  have hBridge8 : (q11EdgeS003G015082F04AtanDown ^ 2) = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F04AtanDown ^ 2)) = N3.frac (-1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1934871844327042468761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F04AtanDown ^ 2)) * q11EdgeS003G015082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082F04AtanDown ^ 2)) * q11EdgeS003G015082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082F04AtanDown ^ 2)) * q11EdgeS003G015082F04AtanH6)) = q11EdgeS003G015082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F04AtanDown ^ 2) 5 0 q11EdgeS003G015082F04AtanH6 q11EdgeS003G015082F04AtanH5 q11EdgeS003G015082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b9ead965cf8b090e : q11EdgeS003G015082F04AtanH4 = N3.frac (13280770169161977539549087) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G015082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F04AtanH4_exact : hsum (-q11EdgeS003G015082F04AtanDown ^ 2) 4 2 = q11EdgeS003G015082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G015082F04AtanDown = N3.frac (43987178181) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43987178181 : Int) * (43987178181 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1934871844327042468761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanDown) = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F04AtanDown ^ 2) = (q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanDown) := pow_two q11EdgeS003G015082F04AtanDown
  have hBridge8 : (q11EdgeS003G015082F04AtanDown ^ 2) = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F04AtanDown ^ 2)) = N3.frac (-1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F04AtanH4 = N3.frac (13280770169161977539549087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b9ead965cf8b090e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1934871844327042468761 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1934871844327042468761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F04AtanDown ^ 2)) * q11EdgeS003G015082F04AtanH5) = N3.frac (-1934871844327042468761) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1934871844327042468761 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13280770169161977539549087 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082F04AtanDown ^ 2)) * q11EdgeS003G015082F04AtanH5)) = N3.frac (13280770169161977539549087) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13280770169161977539549087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13280770169161977539549087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082F04AtanDown ^ 2)) * q11EdgeS003G015082F04AtanH5)) = q11EdgeS003G015082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F04AtanDown ^ 2) 4 1 q11EdgeS003G015082F04AtanH5 q11EdgeS003G015082F04AtanH4 q11EdgeS003G015082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8e78b1cbd6c569a4 : q11EdgeS003G015082F04AtanH3 = N3.frac (16056531775317817653245129969732376132049639639575) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G015082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F04AtanH3_exact : hsum (-q11EdgeS003G015082F04AtanDown ^ 2) 3 3 = q11EdgeS003G015082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G015082F04AtanDown = N3.frac (43987178181) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43987178181 : Int) * (43987178181 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1934871844327042468761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanDown) = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F04AtanDown ^ 2) = (q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanDown) := pow_two q11EdgeS003G015082F04AtanDown
  have hBridge8 : (q11EdgeS003G015082F04AtanDown ^ 2) = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F04AtanDown ^ 2)) = N3.frac (-1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F04AtanH3 = N3.frac (16056531775317817653245129969732376132049639639575) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8e78b1cbd6c569a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F04AtanH4 = N3.frac (13280770169161977539549087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b9ead965cf8b090e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1934871844327042468761 : Int) * (13280770169161977539549087 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2855176474587778142200455735248154880802619023 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F04AtanDown ^ 2)) * q11EdgeS003G015082F04AtanH4) = N3.frac (-2855176474587778142200455735248154880802619023) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2855176474587778142200455735248154880802619023 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16056531775317817653245129969732376132049639639575 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082F04AtanDown ^ 2)) * q11EdgeS003G015082F04AtanH4)) = N3.frac (16056531775317817653245129969732376132049639639575) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16056531775317817653245129969732376132049639639575 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16056531775317817653245129969732376132049639639575 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082F04AtanDown ^ 2)) * q11EdgeS003G015082F04AtanH4)) = q11EdgeS003G015082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F04AtanDown ^ 2) 3 2 q11EdgeS003G015082F04AtanH4 q11EdgeS003G015082F04AtanH3 q11EdgeS003G015082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3c602bb8e71633e6 : q11EdgeS003G015082F04AtanH2 = N3.frac (135891887331687568641312259864908406411008649763194379165818542428347639877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G015082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F04AtanH2_exact : hsum (-q11EdgeS003G015082F04AtanDown ^ 2) 2 4 = q11EdgeS003G015082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G015082F04AtanDown = N3.frac (43987178181) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43987178181 : Int) * (43987178181 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1934871844327042468761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanDown) = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F04AtanDown ^ 2) = (q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanDown) := pow_two q11EdgeS003G015082F04AtanDown
  have hBridge8 : (q11EdgeS003G015082F04AtanDown ^ 2) = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F04AtanDown ^ 2)) = N3.frac (-1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F04AtanH2 = N3.frac (135891887331687568641312259864908406411008649763194379165818542428347639877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3c602bb8e71633e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F04AtanH3 = N3.frac (16056531775317817653245129969732376132049639639575) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8e78b1cbd6c569a4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1934871844327042468761 : Int) * (16056531775317817653245129969732376132049639639575 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-31067331249604947320329538459263861541522059245656121909027014236816575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F04AtanDown ^ 2)) * q11EdgeS003G015082F04AtanH3) = N3.frac (-31067331249604947320329538459263861541522059245656121909027014236816575) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-31067331249604947320329538459263861541522059245656121909027014236816575 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135891887331687568641312259864908406411008649763194379165818542428347639877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082F04AtanDown ^ 2)) * q11EdgeS003G015082F04AtanH3)) = N3.frac (135891887331687568641312259864908406411008649763194379165818542428347639877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135891887331687568641312259864908406411008649763194379165818542428347639877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135891887331687568641312259864908406411008649763194379165818542428347639877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082F04AtanDown ^ 2)) * q11EdgeS003G015082F04AtanH3)) = q11EdgeS003G015082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F04AtanDown ^ 2) 2 3 q11EdgeS003G015082F04AtanH3 q11EdgeS003G015082F04AtanH2 q11EdgeS003G015082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_af1b8adb91500cad : q11EdgeS003G015082F04AtanH1 = N3.frac (821566208669538746770424039304865331340547785058358134448969970633293682718317682680990437919434569) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G015082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F04AtanH1_exact : hsum (-q11EdgeS003G015082F04AtanDown ^ 2) 1 5 = q11EdgeS003G015082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G015082F04AtanDown = N3.frac (43987178181) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43987178181 : Int) * (43987178181 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1934871844327042468761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanDown) = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F04AtanDown ^ 2) = (q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanDown) := pow_two q11EdgeS003G015082F04AtanDown
  have hBridge8 : (q11EdgeS003G015082F04AtanDown ^ 2) = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F04AtanDown ^ 2)) = N3.frac (-1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F04AtanH1 = N3.frac (821566208669538746770424039304865331340547785058358134448969970633293682718317682680990437919434569) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_af1b8adb91500cad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F04AtanH2 = N3.frac (135891887331687568641312259864908406411008649763194379165818542428347639877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3c602bb8e71633e6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1934871844327042468761 : Int) * (135891887331687568641312259864908406411008649763194379165818542428347639877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-262933386670544983886439190137410927164485349651060660213682792753637235742976359283321850382397 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F04AtanDown ^ 2)) * q11EdgeS003G015082F04AtanH2) = N3.frac (-262933386670544983886439190137410927164485349651060660213682792753637235742976359283321850382397) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-262933386670544983886439190137410927164485349651060660213682792753637235742976359283321850382397 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821566208669538746770424039304865331340547785058358134448969970633293682718317682680990437919434569 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082F04AtanDown ^ 2)) * q11EdgeS003G015082F04AtanH2)) = N3.frac (821566208669538746770424039304865331340547785058358134448969970633293682718317682680990437919434569) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821566208669538746770424039304865331340547785058358134448969970633293682718317682680990437919434569 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821566208669538746770424039304865331340547785058358134448969970633293682718317682680990437919434569 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082F04AtanDown ^ 2)) * q11EdgeS003G015082F04AtanH2)) = q11EdgeS003G015082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F04AtanDown ^ 2) 1 4 q11EdgeS003G015082F04AtanH2 q11EdgeS003G015082F04AtanH1 q11EdgeS003G015082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_20c1379620966186 : q11EdgeS003G015082F04AtanH0 = N3.frac (993636327954991404929953201141641345365158183058875641084983434173573553044735790497785554716631659898162660667552129616757) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G015082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F04AtanH0_exact : hsum (-q11EdgeS003G015082F04AtanDown ^ 2) 0 6 = q11EdgeS003G015082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G015082F04AtanDown = N3.frac (43987178181) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43987178181 : Int) * (43987178181 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1934871844327042468761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanDown) = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F04AtanDown ^ 2) = (q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanDown) := pow_two q11EdgeS003G015082F04AtanDown
  have hBridge8 : (q11EdgeS003G015082F04AtanDown ^ 2) = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F04AtanDown ^ 2)) = N3.frac (-1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F04AtanH0 = N3.frac (993636327954991404929953201141641345365158183058875641084983434173573553044735790497785554716631659898162660667552129616757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_20c1379620966186
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F04AtanH1 = N3.frac (821566208669538746770424039304865331340547785058358134448969970633293682718317682680990437919434569) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_af1b8adb91500cad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1934871844327042468761 : Int) * (821566208669538746770424039304865331340547785058358134448969970633293682718317682680990437919434569 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-529875108468402087575680079518226251778547180375411354820418094575781431748069434627906296221405204660060541955655333003 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F04AtanDown ^ 2)) * q11EdgeS003G015082F04AtanH1) = N3.frac (-529875108468402087575680079518226251778547180375411354820418094575781431748069434627906296221405204660060541955655333003) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-529875108468402087575680079518226251778547180375411354820418094575781431748069434627906296221405204660060541955655333003 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993636327954991404929953201141641345365158183058875641084983434173573553044735790497785554716631659898162660667552129616757 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082F04AtanDown ^ 2)) * q11EdgeS003G015082F04AtanH1)) = N3.frac (993636327954991404929953201141641345365158183058875641084983434173573553044735790497785554716631659898162660667552129616757) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993636327954991404929953201141641345365158183058875641084983434173573553044735790497785554716631659898162660667552129616757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993636327954991404929953201141641345365158183058875641084983434173573553044735790497785554716631659898162660667552129616757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082F04AtanDown ^ 2)) * q11EdgeS003G015082F04AtanH1)) = q11EdgeS003G015082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F04AtanDown ^ 2) 0 5 q11EdgeS003G015082F04AtanH1 q11EdgeS003G015082F04AtanH0 q11EdgeS003G015082F04AtanH1_exact hBridge33
theorem q11EdgeS003G015082F04AtanP0_exact : (q11EdgeS003G015082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G015082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G015082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d1b9abfe9cd1b6f2 : q11EdgeS003G015082F04AtanP1 = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G015082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F04AtanP1_exact : (q11EdgeS003G015082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G015082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G015082F04AtanP1 = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d1b9abfe9cd1b6f2
  have hBridge2 : q11EdgeS003G015082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082F04AtanDown = N3.frac (43987178181) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43987178181 : Int) * (43987178181 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1934871844327042468761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanDown) = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F04AtanDown ^ 2) = (q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanDown) := pow_two q11EdgeS003G015082F04AtanDown
  have hBridge10 : (q11EdgeS003G015082F04AtanDown ^ 2) = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1934871844327042468761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1934871844327042468761 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F04AtanP0 * (q11EdgeS003G015082F04AtanDown ^ 2)) = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1934871844327042468761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1934871844327042468761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F04AtanP0 * (q11EdgeS003G015082F04AtanDown ^ 2)) = q11EdgeS003G015082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F04AtanDown ^ 2) 0 q11EdgeS003G015082F04AtanP0 q11EdgeS003G015082F04AtanP1 q11EdgeS003G015082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4c478f97f0bd7b39 : q11EdgeS003G015082F04AtanP2 = N3.frac (3743729053969530865302773706941289660875121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G015082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F04AtanP2_exact : (q11EdgeS003G015082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G015082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G015082F04AtanP2 = N3.frac (3743729053969530865302773706941289660875121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4c478f97f0bd7b39
  have hBridge2 : q11EdgeS003G015082F04AtanP1 = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d1b9abfe9cd1b6f2
  have hBridge3 : q11EdgeS003G015082F04AtanDown = N3.frac (43987178181) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43987178181 : Int) * (43987178181 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1934871844327042468761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanDown) = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F04AtanDown ^ 2) = (q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanDown) := pow_two q11EdgeS003G015082F04AtanDown
  have hBridge10 : (q11EdgeS003G015082F04AtanDown ^ 2) = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1934871844327042468761 : Int) * (1934871844327042468761 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3743729053969530865302773706941289660875121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F04AtanP1 * (q11EdgeS003G015082F04AtanDown ^ 2)) = N3.frac (3743729053969530865302773706941289660875121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3743729053969530865302773706941289660875121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3743729053969530865302773706941289660875121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F04AtanP1 * (q11EdgeS003G015082F04AtanDown ^ 2)) = q11EdgeS003G015082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F04AtanDown ^ 2) 1 q11EdgeS003G015082F04AtanP1 q11EdgeS003G015082F04AtanP2 q11EdgeS003G015082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_41d55bdabc048811 : q11EdgeS003G015082F04AtanP3 = N3.frac (7243635939314760097345771761725816394734578915770928043564595081) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G015082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F04AtanP3_exact : (q11EdgeS003G015082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G015082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G015082F04AtanP3 = N3.frac (7243635939314760097345771761725816394734578915770928043564595081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_41d55bdabc048811
  have hBridge2 : q11EdgeS003G015082F04AtanP2 = N3.frac (3743729053969530865302773706941289660875121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4c478f97f0bd7b39
  have hBridge3 : q11EdgeS003G015082F04AtanDown = N3.frac (43987178181) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43987178181 : Int) * (43987178181 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1934871844327042468761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanDown) = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F04AtanDown ^ 2) = (q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanDown) := pow_two q11EdgeS003G015082F04AtanDown
  have hBridge10 : (q11EdgeS003G015082F04AtanDown ^ 2) = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3743729053969530865302773706941289660875121 : Int) * (1934871844327042468761 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7243635939314760097345771761725816394734578915770928043564595081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F04AtanP2 * (q11EdgeS003G015082F04AtanDown ^ 2)) = N3.frac (7243635939314760097345771761725816394734578915770928043564595081) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7243635939314760097345771761725816394734578915770928043564595081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7243635939314760097345771761725816394734578915770928043564595081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F04AtanP2 * (q11EdgeS003G015082F04AtanDown ^ 2)) = q11EdgeS003G015082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F04AtanDown ^ 2) 2 q11EdgeS003G015082F04AtanP2 q11EdgeS003G015082F04AtanP3 q11EdgeS003G015082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9c876219635d3c4f : q11EdgeS003G015082F04AtanP4 = N3.frac (14015507229535598546368437235095972870485177841043421395190643402407252297863556764641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G015082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F04AtanP4_exact : (q11EdgeS003G015082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G015082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G015082F04AtanP4 = N3.frac (14015507229535598546368437235095972870485177841043421395190643402407252297863556764641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9c876219635d3c4f
  have hBridge2 : q11EdgeS003G015082F04AtanP3 = N3.frac (7243635939314760097345771761725816394734578915770928043564595081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_41d55bdabc048811
  have hBridge3 : q11EdgeS003G015082F04AtanDown = N3.frac (43987178181) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43987178181 : Int) * (43987178181 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1934871844327042468761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanDown) = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F04AtanDown ^ 2) = (q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanDown) := pow_two q11EdgeS003G015082F04AtanDown
  have hBridge10 : (q11EdgeS003G015082F04AtanDown ^ 2) = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7243635939314760097345771761725816394734578915770928043564595081 : Int) * (1934871844327042468761 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (14015507229535598546368437235095972870485177841043421395190643402407252297863556764641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F04AtanP3 * (q11EdgeS003G015082F04AtanDown ^ 2)) = N3.frac (14015507229535598546368437235095972870485177841043421395190643402407252297863556764641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14015507229535598546368437235095972870485177841043421395190643402407252297863556764641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (14015507229535598546368437235095972870485177841043421395190643402407252297863556764641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F04AtanP3 * (q11EdgeS003G015082F04AtanDown ^ 2)) = q11EdgeS003G015082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F04AtanDown ^ 2) 3 q11EdgeS003G015082F04AtanP3 q11EdgeS003G015082F04AtanP4 q11EdgeS003G015082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b0b084e85bb7cea5 : q11EdgeS003G015082F04AtanP5 = N3.frac (27118210322390540908340583300606543189344893144300175911974545496843349323111761899423493398244454471879801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G015082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F04AtanP5_exact : (q11EdgeS003G015082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G015082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G015082F04AtanP5 = N3.frac (27118210322390540908340583300606543189344893144300175911974545496843349323111761899423493398244454471879801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b0b084e85bb7cea5
  have hBridge2 : q11EdgeS003G015082F04AtanP4 = N3.frac (14015507229535598546368437235095972870485177841043421395190643402407252297863556764641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9c876219635d3c4f
  have hBridge3 : q11EdgeS003G015082F04AtanDown = N3.frac (43987178181) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43987178181 : Int) * (43987178181 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1934871844327042468761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanDown) = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F04AtanDown ^ 2) = (q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanDown) := pow_two q11EdgeS003G015082F04AtanDown
  have hBridge10 : (q11EdgeS003G015082F04AtanDown ^ 2) = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14015507229535598546368437235095972870485177841043421395190643402407252297863556764641 : Int) * (1934871844327042468761 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (27118210322390540908340583300606543189344893144300175911974545496843349323111761899423493398244454471879801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F04AtanP4 * (q11EdgeS003G015082F04AtanDown ^ 2)) = N3.frac (27118210322390540908340583300606543189344893144300175911974545496843349323111761899423493398244454471879801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27118210322390540908340583300606543189344893144300175911974545496843349323111761899423493398244454471879801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (27118210322390540908340583300606543189344893144300175911974545496843349323111761899423493398244454471879801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F04AtanP4 * (q11EdgeS003G015082F04AtanDown ^ 2)) = q11EdgeS003G015082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F04AtanDown ^ 2) 4 q11EdgeS003G015082F04AtanP4 q11EdgeS003G015082F04AtanP5 q11EdgeS003G015082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a19feebd791f4891 : q11EdgeS003G015082F04AtanP6 = N3.frac (52470261621332426827693015604738056317670528223448563980526243872437927465423970859540866094686951850384968441084280571489396561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G015082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F04AtanP6_exact : (q11EdgeS003G015082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G015082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G015082F04AtanP6 = N3.frac (52470261621332426827693015604738056317670528223448563980526243872437927465423970859540866094686951850384968441084280571489396561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a19feebd791f4891
  have hBridge2 : q11EdgeS003G015082F04AtanP5 = N3.frac (27118210322390540908340583300606543189344893144300175911974545496843349323111761899423493398244454471879801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b0b084e85bb7cea5
  have hBridge3 : q11EdgeS003G015082F04AtanDown = N3.frac (43987178181) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43987178181 : Int) * (43987178181 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1934871844327042468761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanDown) = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F04AtanDown ^ 2) = (q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanDown) := pow_two q11EdgeS003G015082F04AtanDown
  have hBridge10 : (q11EdgeS003G015082F04AtanDown ^ 2) = N3.frac (1934871844327042468761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27118210322390540908340583300606543189344893144300175911974545496843349323111761899423493398244454471879801 : Int) * (1934871844327042468761 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (52470261621332426827693015604738056317670528223448563980526243872437927465423970859540866094686951850384968441084280571489396561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F04AtanP5 * (q11EdgeS003G015082F04AtanDown ^ 2)) = N3.frac (52470261621332426827693015604738056317670528223448563980526243872437927465423970859540866094686951850384968441084280571489396561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52470261621332426827693015604738056317670528223448563980526243872437927465423970859540866094686951850384968441084280571489396561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (52470261621332426827693015604738056317670528223448563980526243872437927465423970859540866094686951850384968441084280571489396561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F04AtanP5 * (q11EdgeS003G015082F04AtanDown ^ 2)) = q11EdgeS003G015082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F04AtanDown ^ 2) 5 q11EdgeS003G015082F04AtanP5 q11EdgeS003G015082F04AtanP6 q11EdgeS003G015082F04AtanP5_exact hBridge19
def q11EdgeS003G015082F04AtanSeries : QI := ⟨((686904828329610893728992378458524290163469873797508901239849968345750908197124547103747953891932460234151505133800211948753383821842775567293731934699595533611 : Rat) / (5005 * 2 ^ 520)), ((686904828345235247000498354875340449615800163340396925273167572095061440677039140246502524539282192918509649033158703452177494371202251444520028014931817231061 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G015082F04AtanShifted : QI := ⟨((686904828329610893728992378458524290163469873797508901239849968345750908197124547103747953891932460234151505133800211948753383821842775567293731934699595533611 : Rat) / (5005 * 2 ^ 520)), ((686904828345235247000498354875340449615800163340396925273167572095061440677039140246502524539282192918509649033158703452177494371202251444520028014931817231061 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G015082F04AtanPositive : QI := ⟨((501595507446956259548248440054676938538424529929587609812797724958790904330296887161760739604738089367460355872423001887371079442677434611289368091007010314988961605348687423 : Rat) / (95462799072265625 * 2 ^ 520)), ((501595507447254270438396636411244329238021723138117920570709434037433818938583989234968855749483208539299911067337532481673781977269974972949672827241268512833559088582951361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G015082F04AtanValue : QI := ⟨((1683145092477 : Rat) / 1099511627776), ((1683145092479 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8e94268b983e1769 : q11EdgeS003G015082F04AtanSeries.lo = N3.frac (686904828329610893728992378458524290163469873797508901239849968345750908197124547103747953891932460234151505133800211948753383821842775567293731934699595533611) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e16e5156ca53bc63 : q11EdgeS003G015082F04AtanSeries.hi = N3.frac (686904828345235247000498354875340449615800163340396925273167572095061440677039140246502524539282192918509649033158703452177494371202251444520028014931817231061) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F04AtanSeries_exact : atser q11EdgeS003G015082F04AtanRatio = q11EdgeS003G015082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G015082F04AtanRatio q11EdgeS003G015082F04AtanDown q11EdgeS003G015082F04AtanUp q11EdgeS003G015082F04AtanH0 q11EdgeS003G015082F04AtanP6 q11EdgeS003G015082F04AtanSeries
    q11EdgeS003G015082F04AtanDown_exact q11EdgeS003G015082F04AtanUp_exact q11EdgeS003G015082F04AtanH0_exact q11EdgeS003G015082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F04AtanDown = N3.frac (43987178181) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G015082F04AtanUp = N3.frac (21993589091) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G015082F04AtanH0 = N3.frac (993636327954991404929953201141641345365158183058875641084983434173573553044735790497785554716631659898162660667552129616757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_20c1379620966186
  have hBridge7 : q11EdgeS003G015082F04AtanP6 = N3.frac (52470261621332426827693015604738056317670528223448563980526243872437927465423970859540866094686951850384968441084280571489396561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a19feebd791f4891
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (43987178181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43987178181 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G015082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (43987178181 : Int) * (993636327954991404929953201141641345365158183058875641084983434173573553044735790497785554716631659898162660667552129616757 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (43707258204870758276977373282608710477373771507460978437925770482426264359288048280693979881248401788086273269304655930558297402379017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanH0) = N3.frac (43707258204870758276977373282608710477373771507460978437925770482426264359288048280693979881248401788086273269304655930558297402379017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (43987178181 : Int) * (52470261621332426827693015604738056317670528223448563980526243872437927465423970859540866094686951850384968441084280571489396561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2308018747141235409502877262574826351076986263817221366099986503363586550283957922907175800758056568458651260262036050336300595080875635541 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanP6) = N3.frac (2308018747141235409502877262574826351076986263817221366099986503363586550283957922907175800758056568458651260262036050336300595080875635541) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2308018747141235409502877262574826351076986263817221366099986503363586550283957922907175800758056568458651260262036050336300595080875635541 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2308018747141235409502877262574826351076986263817221366099986503363586550283957922907175800758056568458651260262036050336300595080875635541 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanP6) / (13 : Rat)) = N3.frac (2308018747141235409502877262574826351076986263817221366099986503363586550283957922907175800758056568458651260262036050336300595080875635541) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((43707258204870758276977373282608710477373771507460978437925770482426264359288048280693979881248401788086273269304655930558297402379017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2308018747141235409502877262574826351076986263817221366099986503363586550283957922907175800758056568458651260262036050336300595080875635541 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (686904828329610893728992378458524290163469873797508901239849968345750908197124547103747953891932460234151505133800211948753383821842775567293731934699595533611 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanH0) - ((q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanP6) / (13 : Rat))) = N3.frac (686904828329610893728992378458524290163469873797508901239849968345750908197124547103747953891932460234151505133800211948753383821842775567293731934699595533611) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((43707258204870758276977373282608710477373771507460978437925770482426264359288048280693979881248401788086273269304655930558297402379017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2308018747141235409502877262574826351076986263817221366099986503363586550283957922907175800758056568458651260262036050336300595080875635541 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (686904828329610895506166813757275555480685365980125191569129391485011360094114154693709597610580060872676871717503769661914854223610534326245190146973834900181 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanH0) + ((q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanP6) / (13 : Rat))) = N3.frac (686904828329610895506166813757275555480685365980125191569129391485011360094114154693709597610580060872676871717503769661914854223610534326245190146973834900181) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((21993589091 : Int) * 1099511627776 - (43987178181 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G015082F04AtanUp - q11EdgeS003G015082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((686904828329610895506166813757275555480685365980125191569129391485011360094114154693709597610580060872676871717503769661914854223610534326245190146973834900181 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (686904828345235247000498354875340449615800163340396925273167572095061440677039140246502524539282192918509649033158703452177494371202251444520028014931817231061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanH0) + ((q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G015082F04AtanUp - q11EdgeS003G015082F04AtanDown)) = N3.frac (686904828345235247000498354875340449615800163340396925273167572095061440677039140246502524539282192918509649033158703452177494371202251444520028014931817231061) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G015082F04AtanSeries.lo = N3.frac (686904828329610893728992378458524290163469873797508901239849968345750908197124547103747953891932460234151505133800211948753383821842775567293731934699595533611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e94268b983e1769
  have hBridge52 : q11EdgeS003G015082F04AtanSeries.hi = N3.frac (686904828345235247000498354875340449615800163340396925273167572095061440677039140246502524539282192918509649033158703452177494371202251444520028014931817231061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e16e5156ca53bc63
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (686904828329610893728992378458524290163469873797508901239849968345750908197124547103747953891932460234151505133800211948753383821842775567293731934699595533611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (686904828329610893728992378458524290163469873797508901239849968345750908197124547103747953891932460234151505133800211948753383821842775567293731934699595533611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanH0) - ((q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanP6) / (13 : Rat))) = q11EdgeS003G015082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (686904828345235247000498354875340449615800163340396925273167572095061440677039140246502524539282192918509649033158703452177494371202251444520028014931817231061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (686904828345235247000498354875340449615800163340396925273167572095061440677039140246502524539282192918509649033158703452177494371202251444520028014931817231061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanH0) + ((q11EdgeS003G015082F04AtanDown * q11EdgeS003G015082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G015082F04AtanUp - q11EdgeS003G015082F04AtanDown)) = q11EdgeS003G015082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8897ac48b10237ea : q11EdgeS003G015082F04AtanShifted.lo = N3.frac (686904828329610893728992378458524290163469873797508901239849968345750908197124547103747953891932460234151505133800211948753383821842775567293731934699595533611) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_669e2162323ee873 : q11EdgeS003G015082F04AtanShifted.hi = N3.frac (686904828345235247000498354875340449615800163340396925273167572095061440677039140246502524539282192918509649033158703452177494371202251444520028014931817231061) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F04AtanShifted_exact : atanS q11EdgeS003G015082F04AtanReduced = q11EdgeS003G015082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G015082F04AtanReduced q11EdgeS003G015082F04AtanRatio q11EdgeS003G015082F04AtanIndex q11EdgeS003G015082F04AtanSeries q11EdgeS003G015082F04AtanShifted
    q11EdgeS003G015082F04AtanIndex_exact q11EdgeS003G015082F04AtanRatio_exact q11EdgeS003G015082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F04AtanSeries.lo = N3.frac (686904828329610893728992378458524290163469873797508901239849968345750908197124547103747953891932460234151505133800211948753383821842775567293731934699595533611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e94268b983e1769
  have hBridge5 : q11EdgeS003G015082F04AtanSeries.hi = N3.frac (686904828345235247000498354875340449615800163340396925273167572095061440677039140246502524539282192918509649033158703452177494371202251444520028014931817231061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e16e5156ca53bc63
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (686904828329610893728992378458524290163469873797508901239849968345750908197124547103747953891932460234151505133800211948753383821842775567293731934699595533611 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (686904828329610893728992378458524290163469873797508901239849968345750908197124547103747953891932460234151505133800211948753383821842775567293731934699595533611 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G015082F04AtanSeries.lo) = N3.frac (686904828329610893728992378458524290163469873797508901239849968345750908197124547103747953891932460234151505133800211948753383821842775567293731934699595533611) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (686904828345235247000498354875340449615800163340396925273167572095061440677039140246502524539282192918509649033158703452177494371202251444520028014931817231061 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (686904828345235247000498354875340449615800163340396925273167572095061440677039140246502524539282192918509649033158703452177494371202251444520028014931817231061 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G015082F04AtanSeries.hi) = N3.frac (686904828345235247000498354875340449615800163340396925273167572095061440677039140246502524539282192918509649033158703452177494371202251444520028014931817231061) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G015082F04AtanShifted.lo = N3.frac (686904828329610893728992378458524290163469873797508901239849968345750908197124547103747953891932460234151505133800211948753383821842775567293731934699595533611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8897ac48b10237ea
  have hBridge17 : q11EdgeS003G015082F04AtanShifted.hi = N3.frac (686904828345235247000498354875340449615800163340396925273167572095061440677039140246502524539282192918509649033158703452177494371202251444520028014931817231061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_669e2162323ee873
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (686904828329610893728992378458524290163469873797508901239849968345750908197124547103747953891932460234151505133800211948753383821842775567293731934699595533611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (686904828329610893728992378458524290163469873797508901239849968345750908197124547103747953891932460234151505133800211948753383821842775567293731934699595533611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G015082F04AtanSeries.lo) = q11EdgeS003G015082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (686904828345235247000498354875340449615800163340396925273167572095061440677039140246502524539282192918509649033158703452177494371202251444520028014931817231061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (686904828345235247000498354875340449615800163340396925273167572095061440677039140246502524539282192918509649033158703452177494371202251444520028014931817231061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G015082F04AtanSeries.hi) = q11EdgeS003G015082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G015082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d1d2873dce8dd36e : q11EdgeS003G015082F04AtanPositive.lo = N3.frac (501595507446956259548248440054676938538424529929587609812797724958790904330296887161760739604738089367460355872423001887371079442677434611289368091007010314988961605348687423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a2ef55cb79a54390 : q11EdgeS003G015082F04AtanPositive.hi = N3.frac (501595507447254270438396636411244329238021723138117920570709434037433818938583989234968855749483208539299911067337532481673781977269974972949672827241268512833559088582951361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F04AtanPositive_exact : atanP q11EdgeS003G015082F04AtanMagnitude = q11EdgeS003G015082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G015082F04AtanMagnitude q11EdgeS003G015082F04AtanReduced q11EdgeS003G015082F04AtanShifted q11EdgeS003G015082F04AtanPositive
    q11EdgeS003G015082F04AtanReduced_exact q11EdgeS003G015082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F04AtanMagnitude = N3.frac (34854552107850752524381) (1394394888850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt7 : (1 : Int) * 1394394888850000000000 < (34854552107850752524381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33460157219000752524380 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G015082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G015082F04AtanShifted.lo = N3.frac (686904828329610893728992378458524290163469873797508901239849968345750908197124547103747953891932460234151505133800211948753383821842775567293731934699595533611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8897ac48b10237ea
  have hBridge24 : q11EdgeS003G015082F04AtanShifted.hi = N3.frac (686904828345235247000498354875340449615800163340396925273167572095061440677039140246502524539282192918509649033158703452177494371202251444520028014931817231061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_669e2162323ee873
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (686904828345235247000498354875340449615800163340396925273167572095061440677039140246502524539282192918509649033158703452177494371202251444520028014931817231061 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (501595507446956259548248440054676938538424529929587609812797724958790904330296887161760739604738089367460355872423001887371079442677434611289368091007010314988961605348687423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082F04AtanShifted.hi) = N3.frac (501595507446956259548248440054676938538424529929587609812797724958790904330296887161760739604738089367460355872423001887371079442677434611289368091007010314988961605348687423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (686904828329610893728992378458524290163469873797508901239849968345750908197124547103747953891932460234151505133800211948753383821842775567293731934699595533611 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (501595507447254270438396636411244329238021723138117920570709434037433818938583989234968855749483208539299911067337532481673781977269974972949672827241268512833559088582951361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082F04AtanShifted.lo) = N3.frac (501595507447254270438396636411244329238021723138117920570709434037433818938583989234968855749483208539299911067337532481673781977269974972949672827241268512833559088582951361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G015082F04AtanPositive.lo = N3.frac (501595507446956259548248440054676938538424529929587609812797724958790904330296887161760739604738089367460355872423001887371079442677434611289368091007010314988961605348687423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1d2873dce8dd36e
  have hBridge46 : q11EdgeS003G015082F04AtanPositive.hi = N3.frac (501595507447254270438396636411244329238021723138117920570709434037433818938583989234968855749483208539299911067337532481673781977269974972949672827241268512833559088582951361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2ef55cb79a54390
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (501595507446956259548248440054676938538424529929587609812797724958790904330296887161760739604738089367460355872423001887371079442677434611289368091007010314988961605348687423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (501595507446956259548248440054676938538424529929587609812797724958790904330296887161760739604738089367460355872423001887371079442677434611289368091007010314988961605348687423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082F04AtanShifted.hi) = q11EdgeS003G015082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (501595507447254270438396636411244329238021723138117920570709434037433818938583989234968855749483208539299911067337532481673781977269974972949672827241268512833559088582951361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (501595507447254270438396636411244329238021723138117920570709434037433818938583989234968855749483208539299911067337532481673781977269974972949672827241268512833559088582951361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082F04AtanShifted.lo) = q11EdgeS003G015082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G015082F04AtanValue_exact : atanI q11EdgeS003G015082F04AtanArgument = q11EdgeS003G015082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G015082F04AtanArgument q11EdgeS003G015082F04AtanMagnitude q11EdgeS003G015082F04AtanPositive q11EdgeS003G015082F04AtanValue
    q11EdgeS003G015082F04AtanMagnitude_exact q11EdgeS003G015082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F04AtanArgument = N3.frac (34854552107850752524381) (1394394888850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt7 : (0 : Int) * 1394394888850000000000 ≤ (34854552107850752524381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34854552107850752524381 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G015082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082F04AtanPositive.lo = N3.frac (501595507446956259548248440054676938538424529929587609812797724958790904330296887161760739604738089367460355872423001887371079442677434611289368091007010314988961605348687423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1d2873dce8dd36e
  have hBridge10 : q11EdgeS003G015082F04AtanPositive.hi = N3.frac (501595507447254270438396636411244329238021723138117920570709434037433818938583989234968855749483208539299911067337532481673781977269974972949672827241268512833559088582951361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2ef55cb79a54390
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1683145092477 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (501595507446956259548248440054676938538424529929587609812797724958790904330296887161760739604738089367460355872423001887371079442677434611289368091007010314988961605348687423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 318041995659309997959638978976426935239869750032742827339382826839142072784893231101214193466666421713214017711211009934795814355302325901092026848028030968901416527748661248 rfl
  have hInt13 : (501595507446956259548248440054676938538424529929587609812797724958790904330296887161760739604738089367460355872423001887371079442677434611289368091007010314988961605348687423 : Int) * 1099511627776 < ((1683145092477 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9624404191093803228681309676015739897016118776167958087894639107280920235214691842601142775156584417589739369957753173226833024940801943546158763668506631098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS003G015082F04AtanPositive.lo) = N3.frac (1683145092477) 1099511627776 := root129_rdn_cert (1683145092477 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1683145092479 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (501595507447254270438396636411244329238021723138117920570709434037433818938583989234968855749483208539299911067337532481673781977269974972949672827241268512833559088582951361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 318042034730724294651202946279057592334918071290459561460933598899440099423705408880570466485257808246682751566759382312538168931160600557585400804317126847319828135344603135 rfl
  have hInt17 : (501595507447254270438396636411244329238021723138117920570709434037433818938583989234968855749483208539299911067337532481673781977269974972949672827241268512833559088582951361 : Int) * 1099511627776 ≤ (1683145092479 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9624365119679506537117342373385082801967797518451223966343867046982893596402514063244869756565197884121005514409380795484478449082527287052784807379410752680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS003G015082F04AtanPositive.hi) = N3.frac (1683145092479) 1099511627776 := root129_rup_cert (1683145092479 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G015082F04AtanValue.lo = N3.frac (1683145092477) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G015082F04AtanValue.hi = N3.frac (1683145092479) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1683145092477 : Int) * 1099511627776 = (1683145092477 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G015082F04AtanPositive.lo) = q11EdgeS003G015082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1683145092479 : Int) * 1099511627776 = (1683145092479 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G015082F04AtanPositive.hi) = q11EdgeS003G015082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G015082F04 : EV := ⟨⟨((933750412197 : Rat) / 137438953472), ((7470003297901 : Rat) / 1099511627776)⟩, ⟨((2119664547907 : Rat) / 1099511627776), ((1059832273977 : Rat) / 549755813888)⟩, ⟨((1683145092477 : Rat) / 1099511627776), ((1683145092479 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G015082F04AtU_exact : edge q11EdgeS003G015082F04U q11EdgeS003G015082Y = q11EdgeS003G015082F04 := by
  refine q11Edge082_exact q11EdgeS003G015082F04U q11EdgeS003G015082Y q11EdgeS003G015082F04LogArgument q11EdgeS003G015082F04AtanArgument q11EdgeS003G015082F04LogValue q11EdgeS003G015082F04AtanValue q11EdgeS003G015082F04
    q11EdgeS003G015082F04LogArgument_exact q11EdgeS003G015082F04AtanArgument_exact q11EdgeS003G015082F04LogValue_exact q11EdgeS003G015082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F04U = N3.frac (34854552107850752524381) (5074153319198756845000) := rfl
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
  have hInt18 : (0 : Int) * 5074153319198756845000 ≤ (34854552107850752524381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34854552107850752524381 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G015082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1014830663839751369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1014830663839751368 rfl
  have hInt22 : (0 : Int) * 1014830663839751369 ≤ (278878977770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 278878977770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G015082F04LogValue.lo = N3.frac (2119664547907) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G015082F04LogValue.hi = N3.frac (1059832273977) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2119664547907 : Int) * (1099511627776 : Int) = (2119664547907 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F04LogValue.lo) = N3.frac (2119664547907) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1059832273977 : Int) * (549755813888 : Int) = (1059832273977 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F04LogValue.hi) = N3.frac (1059832273977) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G015082F04AtanValue.lo = N3.frac (1683145092477) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G015082F04AtanValue.hi = N3.frac (1683145092479) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2119664547907 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1020152920131 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F04LogValue.lo) - (1 : Rat)) = N3.frac (1020152920131) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5579090575577218450721572126720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34854552107850752524381 : Int) * (1020152920131 : Int) * (5579090575577218450721572126720000 : Int) = (35556973112682046438073096923213911 : Int) * 5074153319198756845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F04LogValue.lo) - (1 : Rat))) = N3.frac (35556973112682046438073096923213911) (5579090575577218450721572126720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (278878977770000000 : Int) * (1683145092477 : Int) * (8717329024339403829252456448 : Int) = (3667138928348264665908515625 : Int) * 1014830663839751369 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G015082Y * q11EdgeS003G015082F04AtanValue.lo) = N3.frac (3667138928348264665908515625) (8717329024339403829252456448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5579090575577218450721572126720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5579090575577218450721572126720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((35556973112682046438073096923213911 : Int) * 8717329024339403829252456448 + (3667138928348264665908515625 : Int) * 5579090575577218450721572126720000) * (5579090575577218450721572126720000 : Int) = (37903942026824935824254546923213911 : Int) * 5579090575577218450721572126720000 * 8717329024339403829252456448 := rfl
  have hBridge57 : ((q11EdgeS003G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F04AtanValue.lo)) = N3.frac (37903942026824935824254546923213911) (5579090575577218450721572126720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1059832273977 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (510076460089 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F04LogValue.hi) - (1 : Rat)) = N3.frac (510076460089) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2789545287788609225360786063360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34854552107850752524381 : Int) * (510076460089 : Int) * (2789545287788609225360786063360000 : Int) = (17778486557160105193571041145929909 : Int) * 5074153319198756845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F04LogValue.hi) - (1 : Rat))) = N3.frac (17778486557160105193571041145929909) (2789545287788609225360786063360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (278878977770000000 : Int) * (1683145092479 : Int) * (8717329024339403829252456448 : Int) = (3667138928352622149936171875 : Int) * 1014830663839751369 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G015082Y * q11EdgeS003G015082F04AtanValue.hi) = N3.frac (3667138928352622149936171875) (8717329024339403829252456448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2789545287788609225360786063360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2789545287788609225360786063360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((17778486557160105193571041145929909 : Int) * 8717329024339403829252456448 + (3667138928352622149936171875 : Int) * 2789545287788609225360786063360000) * (2789545287788609225360786063360000 : Int) = (18951971014232944281550616145929909 : Int) * 2789545287788609225360786063360000 * 8717329024339403829252456448 := rfl
  have hBridge77 : ((q11EdgeS003G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F04AtanValue.hi)) = N3.frac (18951971014232944281550616145929909) (2789545287788609225360786063360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5579090575577218450721572126720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7470003297576 : Int) * 5579090575577218450721572126720000 ≤ (37903942026824935824254546923213911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4416168600999506074972424226471936 rfl
  have hInt80 : (37903942026824935824254546923213911 : Int) * 1099511627776 < ((7470003297576 : Int)+1) * 5579090575577218450721572126720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1162921974577712375749147900248063 rfl
  have hBridge81 : (rdn ((q11EdgeS003G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F04AtanValue.lo))) = N3.frac (7470003297576) 1099511627776 := root129_rdn_cert (7470003297576 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2789545287788609225360786063360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7470003297901 : Int)-1) * 2789545287788609225360786063360000 < (18951971014232944281550616145929909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 518719553392593311583446849552383 rfl
  have hInt84 : (18951971014232944281550616145929909 : Int) * 1099511627776 ≤ (7470003297901 : Int) * 2789545287788609225360786063360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2270825734396015913777339213807616 rfl
  have hBridge85 : (rup ((q11EdgeS003G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F04AtanValue.hi))) = N3.frac (7470003297901) 1099511627776 := root129_rup_cert (7470003297901 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G015082F04.g.lo = N3.frac (933750412197) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7470003297576 : Int) * 137438953472 = (933750412197 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F04AtanValue.lo))) = q11EdgeS003G015082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G015082F04.g.hi = N3.frac (7470003297901) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7470003297901 : Int) * 1099511627776 = (7470003297901 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F04AtanValue.hi))) = q11EdgeS003G015082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G015082F04.l.lo = N3.frac (2119664547907) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2119664547907 : Int) * 1099511627776 = (2119664547907 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F04LogValue.lo) = q11EdgeS003G015082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G015082F04.l.hi = N3.frac (1059832273977) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1059832273977 : Int) * 549755813888 = (1059832273977 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F04LogValue.hi) = q11EdgeS003G015082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G015082F04.a.lo = N3.frac (1683145092477) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1683145092477 : Int) * 1099511627776 = (1683145092477 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G015082F04AtanValue.lo = q11EdgeS003G015082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G015082F04.a.hi = N3.frac (1683145092479) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1683145092479 : Int) * 1099511627776 = (1683145092479 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G015082F04AtanValue.hi = q11EdgeS003G015082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G015082F04_exact : edge (q11EdgeS003G015082X + frequencyEdge 4) q11EdgeS003G015082Y = q11EdgeS003G015082F04 := by
  rw [q11EdgeS003G015082F04U_exact]
  exact q11EdgeS003G015082F04AtU_exact

end Li2Lean.P0.Q11Data
end
