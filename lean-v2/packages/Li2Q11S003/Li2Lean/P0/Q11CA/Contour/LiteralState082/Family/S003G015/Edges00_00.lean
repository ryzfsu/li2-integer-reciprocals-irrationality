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
def q11EdgeS003G015082P00U : Rat := ((10752323841656657510631 : Rat) / 5074153319198756845000)
def q11EdgeS003G015082P00LogArgument : Rat := ((117556805101909185549612523593610101878018161 : Rat) / 25747031906735761170500941393434354025000000)
def q11EdgeS003G015082P00AtanArgument : Rat := ((10752323841656657510631 : Rat) / 1394394888850000000000)
theorem q11EdgeS003G015082P00U_exact : q11EdgeS003G015082X - pinnedEdge 0 = q11EdgeS003G015082P00U := by
  have hBridge1 : q11EdgeS003G015082X = N3.frac (12020862171456346721881) (5074153319198756845000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12020862171456346721881 : Int) * 32 - (8 : Int) * 5074153319198756845000) * (5074153319198756845000 : Int) = (10752323841656657510631 : Int) * 5074153319198756845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G015082X - pinnedEdge 0) = N3.frac (10752323841656657510631) (5074153319198756845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G015082P00U = N3.frac (10752323841656657510631) (5074153319198756845000) := rfl
  have hInt9 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10752323841656657510631 : Int) * 5074153319198756845000 = (10752323841656657510631 : Int) * 5074153319198756845000 := rfl
  have hBridge12 : (q11EdgeS003G015082X - pinnedEdge 0) = q11EdgeS003G015082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G015082P00LogArgument_exact : q11EdgeS003G015082P00U ^ 2 + q11EdgeS003G015082Y ^ 2 = q11EdgeS003G015082P00LogArgument := by
  have hBridge1 : q11EdgeS003G015082P00U = N3.frac (10752323841656657510631) (5074153319198756845000) := rfl
  have hInt2 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10752323841656657510631 : Int) * (10752323841656657510631 : Int) * (25747031906735761170500941393434354025000000 : Int) = (115612467995858181695290023593610101878018161 : Int) * 5074153319198756845000 * 5074153319198756845000 := rfl
  have hBridge6 : (q11EdgeS003G015082P00U * q11EdgeS003G015082P00U) = N3.frac (115612467995858181695290023593610101878018161) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P00U ^ 2) = (q11EdgeS003G015082P00U * q11EdgeS003G015082P00U) := pow_two q11EdgeS003G015082P00U
  have hBridge8 : (q11EdgeS003G015082P00U ^ 2) = N3.frac (115612467995858181695290023593610101878018161) (25747031906735761170500941393434354025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((115612467995858181695290023593610101878018161 : Int) * 1029881276269430446820037655737374161 + (77773484242040154172900000000000000 : Int) * 25747031906735761170500941393434354025000000) * (25747031906735761170500941393434354025000000 : Int) = (117556805101909185549612523593610101878018161 : Int) * 25747031906735761170500941393434354025000000 * 1029881276269430446820037655737374161 := rfl
  have hBridge21 : ((q11EdgeS003G015082P00U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = N3.frac (117556805101909185549612523593610101878018161) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G015082P00LogArgument = N3.frac (117556805101909185549612523593610101878018161) (25747031906735761170500941393434354025000000) := rfl
  have hInt23 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117556805101909185549612523593610101878018161 : Int) * 25747031906735761170500941393434354025000000 = (117556805101909185549612523593610101878018161 : Int) * 25747031906735761170500941393434354025000000 := rfl
  have hBridge26 : ((q11EdgeS003G015082P00U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = q11EdgeS003G015082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G015082P00AtanArgument_exact : q11EdgeS003G015082P00U / q11EdgeS003G015082Y = q11EdgeS003G015082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G015082P00U = N3.frac (10752323841656657510631) (5074153319198756845000) := rfl
  have hBridge2 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (278878977770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10752323841656657510631 : Int) * 1014830663839751369 * (1394394888850000000000 : Int) = (10752323841656657510631 : Int) * 5074153319198756845000 * (278878977770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G015082P00U / q11EdgeS003G015082Y) = N3.frac (10752323841656657510631) (1394394888850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G015082P00AtanArgument = N3.frac (10752323841656657510631) (1394394888850000000000) := rfl
  have hInt10 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10752323841656657510631 : Int) * 1394394888850000000000 = (10752323841656657510631 : Int) * 1394394888850000000000 := rfl
  have hBridge13 : (q11EdgeS003G015082P00U / q11EdgeS003G015082Y) = q11EdgeS003G015082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G015082P00LogK : Int := 2
def q11EdgeS003G015082P00LogDown : Rat := ((1255048296459 : Rat) / 1099511627776)
def q11EdgeS003G015082P00LogUp : Rat := ((313762074115 : Rat) / 274877906944)
def q11EdgeS003G015082P00LogY : Rat := ((155536668683 : Rat) / 2354559924235)
theorem q11EdgeS003G015082P00LogK_exact : logRed q11EdgeS003G015082P00LogArgument = q11EdgeS003G015082P00LogK := by
  have hBridge1 : q11EdgeS003G015082P00LogArgument = N3.frac (117556805101909185549612523593610101878018161) (25747031906735761170500941393434354025000000) := rfl
  have hInt2 : (25747031906735761170500941393434354025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8577670100943637488196125206059195796031441 : Int) * 117556805101909185549612523593610101878018161 + (-39164261571498024583033660598848736645818397 : Int) * 25747031906735761170500941393434354025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G015082P00LogArgument.num = (117556805101909185549612523593610101878018161 : Int) ∧ q11EdgeS003G015082P00LogArgument.den = (25747031906735761170500941393434354025000000 : Nat) := N3.canonical hInt2 (8577670100943637488196125206059195796031441) (-39164261571498024583033660598848736645818397) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 117556805101909185549612523593610101878018161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (117556805101909185549612523593610101878018161 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 117556805101909185549612523593610101878018161 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25747031906735761170500941393434354025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25747031906735761170500941393434354025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25747031906735761170500941393434354025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (102988127626943044682003765573737416100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117556805101909185549612523593610101878018161 : Int) * 1 * (102988127626943044682003765573737416100000000 : Int) = (117556805101909185549612523593610101878018161 : Int) * 25747031906735761170500941393434354025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G015082P00LogArgument / pow2z (2 : Int)) = N3.frac (117556805101909185549612523593610101878018161) (102988127626943044682003765573737416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (102988127626943044682003765573737416100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102988127626943044682003765573737416099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (117556805101909185549612523593610101878018161 : Int) * 3 ≤ (4 : Int) * 102988127626943044682003765573737416100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59282095202044622079177491514119358765945517 rfl
  have hBridge42 : (q11EdgeS003G015082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (102988127626943044682003765573737416100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102988127626943044682003765573737416099999999 rfl
  have hInt45 : (2 : Int) * 102988127626943044682003765573737416100000000 ≤ (117556805101909185549612523593610101878018161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146694160051841467284830039633355473434054483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G015082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G015082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G015082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 117556805101909185549612523593610101878018161 : Int) - (Nat.log2 25747031906735761170500941393434354025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G015082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G015082P00LogDown_exact : rdn (q11EdgeS003G015082P00LogArgument / pow2z q11EdgeS003G015082P00LogK) = q11EdgeS003G015082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G015082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G015082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P00LogArgument = N3.frac (117556805101909185549612523593610101878018161) (25747031906735761170500941393434354025000000) := rfl
  have hInt10 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102988127626943044682003765573737416100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117556805101909185549612523593610101878018161 : Int) * 1 * (102988127626943044682003765573737416100000000 : Int) = (117556805101909185549612523593610101878018161 : Int) * 25747031906735761170500941393434354025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P00LogArgument / pow2z q11EdgeS003G015082P00LogK) = N3.frac (117556805101909185549612523593610101878018161) (102988127626943044682003765573737416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102988127626943044682003765573737416100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1255048296459 : Int) * 102988127626943044682003765573737416100000000 ≤ (117556805101909185549612523593610101878018161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49207671013337664543113402083503204100039936 rfl
  have hInt18 : (117556805101909185549612523593610101878018161 : Int) * 1099511627776 < ((1255048296459 : Int)+1) * 102988127626943044682003765573737416100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53780456613605380138890363490234211999960063 rfl
  have hBridge19 : (rdn (q11EdgeS003G015082P00LogArgument / pow2z q11EdgeS003G015082P00LogK)) = N3.frac (1255048296459) 1099511627776 := root129_rdn_cert (1255048296459 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082P00LogDown = N3.frac (1255048296459) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1255048296459 : Int) * 1099511627776 = (1255048296459 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G015082P00LogArgument / pow2z q11EdgeS003G015082P00LogK)) = q11EdgeS003G015082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082P00LogUp_exact : rup (q11EdgeS003G015082P00LogArgument / pow2z q11EdgeS003G015082P00LogK) = q11EdgeS003G015082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G015082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G015082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P00LogArgument = N3.frac (117556805101909185549612523593610101878018161) (25747031906735761170500941393434354025000000) := rfl
  have hInt10 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102988127626943044682003765573737416100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117556805101909185549612523593610101878018161 : Int) * 1 * (102988127626943044682003765573737416100000000 : Int) = (117556805101909185549612523593610101878018161 : Int) * 25747031906735761170500941393434354025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P00LogArgument / pow2z q11EdgeS003G015082P00LogK) = N3.frac (117556805101909185549612523593610101878018161) (102988127626943044682003765573737416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102988127626943044682003765573737416100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1255048296460 : Int)-1) * 102988127626943044682003765573737416100000000 < (117556805101909185549612523593610101878018161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49207671013337664543113402083503204100039935 rfl
  have hInt18 : (117556805101909185549612523593610101878018161 : Int) * 1099511627776 ≤ (1255048296460 : Int) * 102988127626943044682003765573737416100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53780456613605380138890363490234211999960064 rfl
  have hBridge19 : (rup (q11EdgeS003G015082P00LogArgument / pow2z q11EdgeS003G015082P00LogK)) = N3.frac (1255048296460) 1099511627776 := root129_rup_cert (1255048296460 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082P00LogUp = N3.frac (313762074115) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1255048296460 : Int) * 274877906944 = (313762074115 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G015082P00LogArgument / pow2z q11EdgeS003G015082P00LogK)) = q11EdgeS003G015082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082P00LogY_exact : logCoordinate q11EdgeS003G015082P00LogDown = q11EdgeS003G015082P00LogY := by
  have hBridge1 : q11EdgeS003G015082P00LogDown = N3.frac (1255048296459) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1255048296459 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (155536668683 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G015082P00LogDown - (1 : Rat)) = N3.frac (155536668683) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1255048296459 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2354559924235 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G015082P00LogDown + (1 : Rat)) = N3.frac (2354559924235) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (155536668683 : Int) * 1099511627776 * (2354559924235 : Int) = (155536668683 : Int) * 1099511627776 * (2354559924235 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G015082P00LogDown - (1 : Rat)) / (q11EdgeS003G015082P00LogDown + (1 : Rat))) = N3.frac (155536668683) (2354559924235) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G015082P00LogDown = ((q11EdgeS003G015082P00LogDown - (1 : Rat)) / (q11EdgeS003G015082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G015082P00LogDown = N3.frac (155536668683) (2354559924235) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G015082P00LogY = N3.frac (155536668683) (2354559924235) := rfl
  have hInt23 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (155536668683 : Int) * 2354559924235 = (155536668683 : Int) * 2354559924235 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G015082P00LogDown = q11EdgeS003G015082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G015082P00LogH0 : Rat := ((330423496866217119549833574802118308980172466118749386010174979262793010980564533295815526172880494809713148832836401244084692 : Rat) / 329942323057623805592303012994010262002738889496759007643134041845132494554567003066190635346158889394969435939676768427734375)
def q11EdgeS003G015082P00LogH1 : Rat := ((19890073768278184487543403900280279458175021635679381286223665576866445906052296997481578100635221653 : Rat) / 59513916617809798264116505128036497448466626421585196581192966589255034327611343052132626164274609375)
def q11EdgeS003G015082P00LogH2 : Rat := ((2153699764844331459955130851799199338967344227424203266683926714336707105952 : Rat) / 10734925542040964520158516455667450569924909378872720916197179618236664484375)
def q11EdgeS003G015082P00LogH3 : Rat := ((277560851106756510362642270753421840188213243214493 : Rat) / 1936330743163991932656219379431186706909928675439375)
def q11EdgeS003G015082P00LogH4 : Rat := ((5563745609335806014570716 : Rat) / 49895571931321760463017025)
def q11EdgeS003G015082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082P00LogP1 : Rat := ((24191655305005312954489 : Rat) / 5543952436813528940335225)
def q11EdgeS003G015082P00LogP2 : Rat := ((585236186396191701352298109055775402185251121 : Rat) / 30735408621650665597717767927479154077935375800625)
def q11EdgeS003G015082P00LogP3 : Rat := ((14157832093312509137039937111312821788772312967571262815352909232169 : Rat) / 170395643524459754288230419931229374125792212363059062161859993940264515625)
def q11EdgeS003G015082P00LogP4 : Rat := ((342501393867558036605507839578056690590921141588271547922561412725786893523769261831756641 : Rat) / 944665343139838067684388970286293610293121054310876136209412168083413243295418143684644859750390625)
def q11EdgeS003G015082P00LogP5 : Rat := ((8285675661927824537961055319089635359723011947900737036623240941266363164295882457790154036644479752808556511449 : Rat) / 5237179731073393739560365285619210507979982372964428692748159394367182453247095286764930719780299831666181522852012197265625)
def q11EdgeS003G015082P00LogP6 : Rat := ((200444209582429664428577175275226209560323519925589062251561805858044743866955701159174068530585925562905196538787247917620113144444561 : Rat) / 29034675332114763394188093340754716317279137736898721436143479732012222247712767669938003947907854271718195247909520787736153218519140593515869140625)
theorem q11EdgeS003G015082P00LogH6_exact : hsum (q11EdgeS003G015082P00LogY ^ 2) 6 0 = q11EdgeS003G015082P00LogH6 := by
  have hBridge1 : q11EdgeS003G015082P00LogY = N3.frac (155536668683) (2354559924235) := rfl
  have hInt2 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (155536668683 : Int) * (155536668683 : Int) * (5543952436813528940335225 : Int) = (24191655305005312954489 : Int) * 2354559924235 * 2354559924235 := rfl
  have hBridge6 : (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogY) = N3.frac (24191655305005312954489) (5543952436813528940335225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P00LogY ^ 2) = (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogY) := pow_two q11EdgeS003G015082P00LogY
  have hBridge8 : (q11EdgeS003G015082P00LogY ^ 2) = N3.frac (24191655305005312954489) (5543952436813528940335225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G015082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G015082P00LogH5_exact : hsum (q11EdgeS003G015082P00LogY ^ 2) 5 1 = q11EdgeS003G015082P00LogH5 := by
  have hBridge1 : q11EdgeS003G015082P00LogY = N3.frac (155536668683) (2354559924235) := rfl
  have hInt2 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (155536668683 : Int) * (155536668683 : Int) * (5543952436813528940335225 : Int) = (24191655305005312954489 : Int) * 2354559924235 * 2354559924235 := rfl
  have hBridge6 : (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogY) = N3.frac (24191655305005312954489) (5543952436813528940335225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P00LogY ^ 2) = (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogY) := pow_two q11EdgeS003G015082P00LogY
  have hBridge8 : (q11EdgeS003G015082P00LogY ^ 2) = N3.frac (24191655305005312954489) (5543952436813528940335225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24191655305005312954489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5543952436813528940335225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G015082P00LogY ^ 2) * q11EdgeS003G015082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082P00LogY ^ 2) * q11EdgeS003G015082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082P00LogY ^ 2) * q11EdgeS003G015082P00LogH6)) = q11EdgeS003G015082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P00LogY ^ 2) 5 0 q11EdgeS003G015082P00LogH6 q11EdgeS003G015082P00LogH5 q11EdgeS003G015082P00LogH6_exact hBridge32
theorem q11EdgeS003G015082P00LogH4_exact : hsum (q11EdgeS003G015082P00LogY ^ 2) 4 2 = q11EdgeS003G015082P00LogH4 := by
  have hBridge1 : q11EdgeS003G015082P00LogY = N3.frac (155536668683) (2354559924235) := rfl
  have hInt2 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (155536668683 : Int) * (155536668683 : Int) * (5543952436813528940335225 : Int) = (24191655305005312954489 : Int) * 2354559924235 * 2354559924235 := rfl
  have hBridge6 : (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogY) = N3.frac (24191655305005312954489) (5543952436813528940335225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P00LogY ^ 2) = (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogY) := pow_two q11EdgeS003G015082P00LogY
  have hBridge8 : (q11EdgeS003G015082P00LogY ^ 2) = N3.frac (24191655305005312954489) (5543952436813528940335225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P00LogH4 = N3.frac (5563745609335806014570716) (49895571931321760463017025) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24191655305005312954489 : Int) * (1 : Int) * (5543952436813528940335225 : Int) = (2199241391364119359499 : Int) * 5543952436813528940335225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G015082P00LogY ^ 2) * q11EdgeS003G015082P00LogH5) = N3.frac (2199241391364119359499) (5543952436813528940335225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49895571931321760463017025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5543952436813528940335225 + (2199241391364119359499 : Int) * 9) * (49895571931321760463017025 : Int) = (5563745609335806014570716 : Int) * 9 * 5543952436813528940335225 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082P00LogY ^ 2) * q11EdgeS003G015082P00LogH5)) = N3.frac (5563745609335806014570716) (49895571931321760463017025) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49895571931321760463017025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49895571931321760463017025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5563745609335806014570716 : Int) * 49895571931321760463017025 = (5563745609335806014570716 : Int) * 49895571931321760463017025 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082P00LogY ^ 2) * q11EdgeS003G015082P00LogH5)) = q11EdgeS003G015082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P00LogY ^ 2) 4 1 q11EdgeS003G015082P00LogH5 q11EdgeS003G015082P00LogH4 q11EdgeS003G015082P00LogH5_exact hBridge32
theorem q11EdgeS003G015082P00LogH3_exact : hsum (q11EdgeS003G015082P00LogY ^ 2) 3 3 = q11EdgeS003G015082P00LogH3 := by
  have hBridge1 : q11EdgeS003G015082P00LogY = N3.frac (155536668683) (2354559924235) := rfl
  have hInt2 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (155536668683 : Int) * (155536668683 : Int) * (5543952436813528940335225 : Int) = (24191655305005312954489 : Int) * 2354559924235 * 2354559924235 := rfl
  have hBridge6 : (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogY) = N3.frac (24191655305005312954489) (5543952436813528940335225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P00LogY ^ 2) = (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogY) := pow_two q11EdgeS003G015082P00LogY
  have hBridge8 : (q11EdgeS003G015082P00LogY ^ 2) = N3.frac (24191655305005312954489) (5543952436813528940335225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P00LogH3 = N3.frac (277560851106756510362642270753421840188213243214493) (1936330743163991932656219379431186706909928675439375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P00LogH4 = N3.frac (5563745609335806014570716) (49895571931321760463017025) := rfl
  have hInt19 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49895571931321760463017025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (276618677594855990379459911347312386701418382205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24191655305005312954489 : Int) * (5563745609335806014570716 : Int) * (276618677594855990379459911347312386701418382205625 : Int) = (134596215985788569026051343729921926684980144124 : Int) * 5543952436813528940335225 * 49895571931321760463017025 := rfl
  have hBridge23 : ((q11EdgeS003G015082P00LogY ^ 2) * q11EdgeS003G015082P00LogH4) = N3.frac (134596215985788569026051343729921926684980144124) (276618677594855990379459911347312386701418382205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (276618677594855990379459911347312386701418382205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1936330743163991932656219379431186706909928675439375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 276618677594855990379459911347312386701418382205625 + (134596215985788569026051343729921926684980144124 : Int) * 7) * (1936330743163991932656219379431186706909928675439375 : Int) = (277560851106756510362642270753421840188213243214493 : Int) * 7 * 276618677594855990379459911347312386701418382205625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082P00LogY ^ 2) * q11EdgeS003G015082P00LogH4)) = N3.frac (277560851106756510362642270753421840188213243214493) (1936330743163991932656219379431186706909928675439375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1936330743163991932656219379431186706909928675439375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1936330743163991932656219379431186706909928675439375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (277560851106756510362642270753421840188213243214493 : Int) * 1936330743163991932656219379431186706909928675439375 = (277560851106756510362642270753421840188213243214493 : Int) * 1936330743163991932656219379431186706909928675439375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082P00LogY ^ 2) * q11EdgeS003G015082P00LogH4)) = q11EdgeS003G015082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P00LogY ^ 2) 3 2 q11EdgeS003G015082P00LogH4 q11EdgeS003G015082P00LogH3 q11EdgeS003G015082P00LogH4_exact hBridge32
theorem q11EdgeS003G015082P00LogH2_exact : hsum (q11EdgeS003G015082P00LogY ^ 2) 2 4 = q11EdgeS003G015082P00LogH2 := by
  have hBridge1 : q11EdgeS003G015082P00LogY = N3.frac (155536668683) (2354559924235) := rfl
  have hInt2 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (155536668683 : Int) * (155536668683 : Int) * (5543952436813528940335225 : Int) = (24191655305005312954489 : Int) * 2354559924235 * 2354559924235 := rfl
  have hBridge6 : (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogY) = N3.frac (24191655305005312954489) (5543952436813528940335225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P00LogY ^ 2) = (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogY) := pow_two q11EdgeS003G015082P00LogY
  have hBridge8 : (q11EdgeS003G015082P00LogY ^ 2) = N3.frac (24191655305005312954489) (5543952436813528940335225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P00LogH2 = N3.frac (2153699764844331459955130851799199338967344227424203266683926714336707105952) (10734925542040964520158516455667450569924909378872720916197179618236664484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P00LogH3 = N3.frac (277560851106756510362642270753421840188213243214493) (1936330743163991932656219379431186706909928675439375) := rfl
  have hInt19 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1936330743163991932656219379431186706909928675439375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10734925542040964520158516455667450569924909378872720916197179618236664484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24191655305005312954489 : Int) * (277560851106756510362642270753421840188213243214493 : Int) * (10734925542040964520158516455667450569924909378872720916197179618236664484375 : Int) = (6714656436138555923427560665709224982362351649659083444490790689374209077 : Int) * 5543952436813528940335225 * 1936330743163991932656219379431186706909928675439375 := rfl
  have hBridge23 : ((q11EdgeS003G015082P00LogY ^ 2) * q11EdgeS003G015082P00LogH3) = N3.frac (6714656436138555923427560665709224982362351649659083444490790689374209077) (10734925542040964520158516455667450569924909378872720916197179618236664484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10734925542040964520158516455667450569924909378872720916197179618236664484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10734925542040964520158516455667450569924909378872720916197179618236664484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10734925542040964520158516455667450569924909378872720916197179618236664484375 + (6714656436138555923427560665709224982362351649659083444490790689374209077 : Int) * 5) * (10734925542040964520158516455667450569924909378872720916197179618236664484375 : Int) = (2153699764844331459955130851799199338967344227424203266683926714336707105952 : Int) * 5 * 10734925542040964520158516455667450569924909378872720916197179618236664484375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082P00LogY ^ 2) * q11EdgeS003G015082P00LogH3)) = N3.frac (2153699764844331459955130851799199338967344227424203266683926714336707105952) (10734925542040964520158516455667450569924909378872720916197179618236664484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10734925542040964520158516455667450569924909378872720916197179618236664484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10734925542040964520158516455667450569924909378872720916197179618236664484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2153699764844331459955130851799199338967344227424203266683926714336707105952 : Int) * 10734925542040964520158516455667450569924909378872720916197179618236664484375 = (2153699764844331459955130851799199338967344227424203266683926714336707105952 : Int) * 10734925542040964520158516455667450569924909378872720916197179618236664484375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082P00LogY ^ 2) * q11EdgeS003G015082P00LogH3)) = q11EdgeS003G015082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P00LogY ^ 2) 2 3 q11EdgeS003G015082P00LogH3 q11EdgeS003G015082P00LogH2 q11EdgeS003G015082P00LogH3_exact hBridge32
theorem q11EdgeS003G015082P00LogH1_exact : hsum (q11EdgeS003G015082P00LogY ^ 2) 1 5 = q11EdgeS003G015082P00LogH1 := by
  have hBridge1 : q11EdgeS003G015082P00LogY = N3.frac (155536668683) (2354559924235) := rfl
  have hInt2 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (155536668683 : Int) * (155536668683 : Int) * (5543952436813528940335225 : Int) = (24191655305005312954489 : Int) * 2354559924235 * 2354559924235 := rfl
  have hBridge6 : (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogY) = N3.frac (24191655305005312954489) (5543952436813528940335225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P00LogY ^ 2) = (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogY) := pow_two q11EdgeS003G015082P00LogY
  have hBridge8 : (q11EdgeS003G015082P00LogY ^ 2) = N3.frac (24191655305005312954489) (5543952436813528940335225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P00LogH1 = N3.frac (19890073768278184487543403900280279458175021635679381286223665576866445906052296997481578100635221653) (59513916617809798264116505128036497448466626421585196581192966589255034327611343052132626164274609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P00LogH2 = N3.frac (2153699764844331459955130851799199338967344227424203266683926714336707105952) (10734925542040964520158516455667450569924909378872720916197179618236664484375) := rfl
  have hInt19 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10734925542040964520158516455667450569924909378872720916197179618236664484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59513916617809798264116505128036497448466626421585196581192966589255034327611343052132626164274609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24191655305005312954489 : Int) * (2153699764844331459955130851799199338967344227424203266683926714336707105952 : Int) * (59513916617809798264116505128036497448466626421585196581192966589255034327611343052132626164274609375 : Int) = (52101562341585066171235524268113642019479495150982425826010047114767796848515980104036045877018528 : Int) * 5543952436813528940335225 * 10734925542040964520158516455667450569924909378872720916197179618236664484375 := rfl
  have hBridge23 : ((q11EdgeS003G015082P00LogY ^ 2) * q11EdgeS003G015082P00LogH2) = N3.frac (52101562341585066171235524268113642019479495150982425826010047114767796848515980104036045877018528) (59513916617809798264116505128036497448466626421585196581192966589255034327611343052132626164274609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59513916617809798264116505128036497448466626421585196581192966589255034327611343052132626164274609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59513916617809798264116505128036497448466626421585196581192966589255034327611343052132626164274609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59513916617809798264116505128036497448466626421585196581192966589255034327611343052132626164274609375 + (52101562341585066171235524268113642019479495150982425826010047114767796848515980104036045877018528 : Int) * 3) * (59513916617809798264116505128036497448466626421585196581192966589255034327611343052132626164274609375 : Int) = (19890073768278184487543403900280279458175021635679381286223665576866445906052296997481578100635221653 : Int) * 3 * 59513916617809798264116505128036497448466626421585196581192966589255034327611343052132626164274609375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082P00LogY ^ 2) * q11EdgeS003G015082P00LogH2)) = N3.frac (19890073768278184487543403900280279458175021635679381286223665576866445906052296997481578100635221653) (59513916617809798264116505128036497448466626421585196581192966589255034327611343052132626164274609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59513916617809798264116505128036497448466626421585196581192966589255034327611343052132626164274609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59513916617809798264116505128036497448466626421585196581192966589255034327611343052132626164274609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19890073768278184487543403900280279458175021635679381286223665576866445906052296997481578100635221653 : Int) * 59513916617809798264116505128036497448466626421585196581192966589255034327611343052132626164274609375 = (19890073768278184487543403900280279458175021635679381286223665576866445906052296997481578100635221653 : Int) * 59513916617809798264116505128036497448466626421585196581192966589255034327611343052132626164274609375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082P00LogY ^ 2) * q11EdgeS003G015082P00LogH2)) = q11EdgeS003G015082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P00LogY ^ 2) 1 4 q11EdgeS003G015082P00LogH2 q11EdgeS003G015082P00LogH1 q11EdgeS003G015082P00LogH2_exact hBridge32
theorem q11EdgeS003G015082P00LogH0_exact : hsum (q11EdgeS003G015082P00LogY ^ 2) 0 6 = q11EdgeS003G015082P00LogH0 := by
  have hBridge1 : q11EdgeS003G015082P00LogY = N3.frac (155536668683) (2354559924235) := rfl
  have hInt2 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (155536668683 : Int) * (155536668683 : Int) * (5543952436813528940335225 : Int) = (24191655305005312954489 : Int) * 2354559924235 * 2354559924235 := rfl
  have hBridge6 : (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogY) = N3.frac (24191655305005312954489) (5543952436813528940335225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P00LogY ^ 2) = (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogY) := pow_two q11EdgeS003G015082P00LogY
  have hBridge8 : (q11EdgeS003G015082P00LogY ^ 2) = N3.frac (24191655305005312954489) (5543952436813528940335225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P00LogH0 = N3.frac (330423496866217119549833574802118308980172466118749386010174979262793010980564533295815526172880494809713148832836401244084692) (329942323057623805592303012994010262002738889496759007643134041845132494554567003066190635346158889394969435939676768427734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P00LogH1 = N3.frac (19890073768278184487543403900280279458175021635679381286223665576866445906052296997481578100635221653) (59513916617809798264116505128036497448466626421585196581192966589255034327611343052132626164274609375) := rfl
  have hInt19 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59513916617809798264116505128036497448466626421585196581192966589255034327611343052132626164274609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (329942323057623805592303012994010262002738889496759007643134041845132494554567003066190635346158889394969435939676768427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24191655305005312954489 : Int) * (19890073768278184487543403900280279458175021635679381286223665576866445906052296997481578100635221653 : Int) * (329942323057623805592303012994010262002738889496759007643134041845132494554567003066190635346158889394969435939676768427734375 : Int) = (481173808593313957530561808108046977433576621990378367040937417660516425997530229624890826721605414743712893159632816350317 : Int) * 5543952436813528940335225 * 59513916617809798264116505128036497448466626421585196581192966589255034327611343052132626164274609375 := rfl
  have hBridge23 : ((q11EdgeS003G015082P00LogY ^ 2) * q11EdgeS003G015082P00LogH1) = N3.frac (481173808593313957530561808108046977433576621990378367040937417660516425997530229624890826721605414743712893159632816350317) (329942323057623805592303012994010262002738889496759007643134041845132494554567003066190635346158889394969435939676768427734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (329942323057623805592303012994010262002738889496759007643134041845132494554567003066190635346158889394969435939676768427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (329942323057623805592303012994010262002738889496759007643134041845132494554567003066190635346158889394969435939676768427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 329942323057623805592303012994010262002738889496759007643134041845132494554567003066190635346158889394969435939676768427734375 + (481173808593313957530561808108046977433576621990378367040937417660516425997530229624890826721605414743712893159632816350317 : Int) * 1) * (329942323057623805592303012994010262002738889496759007643134041845132494554567003066190635346158889394969435939676768427734375 : Int) = (330423496866217119549833574802118308980172466118749386010174979262793010980564533295815526172880494809713148832836401244084692 : Int) * 1 * 329942323057623805592303012994010262002738889496759007643134041845132494554567003066190635346158889394969435939676768427734375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082P00LogY ^ 2) * q11EdgeS003G015082P00LogH1)) = N3.frac (330423496866217119549833574802118308980172466118749386010174979262793010980564533295815526172880494809713148832836401244084692) (329942323057623805592303012994010262002738889496759007643134041845132494554567003066190635346158889394969435939676768427734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (329942323057623805592303012994010262002738889496759007643134041845132494554567003066190635346158889394969435939676768427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (329942323057623805592303012994010262002738889496759007643134041845132494554567003066190635346158889394969435939676768427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (330423496866217119549833574802118308980172466118749386010174979262793010980564533295815526172880494809713148832836401244084692 : Int) * 329942323057623805592303012994010262002738889496759007643134041845132494554567003066190635346158889394969435939676768427734375 = (330423496866217119549833574802118308980172466118749386010174979262793010980564533295815526172880494809713148832836401244084692 : Int) * 329942323057623805592303012994010262002738889496759007643134041845132494554567003066190635346158889394969435939676768427734375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082P00LogY ^ 2) * q11EdgeS003G015082P00LogH1)) = q11EdgeS003G015082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P00LogY ^ 2) 0 5 q11EdgeS003G015082P00LogH1 q11EdgeS003G015082P00LogH0 q11EdgeS003G015082P00LogH1_exact hBridge32
theorem q11EdgeS003G015082P00LogP0_exact : (q11EdgeS003G015082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G015082P00LogP0 := by
  have hBridge1 : q11EdgeS003G015082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G015082P00LogP1_exact : (q11EdgeS003G015082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G015082P00LogP1 := by
  have hBridge1 : q11EdgeS003G015082P00LogP1 = N3.frac (24191655305005312954489) (5543952436813528940335225) := rfl
  have hBridge2 : q11EdgeS003G015082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082P00LogY = N3.frac (155536668683) (2354559924235) := rfl
  have hInt4 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (155536668683 : Int) * (155536668683 : Int) * (5543952436813528940335225 : Int) = (24191655305005312954489 : Int) * 2354559924235 * 2354559924235 := rfl
  have hBridge8 : (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogY) = N3.frac (24191655305005312954489) (5543952436813528940335225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P00LogY ^ 2) = (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogY) := pow_two q11EdgeS003G015082P00LogY
  have hBridge10 : (q11EdgeS003G015082P00LogY ^ 2) = N3.frac (24191655305005312954489) (5543952436813528940335225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (24191655305005312954489 : Int) * (5543952436813528940335225 : Int) = (24191655305005312954489 : Int) * 1 * 5543952436813528940335225 := rfl
  have hBridge15 : (q11EdgeS003G015082P00LogP0 * (q11EdgeS003G015082P00LogY ^ 2)) = N3.frac (24191655305005312954489) (5543952436813528940335225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24191655305005312954489 : Int) * 5543952436813528940335225 = (24191655305005312954489 : Int) * 5543952436813528940335225 := rfl
  have hBridge19 : (q11EdgeS003G015082P00LogP0 * (q11EdgeS003G015082P00LogY ^ 2)) = q11EdgeS003G015082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P00LogY ^ 2) 0 q11EdgeS003G015082P00LogP0 q11EdgeS003G015082P00LogP1 q11EdgeS003G015082P00LogP0_exact hBridge19
theorem q11EdgeS003G015082P00LogP2_exact : (q11EdgeS003G015082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G015082P00LogP2 := by
  have hBridge1 : q11EdgeS003G015082P00LogP2 = N3.frac (585236186396191701352298109055775402185251121) (30735408621650665597717767927479154077935375800625) := rfl
  have hBridge2 : q11EdgeS003G015082P00LogP1 = N3.frac (24191655305005312954489) (5543952436813528940335225) := rfl
  have hBridge3 : q11EdgeS003G015082P00LogY = N3.frac (155536668683) (2354559924235) := rfl
  have hInt4 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (155536668683 : Int) * (155536668683 : Int) * (5543952436813528940335225 : Int) = (24191655305005312954489 : Int) * 2354559924235 * 2354559924235 := rfl
  have hBridge8 : (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogY) = N3.frac (24191655305005312954489) (5543952436813528940335225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P00LogY ^ 2) = (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogY) := pow_two q11EdgeS003G015082P00LogY
  have hBridge10 : (q11EdgeS003G015082P00LogY ^ 2) = N3.frac (24191655305005312954489) (5543952436813528940335225) := hBridge9.trans hBridge8
  have hInt11 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30735408621650665597717767927479154077935375800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24191655305005312954489 : Int) * (24191655305005312954489 : Int) * (30735408621650665597717767927479154077935375800625 : Int) = (585236186396191701352298109055775402185251121 : Int) * 5543952436813528940335225 * 5543952436813528940335225 := rfl
  have hBridge15 : (q11EdgeS003G015082P00LogP1 * (q11EdgeS003G015082P00LogY ^ 2)) = N3.frac (585236186396191701352298109055775402185251121) (30735408621650665597717767927479154077935375800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30735408621650665597717767927479154077935375800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30735408621650665597717767927479154077935375800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (585236186396191701352298109055775402185251121 : Int) * 30735408621650665597717767927479154077935375800625 = (585236186396191701352298109055775402185251121 : Int) * 30735408621650665597717767927479154077935375800625 := rfl
  have hBridge19 : (q11EdgeS003G015082P00LogP1 * (q11EdgeS003G015082P00LogY ^ 2)) = q11EdgeS003G015082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P00LogY ^ 2) 1 q11EdgeS003G015082P00LogP1 q11EdgeS003G015082P00LogP2 q11EdgeS003G015082P00LogP1_exact hBridge19
theorem q11EdgeS003G015082P00LogP3_exact : (q11EdgeS003G015082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G015082P00LogP3 := by
  have hBridge1 : q11EdgeS003G015082P00LogP3 = N3.frac (14157832093312509137039937111312821788772312967571262815352909232169) (170395643524459754288230419931229374125792212363059062161859993940264515625) := rfl
  have hBridge2 : q11EdgeS003G015082P00LogP2 = N3.frac (585236186396191701352298109055775402185251121) (30735408621650665597717767927479154077935375800625) := rfl
  have hBridge3 : q11EdgeS003G015082P00LogY = N3.frac (155536668683) (2354559924235) := rfl
  have hInt4 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (155536668683 : Int) * (155536668683 : Int) * (5543952436813528940335225 : Int) = (24191655305005312954489 : Int) * 2354559924235 * 2354559924235 := rfl
  have hBridge8 : (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogY) = N3.frac (24191655305005312954489) (5543952436813528940335225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P00LogY ^ 2) = (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogY) := pow_two q11EdgeS003G015082P00LogY
  have hBridge10 : (q11EdgeS003G015082P00LogY ^ 2) = N3.frac (24191655305005312954489) (5543952436813528940335225) := hBridge9.trans hBridge8
  have hInt11 : (30735408621650665597717767927479154077935375800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (170395643524459754288230419931229374125792212363059062161859993940264515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (585236186396191701352298109055775402185251121 : Int) * (24191655305005312954489 : Int) * (170395643524459754288230419931229374125792212363059062161859993940264515625 : Int) = (14157832093312509137039937111312821788772312967571262815352909232169 : Int) * 30735408621650665597717767927479154077935375800625 * 5543952436813528940335225 := rfl
  have hBridge15 : (q11EdgeS003G015082P00LogP2 * (q11EdgeS003G015082P00LogY ^ 2)) = N3.frac (14157832093312509137039937111312821788772312967571262815352909232169) (170395643524459754288230419931229374125792212363059062161859993940264515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (170395643524459754288230419931229374125792212363059062161859993940264515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (170395643524459754288230419931229374125792212363059062161859993940264515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14157832093312509137039937111312821788772312967571262815352909232169 : Int) * 170395643524459754288230419931229374125792212363059062161859993940264515625 = (14157832093312509137039937111312821788772312967571262815352909232169 : Int) * 170395643524459754288230419931229374125792212363059062161859993940264515625 := rfl
  have hBridge19 : (q11EdgeS003G015082P00LogP2 * (q11EdgeS003G015082P00LogY ^ 2)) = q11EdgeS003G015082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P00LogY ^ 2) 2 q11EdgeS003G015082P00LogP2 q11EdgeS003G015082P00LogP3 q11EdgeS003G015082P00LogP2_exact hBridge19
theorem q11EdgeS003G015082P00LogP4_exact : (q11EdgeS003G015082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G015082P00LogP4 := by
  have hBridge1 : q11EdgeS003G015082P00LogP4 = N3.frac (342501393867558036605507839578056690590921141588271547922561412725786893523769261831756641) (944665343139838067684388970286293610293121054310876136209412168083413243295418143684644859750390625) := rfl
  have hBridge2 : q11EdgeS003G015082P00LogP3 = N3.frac (14157832093312509137039937111312821788772312967571262815352909232169) (170395643524459754288230419931229374125792212363059062161859993940264515625) := rfl
  have hBridge3 : q11EdgeS003G015082P00LogY = N3.frac (155536668683) (2354559924235) := rfl
  have hInt4 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (155536668683 : Int) * (155536668683 : Int) * (5543952436813528940335225 : Int) = (24191655305005312954489 : Int) * 2354559924235 * 2354559924235 := rfl
  have hBridge8 : (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogY) = N3.frac (24191655305005312954489) (5543952436813528940335225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P00LogY ^ 2) = (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogY) := pow_two q11EdgeS003G015082P00LogY
  have hBridge10 : (q11EdgeS003G015082P00LogY ^ 2) = N3.frac (24191655305005312954489) (5543952436813528940335225) := hBridge9.trans hBridge8
  have hInt11 : (170395643524459754288230419931229374125792212363059062161859993940264515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (944665343139838067684388970286293610293121054310876136209412168083413243295418143684644859750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14157832093312509137039937111312821788772312967571262815352909232169 : Int) * (24191655305005312954489 : Int) * (944665343139838067684388970286293610293121054310876136209412168083413243295418143684644859750390625 : Int) = (342501393867558036605507839578056690590921141588271547922561412725786893523769261831756641 : Int) * 170395643524459754288230419931229374125792212363059062161859993940264515625 * 5543952436813528940335225 := rfl
  have hBridge15 : (q11EdgeS003G015082P00LogP3 * (q11EdgeS003G015082P00LogY ^ 2)) = N3.frac (342501393867558036605507839578056690590921141588271547922561412725786893523769261831756641) (944665343139838067684388970286293610293121054310876136209412168083413243295418143684644859750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (944665343139838067684388970286293610293121054310876136209412168083413243295418143684644859750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (944665343139838067684388970286293610293121054310876136209412168083413243295418143684644859750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (342501393867558036605507839578056690590921141588271547922561412725786893523769261831756641 : Int) * 944665343139838067684388970286293610293121054310876136209412168083413243295418143684644859750390625 = (342501393867558036605507839578056690590921141588271547922561412725786893523769261831756641 : Int) * 944665343139838067684388970286293610293121054310876136209412168083413243295418143684644859750390625 := rfl
  have hBridge19 : (q11EdgeS003G015082P00LogP3 * (q11EdgeS003G015082P00LogY ^ 2)) = q11EdgeS003G015082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P00LogY ^ 2) 3 q11EdgeS003G015082P00LogP3 q11EdgeS003G015082P00LogP4 q11EdgeS003G015082P00LogP3_exact hBridge19
theorem q11EdgeS003G015082P00LogP5_exact : (q11EdgeS003G015082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G015082P00LogP5 := by
  have hBridge1 : q11EdgeS003G015082P00LogP5 = N3.frac (8285675661927824537961055319089635359723011947900737036623240941266363164295882457790154036644479752808556511449) (5237179731073393739560365285619210507979982372964428692748159394367182453247095286764930719780299831666181522852012197265625) := rfl
  have hBridge2 : q11EdgeS003G015082P00LogP4 = N3.frac (342501393867558036605507839578056690590921141588271547922561412725786893523769261831756641) (944665343139838067684388970286293610293121054310876136209412168083413243295418143684644859750390625) := rfl
  have hBridge3 : q11EdgeS003G015082P00LogY = N3.frac (155536668683) (2354559924235) := rfl
  have hInt4 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (155536668683 : Int) * (155536668683 : Int) * (5543952436813528940335225 : Int) = (24191655305005312954489 : Int) * 2354559924235 * 2354559924235 := rfl
  have hBridge8 : (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogY) = N3.frac (24191655305005312954489) (5543952436813528940335225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P00LogY ^ 2) = (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogY) := pow_two q11EdgeS003G015082P00LogY
  have hBridge10 : (q11EdgeS003G015082P00LogY ^ 2) = N3.frac (24191655305005312954489) (5543952436813528940335225) := hBridge9.trans hBridge8
  have hInt11 : (944665343139838067684388970286293610293121054310876136209412168083413243295418143684644859750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5237179731073393739560365285619210507979982372964428692748159394367182453247095286764930719780299831666181522852012197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (342501393867558036605507839578056690590921141588271547922561412725786893523769261831756641 : Int) * (24191655305005312954489 : Int) * (5237179731073393739560365285619210507979982372964428692748159394367182453247095286764930719780299831666181522852012197265625 : Int) = (8285675661927824537961055319089635359723011947900737036623240941266363164295882457790154036644479752808556511449 : Int) * 944665343139838067684388970286293610293121054310876136209412168083413243295418143684644859750390625 * 5543952436813528940335225 := rfl
  have hBridge15 : (q11EdgeS003G015082P00LogP4 * (q11EdgeS003G015082P00LogY ^ 2)) = N3.frac (8285675661927824537961055319089635359723011947900737036623240941266363164295882457790154036644479752808556511449) (5237179731073393739560365285619210507979982372964428692748159394367182453247095286764930719780299831666181522852012197265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5237179731073393739560365285619210507979982372964428692748159394367182453247095286764930719780299831666181522852012197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5237179731073393739560365285619210507979982372964428692748159394367182453247095286764930719780299831666181522852012197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8285675661927824537961055319089635359723011947900737036623240941266363164295882457790154036644479752808556511449 : Int) * 5237179731073393739560365285619210507979982372964428692748159394367182453247095286764930719780299831666181522852012197265625 = (8285675661927824537961055319089635359723011947900737036623240941266363164295882457790154036644479752808556511449 : Int) * 5237179731073393739560365285619210507979982372964428692748159394367182453247095286764930719780299831666181522852012197265625 := rfl
  have hBridge19 : (q11EdgeS003G015082P00LogP4 * (q11EdgeS003G015082P00LogY ^ 2)) = q11EdgeS003G015082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P00LogY ^ 2) 4 q11EdgeS003G015082P00LogP4 q11EdgeS003G015082P00LogP5 q11EdgeS003G015082P00LogP4_exact hBridge19
theorem q11EdgeS003G015082P00LogP6_exact : (q11EdgeS003G015082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G015082P00LogP6 := by
  have hBridge1 : q11EdgeS003G015082P00LogP6 = N3.frac (200444209582429664428577175275226209560323519925589062251561805858044743866955701159174068530585925562905196538787247917620113144444561) (29034675332114763394188093340754716317279137736898721436143479732012222247712767669938003947907854271718195247909520787736153218519140593515869140625) := rfl
  have hBridge2 : q11EdgeS003G015082P00LogP5 = N3.frac (8285675661927824537961055319089635359723011947900737036623240941266363164295882457790154036644479752808556511449) (5237179731073393739560365285619210507979982372964428692748159394367182453247095286764930719780299831666181522852012197265625) := rfl
  have hBridge3 : q11EdgeS003G015082P00LogY = N3.frac (155536668683) (2354559924235) := rfl
  have hInt4 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (155536668683 : Int) * (155536668683 : Int) * (5543952436813528940335225 : Int) = (24191655305005312954489 : Int) * 2354559924235 * 2354559924235 := rfl
  have hBridge8 : (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogY) = N3.frac (24191655305005312954489) (5543952436813528940335225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P00LogY ^ 2) = (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogY) := pow_two q11EdgeS003G015082P00LogY
  have hBridge10 : (q11EdgeS003G015082P00LogY ^ 2) = N3.frac (24191655305005312954489) (5543952436813528940335225) := hBridge9.trans hBridge8
  have hInt11 : (5237179731073393739560365285619210507979982372964428692748159394367182453247095286764930719780299831666181522852012197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29034675332114763394188093340754716317279137736898721436143479732012222247712767669938003947907854271718195247909520787736153218519140593515869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8285675661927824537961055319089635359723011947900737036623240941266363164295882457790154036644479752808556511449 : Int) * (24191655305005312954489 : Int) * (29034675332114763394188093340754716317279137736898721436143479732012222247712767669938003947907854271718195247909520787736153218519140593515869140625 : Int) = (200444209582429664428577175275226209560323519925589062251561805858044743866955701159174068530585925562905196538787247917620113144444561 : Int) * 5237179731073393739560365285619210507979982372964428692748159394367182453247095286764930719780299831666181522852012197265625 * 5543952436813528940335225 := rfl
  have hBridge15 : (q11EdgeS003G015082P00LogP5 * (q11EdgeS003G015082P00LogY ^ 2)) = N3.frac (200444209582429664428577175275226209560323519925589062251561805858044743866955701159174068530585925562905196538787247917620113144444561) (29034675332114763394188093340754716317279137736898721436143479732012222247712767669938003947907854271718195247909520787736153218519140593515869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29034675332114763394188093340754716317279137736898721436143479732012222247712767669938003947907854271718195247909520787736153218519140593515869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29034675332114763394188093340754716317279137736898721436143479732012222247712767669938003947907854271718195247909520787736153218519140593515869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (200444209582429664428577175275226209560323519925589062251561805858044743866955701159174068530585925562905196538787247917620113144444561 : Int) * 29034675332114763394188093340754716317279137736898721436143479732012222247712767669938003947907854271718195247909520787736153218519140593515869140625 = (200444209582429664428577175275226209560323519925589062251561805858044743866955701159174068530585925562905196538787247917620113144444561 : Int) * 29034675332114763394188093340754716317279137736898721436143479732012222247712767669938003947907854271718195247909520787736153218519140593515869140625 := rfl
  have hBridge19 : (q11EdgeS003G015082P00LogP5 * (q11EdgeS003G015082P00LogY ^ 2)) = q11EdgeS003G015082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P00LogY ^ 2) 5 q11EdgeS003G015082P00LogP5 q11EdgeS003G015082P00LogP6 q11EdgeS003G015082P00LogP5_exact hBridge19
def q11EdgeS003G015082P00LogPositive : QI := ⟨((1669720897513 : Rat) / 1099511627776), ((1669720897515 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G015082P00LogPositive_exact : logPos q11EdgeS003G015082P00LogArgument q11EdgeS003G015082P00LogK = q11EdgeS003G015082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G015082P00LogArgument q11EdgeS003G015082P00LogK q11EdgeS003G015082P00LogDown q11EdgeS003G015082P00LogUp q11EdgeS003G015082P00LogY q11EdgeS003G015082P00LogH0 q11EdgeS003G015082P00LogP6 q11EdgeS003G015082P00LogPositive
    q11EdgeS003G015082P00LogDown_exact q11EdgeS003G015082P00LogUp_exact q11EdgeS003G015082P00LogY_exact q11EdgeS003G015082P00LogH0_exact q11EdgeS003G015082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P00LogDown = N3.frac (1255048296459) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G015082P00LogUp = N3.frac (313762074115) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G015082P00LogY = N3.frac (155536668683) (2354559924235) := rfl
  have hBridge7 : q11EdgeS003G015082P00LogH0 = N3.frac (330423496866217119549833574802118308980172466118749386010174979262793010980564533295815526172880494809713148832836401244084692) (329942323057623805592303012994010262002738889496759007643134041845132494554567003066190635346158889394969435939676768427734375) := rfl
  have hBridge8 : q11EdgeS003G015082P00LogP6 = N3.frac (200444209582429664428577175275226209560323519925589062251561805858044743866955701159174068530585925562905196538787247917620113144444561) (29034675332114763394188093340754716317279137736898721436143479732012222247712767669938003947907854271718195247909520787736153218519140593515869140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1255048296459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255048296458 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G015082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2354559924235 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2354559924234 rfl
  have hInt15 : (0 : Int) * 2354559924235 ≤ (155536668683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155536668683 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G015082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (329942323057623805592303012994010262002738889496759007643134041845132494554567003066190635346158889394969435939676768427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (776868971180478601234545351574339023009981379015976926314271475484824485981937832812760835050718387612090980076266017899595890072705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (155536668683 : Int) * (330423496866217119549833574802118308980172466118749386010174979262793010980564533295815526172880494809713148832836401244084692 : Int) * (776868971180478601234545351574339023009981379015976926314271475484824485981937832812760835050718387612090980076266017899595890072705078125 : Int) = (51392969957159100898965066831786572710417308478910966186174261016453432138092046767531781524638628500971455160281543491443249753196100636 : Int) * 2354559924235 * 329942323057623805592303012994010262002738889496759007643134041845132494554567003066190635346158889394969435939676768427734375 := rfl
  have hBridge21 : (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogH0) = N3.frac (51392969957159100898965066831786572710417308478910966186174261016453432138092046767531781524638628500971455160281543491443249753196100636) (776868971180478601234545351574339023009981379015976926314271475484824485981937832812760835050718387612090980076266017899595890072705078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (776868971180478601234545351574339023009981379015976926314271475484824485981937832812760835050718387612090980076266017899595890072705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (776868971180478601234545351574339023009981379015976926314271475484824485981937832812760835050718387612090980076266017899595890072705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (51392969957159100898965066831786572710417308478910966186174261016453432138092046767531781524638628500971455160281543491443249753196100636 : Int) * (776868971180478601234545351574339023009981379015976926314271475484824485981937832812760835050718387612090980076266017899595890072705078125 : Int) = (102785939914318201797930133663573145420834616957821932372348522032906864276184093535063563049277257001942910320563086982886499506392201272 : Int) * 1 * 776868971180478601234545351574339023009981379015976926314271475484824485981937832812760835050718387612090980076266017899595890072705078125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogH0)) = N3.frac (102785939914318201797930133663573145420834616957821932372348522032906864276184093535063563049277257001942910320563086982886499506392201272) (776868971180478601234545351574339023009981379015976926314271475484824485981937832812760835050718387612090980076266017899595890072705078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (29034675332114763394188093340754716317279137736898721436143479732012222247712767669938003947907854271718195247909520787736153218519140593515869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (68363882950171960759744468495746532889731684771138382908554362028395956119668555646971384062733048240778214906188778308107194439366779074766037776020174560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (155536668683 : Int) * (200444209582429664428577175275226209560323519925589062251561805858044743866955701159174068530585925562905196538787247917620113144444561 : Int) * (68363882950171960759744468495746532889731684771138382908554362028395956119668555646971384062733048240778214906188778308107194439366779074766037776020174560546875 : Int) = (31176424615248176494378478627878878294261966420958694789029830597039873857024285123032416142966879756140485828992350537988261216004447006318383163 : Int) * 2354559924235 * 29034675332114763394188093340754716317279137736898721436143479732012222247712767669938003947907854271718195247909520787736153218519140593515869140625 := rfl
  have hBridge31 : (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogP6) = N3.frac (31176424615248176494378478627878878294261966420958694789029830597039873857024285123032416142966879756140485828992350537988261216004447006318383163) (68363882950171960759744468495746532889731684771138382908554362028395956119668555646971384062733048240778214906188778308107194439366779074766037776020174560546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2354559924235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (155536668683 : Int) * (155536668683 : Int) * (5543952436813528940335225 : Int) = (24191655305005312954489 : Int) * 2354559924235 * 2354559924235 := rfl
  have hBridge36 : (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogY) = N3.frac (24191655305005312954489) (5543952436813528940335225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G015082P00LogY ^ 2) = (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogY) := pow_two q11EdgeS003G015082P00LogY
  have hBridge38 : (q11EdgeS003G015082P00LogY ^ 2) = N3.frac (24191655305005312954489) (5543952436813528940335225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5543952436813528940335225 - (24191655305005312954489 : Int) * 1) * (5543952436813528940335225 : Int) = (5519760781508523627380736 : Int) * 1 * 5543952436813528940335225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G015082P00LogY ^ 2)) = N3.frac (5519760781508523627380736) (5543952436813528940335225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (68363882950171960759744468495746532889731684771138382908554362028395956119668555646971384062733048240778214906188778308107194439366779074766037776020174560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5543952436813528940335225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (68065569515760020367117762674491135330262868039974056199918049504869987650554916182542031624937291051652625173758543568150444336532878908873045023129600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5519760781508523627380736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (31176424615248176494378478627878878294261966420958694789029830597039873857024285123032416142966879756140485828992350537988261216004447006318383163 : Int) * 5543952436813528940335225 * (68065569515760020367117762674491135330262868039974056199918049504869987650554916182542031624937291051652625173758543568150444336532878908873045023129600000000000 : Int) = (31176424615248176494378478627878878294261966420958694789029830597039873857024285123032416142966879756140485828992350537988261216004447006318383163 : Int) * 68363882950171960759744468495746532889731684771138382908554362028395956119668555646971384062733048240778214906188778308107194439366779074766037776020174560546875 * (5519760781508523627380736 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogP6) / ((1 : Rat) - (q11EdgeS003G015082P00LogY ^ 2))) = N3.frac (31176424615248176494378478627878878294261966420958694789029830597039873857024285123032416142966879756140485828992350537988261216004447006318383163) (68065569515760020367117762674491135330262868039974056199918049504869987650554916182542031624937291051652625173758543568150444336532878908873045023129600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (68065569515760020367117762674491135330262868039974056199918049504869987650554916182542031624937291051652625173758543568150444336532878908873045023129600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (34032784757880010183558881337245567665131434019987028099959024752434993825277458091271015812468645525826312586879271784075222168266439454436522511564800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (31176424615248176494378478627878878294261966420958694789029830597039873857024285123032416142966879756140485828992350537988261216004447006318383163 : Int) * (34032784757880010183558881337245567665131434019987028099959024752434993825277458091271015812468645525826312586879271784075222168266439454436522511564800000000000 : Int) = (31176424615248176494378478627878878294261966420958694789029830597039873857024285123032416142966879756140485828992350537988261216004447006318383163 : Int) * 1 * 68065569515760020367117762674491135330262868039974056199918049504869987650554916182542031624937291051652625173758543568150444336532878908873045023129600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogP6) / ((1 : Rat) - (q11EdgeS003G015082P00LogY ^ 2)))) = N3.frac (31176424615248176494378478627878878294261966420958694789029830597039873857024285123032416142966879756140485828992350537988261216004447006318383163) (34032784757880010183558881337245567665131434019987028099959024752434993825277458091271015812468645525826312586879271784075222168266439454436522511564800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G015082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G015082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G015082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G015082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((313762074115 : Int) * 1099511627776 - (1255048296459 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G015082P00LogUp - q11EdgeS003G015082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1255048296459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1255048296459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1255048296459 : Int) = (1 : Int) * 1099511627776 * (1255048296459 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G015082P00LogUp - q11EdgeS003G015082P00LogDown) / q11EdgeS003G015082P00LogDown) = N3.frac (1) (1255048296459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (776868971180478601234545351574339023009981379015976926314271475484824485981937832812760835050718387612090980076266017899595890072705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (34032784757880010183558881337245567665131434019987028099959024752434993825277458091271015812468645525826312586879271784075222168266439454436522511564800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (714688479915480213854736508082156920967760114419727590099139519801134870330826619916691332061841556042352564324464707465579665533595228543166972742860800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((102785939914318201797930133663573145420834616957821932372348522032906864276184093535063563049277257001942910320563086982886499506392201272 : Int) * 34032784757880010183558881337245567665131434019987028099959024752434993825277458091271015812468645525826312586879271784075222168266439454436522511564800000000000 - (31176424615248176494378478627878878294261966420958694789029830597039873857024285123032416142966879756140485828992350537988261216004447006318383163 : Int) * 776868971180478601234545351574339023009981379015976926314271475484824485981937832812760835050718387612090980076266017899595890072705078125) * (714688479915480213854736508082156920967760114419727590099139519801134870330826619916691332061841556042352564324464707465579665533595228543166972742860800000000000 : Int) = (94558966671590210236354064388943302045559547882002233726708137296199826545782897277736035240468478883945952426993962031375712448709263668061873837182399761869609 : Int) * 776868971180478601234545351574339023009981379015976926314271475484824485981937832812760835050718387612090980076266017899595890072705078125 * 34032784757880010183558881337245567665131434019987028099959024752434993825277458091271015812468645525826312586879271784075222168266439454436522511564800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogP6) / ((1 : Rat) - (q11EdgeS003G015082P00LogY ^ 2))))) = N3.frac (94558966671590210236354064388943302045559547882002233726708137296199826545782897277736035240468478883945952426993962031375712448709263668061873837182399761869609) (714688479915480213854736508082156920967760114419727590099139519801134870330826619916691332061841556042352564324464707465579665533595228543166972742860800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G015082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (714688479915480213854736508082156920967760114419727590099139519801134870330826619916691332061841556042352564324464707465579665533595228543166972742860800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (6979379686674611463425161211739813681325782367380152247061909373057957718074478710123938789666421445726099260981100658843551421226515903741864968192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((94558966671590210236354064388943302045559547882002233726708137296199826545782897277736035240468478883945952426993962031375712448709263668061873837182399761869609 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 714688479915480213854736508082156920967760114419727590099139519801134870330826619916691332061841556042352564324464707465579665533595228543166972742860800000000000) * (6979379686674611463425161211739813681325782367380152247061909373057957718074478710123938789666421445726099260981100658843551421226515903741864968192000000000000000000000 : Int) = (10598902112653971010164522085345658074572950127647521184745199923275881514899782237855416683827642232691237879252581066254787786308979598723730136708603305216312506518753 : Int) * 714688479915480213854736508082156920967760114419727590099139519801134870330826619916691332061841556042352564324464707465579665533595228543166972742860800000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogP6) / ((1 : Rat) - (q11EdgeS003G015082P00LogY ^ 2))))) + ((q11EdgeS003G015082P00LogK : Rat) * L2.lo)) = N3.frac (10598902112653971010164522085345658074572950127647521184745199923275881514899782237855416683827642232691237879252581066254787786308979598723730136708603305216312506518753) (6979379686674611463425161211739813681325782367380152247061909373057957718074478710123938789666421445726099260981100658843551421226515903741864968192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (776868971180478601234545351574339023009981379015976926314271475484824485981937832812760835050718387612090980076266017899595890072705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34032784757880010183558881337245567665131434019987028099959024752434993825277458091271015812468645525826312586879271784075222168266439454436522511564800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (142937695983096042770947301616431384193552022883945518019827903960226974066165323983338266412368311208470512864892941493115933106719045708633394548572160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((102785939914318201797930133663573145420834616957821932372348522032906864276184093535063563049277257001942910320563086982886499506392201272 : Int) * 34032784757880010183558881337245567665131434019987028099959024752434993825277458091271015812468645525826312586879271784075222168266439454436522511564800000000000 + (31176424615248176494378478627878878294261966420958694789029830597039873857024285123032416142966879756140485828992350537988261216004447006318383163 : Int) * 776868971180478601234545351574339023009981379015976926314271475484824485981937832812760835050718387612090980076266017899595890072705078125) * (142937695983096042770947301616431384193552022883945518019827903960226974066165323983338266412368311208470512864892941493115933106719045708633394548572160000000000 : Int) = (18911793334318303929237580962471213188332383758978118545859563512276193159733594590487606052088729249084791407188743986356106025486371835006589204791333026792491 : Int) * 776868971180478601234545351574339023009981379015976926314271475484824485981937832812760835050718387612090980076266017899595890072705078125 * 34032784757880010183558881337245567665131434019987028099959024752434993825277458091271015812468645525826312586879271784075222168266439454436522511564800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogP6) / ((1 : Rat) - (q11EdgeS003G015082P00LogY ^ 2))))) = N3.frac (18911793334318303929237580962471213188332383758978118545859563512276193159733594590487606052088729249084791407188743986356106025486371835006589204791333026792491) (142937695983096042770947301616431384193552022883945518019827903960226974066165323983338266412368311208470512864892941493115933106719045708633394548572160000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (142937695983096042770947301616431384193552022883945518019827903960226974066165323983338266412368311208470512864892941493115933106719045708633394548572160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1255048296459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (142937695983096042770947301616431384193552022883945518019827903960226974066165323983338266412368311208470512864892941493115933106719045708633394548572160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((18911793334318303929237580962471213188332383758978118545859563512276193159733594590487606052088729249084791407188743986356106025486371835006589204791333026792491 : Int) * 1255048296459 + (1 : Int) * 142937695983096042770947301616431384193552022883945518019827903960226974066165323983338266412368311208470512864892941493115933106719045708633394548572160000000000) * (142937695983096042770947301616431384193552022883945518019827903960226974066165323983338266412368311208470512864892941493115933106719045708633394548572160000000000 : Int) = (18911793334432194124847089557020297263355423186106249498544537645524548071486912543736627780127502103800950928506283221977794350015008932290114474049573026792491 : Int) * 142937695983096042770947301616431384193552022883945518019827903960226974066165323983338266412368311208470512864892941493115933106719045708633394548572160000000000 * 1255048296459 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogP6) / ((1 : Rat) - (q11EdgeS003G015082P00LogY ^ 2))))) + ((q11EdgeS003G015082P00LogUp - q11EdgeS003G015082P00LogDown) / q11EdgeS003G015082P00LogDown)) = N3.frac (18911793334432194124847089557020297263355423186106249498544537645524548071486912543736627780127502103800950928506283221977794350015008932290114474049573026792491) (142937695983096042770947301616431384193552022883945518019827903960226974066165323983338266412368311208470512864892941493115933106719045708633394548572160000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G015082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (142937695983096042770947301616431384193552022883945518019827903960226974066165323983338266412368311208470512864892941493115933106719045708633394548572160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (6979379686674611463425161211739813681325782367380152247061909373057957718074478710123938789666421445726099260981100658843551421226515903741864968192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((18911793334432194124847089557020297263355423186106249498544537645524548071486912543736627780127502103800950928506283221977794350015008932290114474049573026792491 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 142937695983096042770947301616431384193552022883945518019827903960226974066165323983338266412368311208470512864892941493115933106719045708633394548572160000000000) * (6979379686674611463425161211739813681325782367380152247061909373057957718074478710123938789666421445726099260981100658843551421226515903741864968192000000000000000000000 : Int) = (10598902112659544842091384979447114565773409513044916962166587336950318712085816851923281658445129389672606872218021859131721032695842005054978748663023772298140435673887 : Int) * 142937695983096042770947301616431384193552022883945518019827903960226974066165323983338266412368311208470512864892941493115933106719045708633394548572160000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogP6) / ((1 : Rat) - (q11EdgeS003G015082P00LogY ^ 2))))) + ((q11EdgeS003G015082P00LogUp - q11EdgeS003G015082P00LogDown) / q11EdgeS003G015082P00LogDown)) + ((q11EdgeS003G015082P00LogK : Rat) * L2.hi)) = N3.frac (10598902112659544842091384979447114565773409513044916962166587336950318712085816851923281658445129389672606872218021859131721032695842005054978748663023772298140435673887) (6979379686674611463425161211739813681325782367380152247061909373057957718074478710123938789666421445726099260981100658843551421226515903741864968192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (6979379686674611463425161211739813681325782367380152247061909373057957718074478710123938789666421445726099260981100658843551421226515903741864968192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1669720897513 : Int) * 6979379686674611463425161211739813681325782367380152247061909373057957718074478710123938789666421445726099260981100658843551421226515903741864968192000000000000000000000 ≤ (10598902112653971010164522085345658074572950127647521184745199923275881514899782237855416683827642232691237879252581066254787786308979598723730136708603305216312506518753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4320013715490168050590172968940488699295294983843751785814492378644351804587570025586699253812445815546133392349123175324951408468724969023994195345515830740722099683328 rfl
  have hInt114 : (10598902112653971010164522085345658074572950127647521184745199923275881514899782237855416683827642232691237879252581066254787786308979598723730136708603305216312506518753 : Int) * 1099511627776 < ((1669720897513 : Int)+1) * 6979379686674611463425161211739813681325782367380152247061909373057957718074478710123938789666421445726099260981100658843551421226515903741864968192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2659365971184443412834988242799324982030487383536400461247416994413605913486908684537239535853975630179965868631977483518600012757790934717870772846484169259277900316671 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogP6) / ((1 : Rat) - (q11EdgeS003G015082P00LogY ^ 2))))) + ((q11EdgeS003G015082P00LogK : Rat) * L2.lo))) = N3.frac (1669720897513) 1099511627776 := root129_rdn_cert (1669720897513 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (6979379686674611463425161211739813681325782367380152247061909373057957718074478710123938789666421445726099260981100658843551421226515903741864968192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1669720897515 : Int)-1) * 6979379686674611463425161211739813681325782367380152247061909373057957718074478710123938789666421445726099260981100658843551421226515903741864968192000000000000000000000 < (10598902112659544842091384979447114565773409513044916962166587336950318712085816851923281658445129389672606872218021859131721032695842005054978748663023772298140435673887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3469127043670415861831747289459194175236668480362262624251707004286399294951258490112987391505488330145733620836962294192554993853698649827549707024366805641314867085311 rfl
  have hInt118 : (10598902112659544842091384979447114565773409513044916962166587336950318712085816851923281658445129389672606872218021859131721032695842005054978748663023772298140435673887 : Int) * 1099511627776 ≤ (1669720897515 : Int) * 6979379686674611463425161211739813681325782367380152247061909373057957718074478710123938789666421445726099260981100658843551421226515903741864968192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3510252643004195601593413922280619506089113887017889622810202368771558423123220220010951398160933115580365640144138364650996427372817253914315261167633194358685132914688 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogP6) / ((1 : Rat) - (q11EdgeS003G015082P00LogY ^ 2))))) + ((q11EdgeS003G015082P00LogUp - q11EdgeS003G015082P00LogDown) / q11EdgeS003G015082P00LogDown)) + ((q11EdgeS003G015082P00LogK : Rat) * L2.hi))) = N3.frac (1669720897515) 1099511627776 := root129_rup_cert (1669720897515 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G015082P00LogPositive.lo = N3.frac (1669720897513) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G015082P00LogPositive.hi = N3.frac (1669720897515) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1669720897513 : Int) * 1099511627776 = (1669720897513 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogP6) / ((1 : Rat) - (q11EdgeS003G015082P00LogY ^ 2))))) + ((q11EdgeS003G015082P00LogK : Rat) * L2.lo))) = q11EdgeS003G015082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1669720897515 : Int) * 1099511627776 = (1669720897515 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082P00LogY * q11EdgeS003G015082P00LogP6) / ((1 : Rat) - (q11EdgeS003G015082P00LogY ^ 2))))) + ((q11EdgeS003G015082P00LogUp - q11EdgeS003G015082P00LogDown) / q11EdgeS003G015082P00LogDown)) + ((q11EdgeS003G015082P00LogK : Rat) * L2.hi))) = q11EdgeS003G015082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G015082P00LogValue : QI := ⟨((1669720897513 : Rat) / 1099511627776), ((1669720897515 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G015082P00LogValue_exact : logI q11EdgeS003G015082P00LogArgument = q11EdgeS003G015082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G015082P00LogArgument q11EdgeS003G015082P00LogK q11EdgeS003G015082P00LogPositive q11EdgeS003G015082P00LogValue q11EdgeS003G015082P00LogK_exact q11EdgeS003G015082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P00LogArgument = N3.frac (117556805101909185549612523593610101878018161) (25747031906735761170500941393434354025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25747031906735761170500941393434354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25747031906735761170500941393434354024999999 rfl
  have hInt7 : (0 : Int) * 25747031906735761170500941393434354025000000 < (117556805101909185549612523593610101878018161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117556805101909185549612523593610101878018160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G015082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082P00LogPositive.lo = N3.frac (1669720897513) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G015082P00LogPositive.hi = N3.frac (1669720897515) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G015082P00LogValue.lo = N3.frac (1669720897513) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G015082P00LogValue.hi = N3.frac (1669720897515) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1669720897513 : Int) * 1099511627776 = (1669720897513 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G015082P00LogPositive.lo = q11EdgeS003G015082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1669720897515 : Int) * 1099511627776 = (1669720897515 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G015082P00LogPositive.hi = q11EdgeS003G015082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G015082P00AtanMagnitude : Rat := ((10752323841656657510631 : Rat) / 1394394888850000000000)
def q11EdgeS003G015082P00AtanReduced : Rat := ((1394394888850000000000 : Rat) / 10752323841656657510631)
def q11EdgeS003G015082P00AtanRatio : Rat := ((-5174744286256657510631 : Rat) / 44403690255476630042524)
def q11EdgeS003G015082P00AtanDown : Rat := ((-128135555419 : Rat) / 1099511627776)
def q11EdgeS003G015082P00AtanUp : Rat := ((-64067777709 : Rat) / 549755813888)
def q11EdgeS003G015082P00AtanIndex : Nat := 1
theorem q11EdgeS003G015082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G015082P00AtanArgument = q11EdgeS003G015082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G015082P00AtanArgument = N3.frac (10752323841656657510631) (1394394888850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt5 : (0 : Int) * 1394394888850000000000 ≤ (10752323841656657510631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10752323841656657510631 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G015082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G015082P00AtanMagnitude = N3.frac (10752323841656657510631) (1394394888850000000000) := rfl
  have hInt8 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10752323841656657510631 : Int) * 1394394888850000000000 = (10752323841656657510631 : Int) * 1394394888850000000000 := rfl
  have hBridge11 : q11EdgeS003G015082P00AtanArgument = q11EdgeS003G015082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G015082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G015082P00AtanMagnitude = q11EdgeS003G015082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G015082P00AtanMagnitude = N3.frac (10752323841656657510631) (1394394888850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt5 : (1 : Int) * 1394394888850000000000 < (10752323841656657510631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9357928952806657510630 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G015082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10752323841656657510631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10752323841656657510631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1394394888850000000000 * (10752323841656657510631 : Int) = (1394394888850000000000 : Int) * 1 * (10752323841656657510631 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G015082P00AtanMagnitude) = N3.frac (1394394888850000000000) (10752323841656657510631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G015082P00AtanReduced = N3.frac (1394394888850000000000) (10752323841656657510631) := rfl
  have hInt14 : (10752323841656657510631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10752323841656657510631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1394394888850000000000 : Int) * 10752323841656657510631 = (1394394888850000000000 : Int) * 10752323841656657510631 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G015082P00AtanMagnitude) = q11EdgeS003G015082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G015082P00AtanIndex_exact : atIdx q11EdgeS003G015082P00AtanReduced = q11EdgeS003G015082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G015082P00AtanReduced = N3.frac (1394394888850000000000) (10752323841656657510631) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (10752323841656657510631 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10752323841656657510630 rfl
  have hInt12 : (1 : Int) * 10752323841656657510631 ≤ (1394394888850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 402835269143342489369 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G015082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (10752323841656657510631 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10752323841656657510630 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1394394888850000000000 : Int) * 8 < (3 : Int) * 10752323841656657510631 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21101812414169972531892 rfl
  have hBridge25 : q11EdgeS003G015082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G015082P00AtanIndex]
theorem q11EdgeS003G015082P00AtanRatio_exact : (q11EdgeS003G015082P00AtanReduced - (q11EdgeS003G015082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G015082P00AtanReduced * ((q11EdgeS003G015082P00AtanIndex : Rat) / 4)) = q11EdgeS003G015082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G015082P00AtanReduced = N3.frac (1394394888850000000000) (10752323841656657510631) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G015082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G015082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G015082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G015082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10752323841656657510631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43009295366626630042524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1394394888850000000000 : Int) * 4 - (1 : Int) * 10752323841656657510631) * (43009295366626630042524 : Int) = (-5174744286256657510631 : Int) * 10752323841656657510631 * 4 := rfl
  have hBridge16 : (q11EdgeS003G015082P00AtanReduced - ((q11EdgeS003G015082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5174744286256657510631) (43009295366626630042524) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10752323841656657510631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10752323841656657510631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1394394888850000000000 : Int) * (1 : Int) * (10752323841656657510631 : Int) = (348598722212500000000 : Int) * 10752323841656657510631 * 4 := rfl
  have hBridge22 : (q11EdgeS003G015082P00AtanReduced * ((q11EdgeS003G015082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (348598722212500000000) (10752323841656657510631) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10752323841656657510631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10752323841656657510631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 10752323841656657510631 + (348598722212500000000 : Int) * 1) * (10752323841656657510631 : Int) = (11100922563869157510631 : Int) * 1 * 10752323841656657510631 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G015082P00AtanReduced * ((q11EdgeS003G015082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11100922563869157510631) (10752323841656657510631) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (43009295366626630042524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10752323841656657510631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44403690255476630042524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11100922563869157510631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-5174744286256657510631 : Int) * 10752323841656657510631 * (44403690255476630042524 : Int) = (-5174744286256657510631 : Int) * 43009295366626630042524 * (11100922563869157510631 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G015082P00AtanReduced - ((q11EdgeS003G015082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082P00AtanReduced * ((q11EdgeS003G015082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5174744286256657510631) (44403690255476630042524) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G015082P00AtanRatio = N3.frac (-5174744286256657510631) (44403690255476630042524) := rfl
  have hInt35 : (44403690255476630042524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (44403690255476630042524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-5174744286256657510631 : Int) * 44403690255476630042524 = (-5174744286256657510631 : Int) * 44403690255476630042524 := rfl
  have hBridge38 : ((q11EdgeS003G015082P00AtanReduced - ((q11EdgeS003G015082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082P00AtanReduced * ((q11EdgeS003G015082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G015082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G015082P00AtanDown_exact : rdn q11EdgeS003G015082P00AtanRatio = q11EdgeS003G015082P00AtanDown := by
  have hBridge1 : q11EdgeS003G015082P00AtanRatio = N3.frac (-5174744286256657510631) (44403690255476630042524) := rfl
  have hInt2 : 0 < (44403690255476630042524 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-128135555419 : Int) * 44403690255476630042524 ≤ (-5174744286256657510631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32123191842367493750900 rfl
  have hInt4 : (-5174744286256657510631 : Int) * 1099511627776 < ((-128135555419 : Int)+1) * 44403690255476630042524 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12280498413109136291623 rfl
  have hBridge5 : (rdn q11EdgeS003G015082P00AtanRatio) = N3.frac (-128135555419) 1099511627776 := root129_rdn_cert (-128135555419 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082P00AtanDown = N3.frac (-128135555419) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-128135555419 : Int) * 1099511627776 = (-128135555419 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G015082P00AtanRatio) = q11EdgeS003G015082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G015082P00AtanUp_exact : rup q11EdgeS003G015082P00AtanRatio = q11EdgeS003G015082P00AtanUp := by
  have hBridge1 : q11EdgeS003G015082P00AtanRatio = N3.frac (-5174744286256657510631) (44403690255476630042524) := rfl
  have hInt2 : 0 < (44403690255476630042524 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-128135555418 : Int)-1) * 44403690255476630042524 < (-5174744286256657510631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32123191842367493750899 rfl
  have hInt4 : (-5174744286256657510631 : Int) * 1099511627776 ≤ (-128135555418 : Int) * 44403690255476630042524 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12280498413109136291624 rfl
  have hBridge5 : (rup q11EdgeS003G015082P00AtanRatio) = N3.frac (-128135555418) 1099511627776 := root129_rup_cert (-128135555418 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082P00AtanUp = N3.frac (-64067777709) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-128135555418 : Int) * 549755813888 = (-64067777709 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G015082P00AtanRatio) = q11EdgeS003G015082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G015082P00AtanH0 : Rat := ((8907316681351530947108728141464430516450070114480287511809379809849309582854960467459272997837324877804630471600013595163613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G015082P00AtanH1 : Rat := ((2447154518926915792388729350769718772984488155394962469581041873342761712371687843169377203306137307 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G015082P00AtanH2 : Rat := ((1212671077865063525816311436745679579133357661512569201060395477330050942893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G015082P00AtanH3 : Rat := ((143177271110601064202957888091126460831514024407375 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G015082P00AtanH4 : Rat := ((13150415530698100339377887 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G015082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082P00AtanP1 : Rat := ((16418720562535620265561 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G015082P00AtanP2 : Rat := ((269574384910629994779467471399443636162644721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G015082P00AtanP3 : Rat := ((4426066496665052731293870097131782555084792829692540430450114753481 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G015082P00AtanP4 : Rat := ((72670348999944496618443306293138226537440747922950901549760217169576475491344417269167841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G015082P00AtanP5 : Rat := ((1193154153412028555117735403519443669765646030189277349903279164866557652957467220413766224390473115413901023801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G015082P00AtanP6 : Rat := ((19590064632900853240548473469583933510035966109509216490102544492670614826721771074453485125896940842362613405550754764961261401617361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G015082P00AtanH6_exact : hsum (-q11EdgeS003G015082P00AtanDown ^ 2) 6 0 = q11EdgeS003G015082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G015082P00AtanDown = N3.frac (-128135555419) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-128135555419 : Int) * (-128135555419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16418720562535620265561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanDown) = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P00AtanDown ^ 2) = (q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanDown) := pow_two q11EdgeS003G015082P00AtanDown
  have hBridge8 : (q11EdgeS003G015082P00AtanDown ^ 2) = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P00AtanDown ^ 2)) = N3.frac (-16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G015082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G015082P00AtanH5_exact : hsum (-q11EdgeS003G015082P00AtanDown ^ 2) 5 1 = q11EdgeS003G015082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G015082P00AtanDown = N3.frac (-128135555419) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-128135555419 : Int) * (-128135555419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16418720562535620265561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanDown) = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P00AtanDown ^ 2) = (q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanDown) := pow_two q11EdgeS003G015082P00AtanDown
  have hBridge8 : (q11EdgeS003G015082P00AtanDown ^ 2) = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P00AtanDown ^ 2)) = N3.frac (-16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16418720562535620265561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P00AtanDown ^ 2)) * q11EdgeS003G015082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082P00AtanDown ^ 2)) * q11EdgeS003G015082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082P00AtanDown ^ 2)) * q11EdgeS003G015082P00AtanH6)) = q11EdgeS003G015082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P00AtanDown ^ 2) 5 0 q11EdgeS003G015082P00AtanH6 q11EdgeS003G015082P00AtanH5 q11EdgeS003G015082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d6daff655a7dd833 : q11EdgeS003G015082P00AtanH4 = N3.frac (13150415530698100339377887) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G015082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P00AtanH4_exact : hsum (-q11EdgeS003G015082P00AtanDown ^ 2) 4 2 = q11EdgeS003G015082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G015082P00AtanDown = N3.frac (-128135555419) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-128135555419 : Int) * (-128135555419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16418720562535620265561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanDown) = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P00AtanDown ^ 2) = (q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanDown) := pow_two q11EdgeS003G015082P00AtanDown
  have hBridge8 : (q11EdgeS003G015082P00AtanDown ^ 2) = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P00AtanDown ^ 2)) = N3.frac (-16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P00AtanH4 = N3.frac (13150415530698100339377887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d6daff655a7dd833
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16418720562535620265561 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16418720562535620265561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P00AtanDown ^ 2)) * q11EdgeS003G015082P00AtanH5) = N3.frac (-16418720562535620265561) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16418720562535620265561 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13150415530698100339377887 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082P00AtanDown ^ 2)) * q11EdgeS003G015082P00AtanH5)) = N3.frac (13150415530698100339377887) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13150415530698100339377887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13150415530698100339377887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082P00AtanDown ^ 2)) * q11EdgeS003G015082P00AtanH5)) = q11EdgeS003G015082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P00AtanDown ^ 2) 4 1 q11EdgeS003G015082P00AtanH5 q11EdgeS003G015082P00AtanH4 q11EdgeS003G015082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_520c9e766589ea67 : q11EdgeS003G015082P00AtanH3 = N3.frac (143177271110601064202957888091126460831514024407375) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G015082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P00AtanH3_exact : hsum (-q11EdgeS003G015082P00AtanDown ^ 2) 3 3 = q11EdgeS003G015082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G015082P00AtanDown = N3.frac (-128135555419) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-128135555419 : Int) * (-128135555419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16418720562535620265561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanDown) = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P00AtanDown ^ 2) = (q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanDown) := pow_two q11EdgeS003G015082P00AtanDown
  have hBridge8 : (q11EdgeS003G015082P00AtanDown ^ 2) = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P00AtanDown ^ 2)) = N3.frac (-16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P00AtanH3 = N3.frac (143177271110601064202957888091126460831514024407375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_520c9e766589ea67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P00AtanH4 = N3.frac (13150415530698100339377887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d6daff655a7dd833
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16418720562535620265561 : Int) * (13150415530698100339377887 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-215912997879760671315272906826508302060471049607 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P00AtanDown ^ 2)) * q11EdgeS003G015082P00AtanH4) = N3.frac (-215912997879760671315272906826508302060471049607) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-215912997879760671315272906826508302060471049607 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143177271110601064202957888091126460831514024407375 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082P00AtanDown ^ 2)) * q11EdgeS003G015082P00AtanH4)) = N3.frac (143177271110601064202957888091126460831514024407375) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143177271110601064202957888091126460831514024407375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143177271110601064202957888091126460831514024407375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082P00AtanDown ^ 2)) * q11EdgeS003G015082P00AtanH4)) = q11EdgeS003G015082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P00AtanDown ^ 2) 3 2 q11EdgeS003G015082P00AtanH4 q11EdgeS003G015082P00AtanH3 q11EdgeS003G015082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a46535c96bfcaad3 : q11EdgeS003G015082P00AtanH2 = N3.frac (1212671077865063525816311436745679579133357661512569201060395477330050942893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G015082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P00AtanH2_exact : hsum (-q11EdgeS003G015082P00AtanDown ^ 2) 2 4 = q11EdgeS003G015082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G015082P00AtanDown = N3.frac (-128135555419) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-128135555419 : Int) * (-128135555419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16418720562535620265561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanDown) = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P00AtanDown ^ 2) = (q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanDown) := pow_two q11EdgeS003G015082P00AtanDown
  have hBridge8 : (q11EdgeS003G015082P00AtanDown ^ 2) = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P00AtanDown ^ 2)) = N3.frac (-16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P00AtanH2 = N3.frac (1212671077865063525816311436745679579133357661512569201060395477330050942893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a46535c96bfcaad3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P00AtanH3 = N3.frac (143177271110601064202957888091126460831514024407375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_520c9e766589ea67
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16418720562535620265561 : Int) * (143177271110601064202957888091126460831514024407375 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2350787605271362916982746253832590467017735804446947383575524033146912375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P00AtanDown ^ 2)) * q11EdgeS003G015082P00AtanH3) = N3.frac (-2350787605271362916982746253832590467017735804446947383575524033146912375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2350787605271362916982746253832590467017735804446947383575524033146912375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212671077865063525816311436745679579133357661512569201060395477330050942893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082P00AtanDown ^ 2)) * q11EdgeS003G015082P00AtanH3)) = N3.frac (1212671077865063525816311436745679579133357661512569201060395477330050942893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212671077865063525816311436745679579133357661512569201060395477330050942893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212671077865063525816311436745679579133357661512569201060395477330050942893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082P00AtanDown ^ 2)) * q11EdgeS003G015082P00AtanH3)) = q11EdgeS003G015082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P00AtanDown ^ 2) 2 3 q11EdgeS003G015082P00AtanH3 q11EdgeS003G015082P00AtanH2 q11EdgeS003G015082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7c33edf9394069a9 : q11EdgeS003G015082P00AtanH1 = N3.frac (2447154518926915792388729350769718772984488155394962469581041873342761712371687843169377203306137307) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G015082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P00AtanH1_exact : hsum (-q11EdgeS003G015082P00AtanDown ^ 2) 1 5 = q11EdgeS003G015082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G015082P00AtanDown = N3.frac (-128135555419) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-128135555419 : Int) * (-128135555419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16418720562535620265561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanDown) = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P00AtanDown ^ 2) = (q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanDown) := pow_two q11EdgeS003G015082P00AtanDown
  have hBridge8 : (q11EdgeS003G015082P00AtanDown ^ 2) = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P00AtanDown ^ 2)) = N3.frac (-16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P00AtanH1 = N3.frac (2447154518926915792388729350769718772984488155394962469581041873342761712371687843169377203306137307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7c33edf9394069a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P00AtanH2 = N3.frac (1212671077865063525816311436745679579133357661512569201060395477330050942893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a46535c96bfcaad3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16418720562535620265561 : Int) * (1212671077865063525816311436745679579133357661512569201060395477330050942893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-19910507561735352777520719856113919381635567926971479707791183691902070904951992107144007105607973 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P00AtanDown ^ 2)) * q11EdgeS003G015082P00AtanH2) = N3.frac (-19910507561735352777520719856113919381635567926971479707791183691902070904951992107144007105607973) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-19910507561735352777520719856113919381635567926971479707791183691902070904951992107144007105607973 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2447154518926915792388729350769718772984488155394962469581041873342761712371687843169377203306137307 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082P00AtanDown ^ 2)) * q11EdgeS003G015082P00AtanH2)) = N3.frac (2447154518926915792388729350769718772984488155394962469581041873342761712371687843169377203306137307) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2447154518926915792388729350769718772984488155394962469581041873342761712371687843169377203306137307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2447154518926915792388729350769718772984488155394962469581041873342761712371687843169377203306137307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082P00AtanDown ^ 2)) * q11EdgeS003G015082P00AtanH2)) = q11EdgeS003G015082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P00AtanDown ^ 2) 1 4 q11EdgeS003G015082P00AtanH2 q11EdgeS003G015082P00AtanH1 q11EdgeS003G015082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9e74a2871823d628 : q11EdgeS003G015082P00AtanH0 = N3.frac (8907316681351530947108728141464430516450070114480287511809379809849309582854960467459272997837324877804630471600013595163613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G015082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P00AtanH0_exact : hsum (-q11EdgeS003G015082P00AtanDown ^ 2) 0 6 = q11EdgeS003G015082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G015082P00AtanDown = N3.frac (-128135555419) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-128135555419 : Int) * (-128135555419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16418720562535620265561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanDown) = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P00AtanDown ^ 2) = (q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanDown) := pow_two q11EdgeS003G015082P00AtanDown
  have hBridge8 : (q11EdgeS003G015082P00AtanDown ^ 2) = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P00AtanDown ^ 2)) = N3.frac (-16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P00AtanH0 = N3.frac (8907316681351530947108728141464430516450070114480287511809379809849309582854960467459272997837324877804630471600013595163613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9e74a2871823d628
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P00AtanH1 = N3.frac (2447154518926915792388729350769718772984488155394962469581041873342761712371687843169377203306137307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7c33edf9394069a9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16418720562535620265561 : Int) * (2447154518926915792388729350769718772984488155394962469581041873342761712371687843169377203306137307 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-40179146219607316049031789526005628102360457672971960148854860564034427433394271932448151278352708120774019285556469384227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P00AtanDown ^ 2)) * q11EdgeS003G015082P00AtanH1) = N3.frac (-40179146219607316049031789526005628102360457672971960148854860564034427433394271932448151278352708120774019285556469384227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-40179146219607316049031789526005628102360457672971960148854860564034427433394271932448151278352708120774019285556469384227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8907316681351530947108728141464430516450070114480287511809379809849309582854960467459272997837324877804630471600013595163613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082P00AtanDown ^ 2)) * q11EdgeS003G015082P00AtanH1)) = N3.frac (8907316681351530947108728141464430516450070114480287511809379809849309582854960467459272997837324877804630471600013595163613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8907316681351530947108728141464430516450070114480287511809379809849309582854960467459272997837324877804630471600013595163613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8907316681351530947108728141464430516450070114480287511809379809849309582854960467459272997837324877804630471600013595163613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082P00AtanDown ^ 2)) * q11EdgeS003G015082P00AtanH1)) = q11EdgeS003G015082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P00AtanDown ^ 2) 0 5 q11EdgeS003G015082P00AtanH1 q11EdgeS003G015082P00AtanH0 q11EdgeS003G015082P00AtanH1_exact hBridge33
theorem q11EdgeS003G015082P00AtanP0_exact : (q11EdgeS003G015082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G015082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G015082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_df374aed1982c505 : q11EdgeS003G015082P00AtanP1 = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G015082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P00AtanP1_exact : (q11EdgeS003G015082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G015082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G015082P00AtanP1 = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_df374aed1982c505
  have hBridge2 : q11EdgeS003G015082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082P00AtanDown = N3.frac (-128135555419) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-128135555419 : Int) * (-128135555419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16418720562535620265561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanDown) = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P00AtanDown ^ 2) = (q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanDown) := pow_two q11EdgeS003G015082P00AtanDown
  have hBridge10 : (q11EdgeS003G015082P00AtanDown ^ 2) = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16418720562535620265561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16418720562535620265561 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P00AtanP0 * (q11EdgeS003G015082P00AtanDown ^ 2)) = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16418720562535620265561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16418720562535620265561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P00AtanP0 * (q11EdgeS003G015082P00AtanDown ^ 2)) = q11EdgeS003G015082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P00AtanDown ^ 2) 0 q11EdgeS003G015082P00AtanP0 q11EdgeS003G015082P00AtanP1 q11EdgeS003G015082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_df599e43ef47465e : q11EdgeS003G015082P00AtanP2 = N3.frac (269574384910629994779467471399443636162644721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G015082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P00AtanP2_exact : (q11EdgeS003G015082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G015082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G015082P00AtanP2 = N3.frac (269574384910629994779467471399443636162644721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_df599e43ef47465e
  have hBridge2 : q11EdgeS003G015082P00AtanP1 = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_df374aed1982c505
  have hBridge3 : q11EdgeS003G015082P00AtanDown = N3.frac (-128135555419) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-128135555419 : Int) * (-128135555419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16418720562535620265561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanDown) = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P00AtanDown ^ 2) = (q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanDown) := pow_two q11EdgeS003G015082P00AtanDown
  have hBridge10 : (q11EdgeS003G015082P00AtanDown ^ 2) = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16418720562535620265561 : Int) * (16418720562535620265561 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (269574384910629994779467471399443636162644721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P00AtanP1 * (q11EdgeS003G015082P00AtanDown ^ 2)) = N3.frac (269574384910629994779467471399443636162644721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (269574384910629994779467471399443636162644721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (269574384910629994779467471399443636162644721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P00AtanP1 * (q11EdgeS003G015082P00AtanDown ^ 2)) = q11EdgeS003G015082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P00AtanDown ^ 2) 1 q11EdgeS003G015082P00AtanP1 q11EdgeS003G015082P00AtanP2 q11EdgeS003G015082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_60b5ebba1af3cabb : q11EdgeS003G015082P00AtanP3 = N3.frac (4426066496665052731293870097131782555084792829692540430450114753481) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G015082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P00AtanP3_exact : (q11EdgeS003G015082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G015082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G015082P00AtanP3 = N3.frac (4426066496665052731293870097131782555084792829692540430450114753481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_60b5ebba1af3cabb
  have hBridge2 : q11EdgeS003G015082P00AtanP2 = N3.frac (269574384910629994779467471399443636162644721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_df599e43ef47465e
  have hBridge3 : q11EdgeS003G015082P00AtanDown = N3.frac (-128135555419) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-128135555419 : Int) * (-128135555419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16418720562535620265561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanDown) = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P00AtanDown ^ 2) = (q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanDown) := pow_two q11EdgeS003G015082P00AtanDown
  have hBridge10 : (q11EdgeS003G015082P00AtanDown ^ 2) = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (269574384910629994779467471399443636162644721 : Int) * (16418720562535620265561 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4426066496665052731293870097131782555084792829692540430450114753481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P00AtanP2 * (q11EdgeS003G015082P00AtanDown ^ 2)) = N3.frac (4426066496665052731293870097131782555084792829692540430450114753481) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4426066496665052731293870097131782555084792829692540430450114753481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4426066496665052731293870097131782555084792829692540430450114753481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P00AtanP2 * (q11EdgeS003G015082P00AtanDown ^ 2)) = q11EdgeS003G015082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P00AtanDown ^ 2) 2 q11EdgeS003G015082P00AtanP2 q11EdgeS003G015082P00AtanP3 q11EdgeS003G015082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a588a5c00b9e1094 : q11EdgeS003G015082P00AtanP4 = N3.frac (72670348999944496618443306293138226537440747922950901549760217169576475491344417269167841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G015082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P00AtanP4_exact : (q11EdgeS003G015082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G015082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G015082P00AtanP4 = N3.frac (72670348999944496618443306293138226537440747922950901549760217169576475491344417269167841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a588a5c00b9e1094
  have hBridge2 : q11EdgeS003G015082P00AtanP3 = N3.frac (4426066496665052731293870097131782555084792829692540430450114753481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_60b5ebba1af3cabb
  have hBridge3 : q11EdgeS003G015082P00AtanDown = N3.frac (-128135555419) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-128135555419 : Int) * (-128135555419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16418720562535620265561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanDown) = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P00AtanDown ^ 2) = (q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanDown) := pow_two q11EdgeS003G015082P00AtanDown
  have hBridge10 : (q11EdgeS003G015082P00AtanDown ^ 2) = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4426066496665052731293870097131782555084792829692540430450114753481 : Int) * (16418720562535620265561 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (72670348999944496618443306293138226537440747922950901549760217169576475491344417269167841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P00AtanP3 * (q11EdgeS003G015082P00AtanDown ^ 2)) = N3.frac (72670348999944496618443306293138226537440747922950901549760217169576475491344417269167841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72670348999944496618443306293138226537440747922950901549760217169576475491344417269167841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (72670348999944496618443306293138226537440747922950901549760217169576475491344417269167841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P00AtanP3 * (q11EdgeS003G015082P00AtanDown ^ 2)) = q11EdgeS003G015082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P00AtanDown ^ 2) 3 q11EdgeS003G015082P00AtanP3 q11EdgeS003G015082P00AtanP4 q11EdgeS003G015082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8f1d6de0e83da908 : q11EdgeS003G015082P00AtanP5 = N3.frac (1193154153412028555117735403519443669765646030189277349903279164866557652957467220413766224390473115413901023801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G015082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P00AtanP5_exact : (q11EdgeS003G015082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G015082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G015082P00AtanP5 = N3.frac (1193154153412028555117735403519443669765646030189277349903279164866557652957467220413766224390473115413901023801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8f1d6de0e83da908
  have hBridge2 : q11EdgeS003G015082P00AtanP4 = N3.frac (72670348999944496618443306293138226537440747922950901549760217169576475491344417269167841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a588a5c00b9e1094
  have hBridge3 : q11EdgeS003G015082P00AtanDown = N3.frac (-128135555419) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-128135555419 : Int) * (-128135555419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16418720562535620265561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanDown) = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P00AtanDown ^ 2) = (q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanDown) := pow_two q11EdgeS003G015082P00AtanDown
  have hBridge10 : (q11EdgeS003G015082P00AtanDown ^ 2) = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72670348999944496618443306293138226537440747922950901549760217169576475491344417269167841 : Int) * (16418720562535620265561 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1193154153412028555117735403519443669765646030189277349903279164866557652957467220413766224390473115413901023801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P00AtanP4 * (q11EdgeS003G015082P00AtanDown ^ 2)) = N3.frac (1193154153412028555117735403519443669765646030189277349903279164866557652957467220413766224390473115413901023801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1193154153412028555117735403519443669765646030189277349903279164866557652957467220413766224390473115413901023801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1193154153412028555117735403519443669765646030189277349903279164866557652957467220413766224390473115413901023801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P00AtanP4 * (q11EdgeS003G015082P00AtanDown ^ 2)) = q11EdgeS003G015082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P00AtanDown ^ 2) 4 q11EdgeS003G015082P00AtanP4 q11EdgeS003G015082P00AtanP5 q11EdgeS003G015082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8abdcf61f738e0db : q11EdgeS003G015082P00AtanP6 = N3.frac (19590064632900853240548473469583933510035966109509216490102544492670614826721771074453485125896940842362613405550754764961261401617361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G015082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P00AtanP6_exact : (q11EdgeS003G015082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G015082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G015082P00AtanP6 = N3.frac (19590064632900853240548473469583933510035966109509216490102544492670614826721771074453485125896940842362613405550754764961261401617361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8abdcf61f738e0db
  have hBridge2 : q11EdgeS003G015082P00AtanP5 = N3.frac (1193154153412028555117735403519443669765646030189277349903279164866557652957467220413766224390473115413901023801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8f1d6de0e83da908
  have hBridge3 : q11EdgeS003G015082P00AtanDown = N3.frac (-128135555419) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-128135555419 : Int) * (-128135555419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16418720562535620265561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanDown) = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P00AtanDown ^ 2) = (q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanDown) := pow_two q11EdgeS003G015082P00AtanDown
  have hBridge10 : (q11EdgeS003G015082P00AtanDown ^ 2) = N3.frac (16418720562535620265561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1193154153412028555117735403519443669765646030189277349903279164866557652957467220413766224390473115413901023801 : Int) * (16418720562535620265561 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (19590064632900853240548473469583933510035966109509216490102544492670614826721771074453485125896940842362613405550754764961261401617361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P00AtanP5 * (q11EdgeS003G015082P00AtanDown ^ 2)) = N3.frac (19590064632900853240548473469583933510035966109509216490102544492670614826721771074453485125896940842362613405550754764961261401617361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19590064632900853240548473469583933510035966109509216490102544492670614826721771074453485125896940842362613405550754764961261401617361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (19590064632900853240548473469583933510035966109509216490102544492670614826721771074453485125896940842362613405550754764961261401617361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P00AtanP5 * (q11EdgeS003G015082P00AtanDown ^ 2)) = q11EdgeS003G015082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P00AtanDown ^ 2) 5 q11EdgeS003G015082P00AtanP5 q11EdgeS003G015082P00AtanP6 q11EdgeS003G015082P00AtanP5_exact hBridge19
def q11EdgeS003G015082P00AtanSeries : QI := ⟨((-17937402531189940381564828157532754720434317204117694936156455890509178507981541691953772965523672456308431434705759711026455692171174305884880926369547276270371 : Rat) / (45045 * 2 ^ 520)), ((-17937402531031925644295698433414193448522975205245839065454322272473788276179220605956922103848694320466821115453018710907152026901186255654481832809754592527581 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G015082P00AtanShifted : QI := ⟨((1901563436708869491401172371231341952041985201657084857824977824416104129761723481804320203185675815712861703325511847106247686167846645970845257446856566542559503717817347149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1901563436723938951085387395675840451580664488648821959205710869148230882993582182796509959042297133834721350911031277319055911572263426965325510047453940501464475518084879283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G015082P00AtanPositive : QI := ⟨((21259809541736557978887581232189558005348768325283104598682071457524386271191119469812095988657590217651955475086821817091173303887468668441778261931161003642020444214061132877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21259809541751627438645521196600397360154819677221641301968603822738517951144115600642230917943735818436173573326751423683412374635148421135563610192313081365969007776960385971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G015082P00AtanValue : QI := ⟨((1585312094259 : Rat) / 1099511627776), ((1585312094261 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5c52cc8e8d39d77b : q11EdgeS003G015082P00AtanSeries.lo = N3.frac (-17937402531189940381564828157532754720434317204117694936156455890509178507981541691953772965523672456308431434705759711026455692171174305884880926369547276270371) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_716cb001ab5292f2 : q11EdgeS003G015082P00AtanSeries.hi = N3.frac (-17937402531031925644295698433414193448522975205245839065454322272473788276179220605956922103848694320466821115453018710907152026901186255654481832809754592527581) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P00AtanSeries_exact : atser q11EdgeS003G015082P00AtanRatio = q11EdgeS003G015082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G015082P00AtanRatio q11EdgeS003G015082P00AtanDown q11EdgeS003G015082P00AtanUp q11EdgeS003G015082P00AtanH0 q11EdgeS003G015082P00AtanP6 q11EdgeS003G015082P00AtanSeries
    q11EdgeS003G015082P00AtanDown_exact q11EdgeS003G015082P00AtanUp_exact q11EdgeS003G015082P00AtanH0_exact q11EdgeS003G015082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P00AtanDown = N3.frac (-128135555419) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G015082P00AtanUp = N3.frac (-64067777709) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G015082P00AtanH0 = N3.frac (8907316681351530947108728141464430516450070114480287511809379809849309582854960467459272997837324877804630471600013595163613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9e74a2871823d628
  have hBridge7 : q11EdgeS003G015082P00AtanP6 = N3.frac (19590064632900853240548473469583933510035966109509216490102544492670614826721771074453485125896940842362613405550754764961261401617361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8abdcf61f738e0db
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-128135555419 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128135555418 rfl
  have hBridge11 : q11EdgeS003G015082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-128135555419 : Int) * (8907316681351530947108728141464430516450070114480287511809379809849309582854960467459272997837324877804630471600013595163613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1141343970257902257493743992589220408257862750300424554852504403588965890092799559217181821339834809026642630848519647624240563933768847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanH0) = N3.frac (-1141343970257902257493743992589220408257862750300424554852504403588965890092799559217181821339834809026642630848519647624240563933768847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G015082P00AtanDown) = N3.frac (128135555419) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-128135555419) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (128135555419 : Int) * (19590064632900853240548473469583933510035966109509216490102544492670614826721771074453485125896940842362613405550754764961261401617361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2510183812430859171136684660217723323147224728108224032458803254833508805442210579604465718487059655389119192920621059402972029715086976648029259 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G015082P00AtanDown) * q11EdgeS003G015082P00AtanP6) = N3.frac (2510183812430859171136684660217723323147224728108224032458803254833508805442210579604465718487059655389119192920621059402972029715086976648029259) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2510183812430859171136684660217723323147224728108224032458803254833508805442210579604465718487059655389119192920621059402972029715086976648029259 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2510183812430859171136684660217723323147224728108224032458803254833508805442210579604465718487059655389119192920621059402972029715086976648029259 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G015082P00AtanDown) * q11EdgeS003G015082P00AtanP6) / (13 : Rat)) = N3.frac (2510183812430859171136684660217723323147224728108224032458803254833508805442210579604465718487059655389119192920621059402972029715086976648029259) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1141343970257902257493743992589220408257862750300424554852504403588965890092799559217181821339834809026642630848519647624240563933768847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2510183812430859171136684660217723323147224728108224032458803254833508805442210579604465718487059655389119192920621059402972029715086976648029259 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17937402531189940381564828157532754720434317204117694936156455890509178507981541691953772965523672456308431434705759711026455692171174305884880926369547276270371 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanH0) - (((-q11EdgeS003G015082P00AtanDown) * q11EdgeS003G015082P00AtanP6) / (13 : Rat))) = N3.frac (-17937402531189940381564828157532754720434317204117694936156455890509178507981541691953772965523672456308431434705759711026455692171174305884880926369547276270371) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1141343970257902257493743992589220408257862750300424554852504403588965890092799559217181821339834809026642630848519647624240563933768847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2510183812430859171136684660217723323147224728108224032458803254833508805442210579604465718487059655389119192920621059402972029715086976648029259 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17937402531172544807744682303476777495739008381488284668790665897964239001425545475932058446207013508879316111293913115019515788229511709718955373621376433505501 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanH0) + (((-q11EdgeS003G015082P00AtanDown) * q11EdgeS003G015082P00AtanP6) / (13 : Rat))) = N3.frac (-17937402531172544807744682303476777495739008381488284668790665897964239001425545475932058446207013508879316111293913115019515788229511709718955373621376433505501) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-64067777709 : Int) * 1099511627776 - (-128135555419 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G015082P00AtanUp - q11EdgeS003G015082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-17937402531172544807744682303476777495739008381488284668790665897964239001425545475932058446207013508879316111293913115019515788229511709718955373621376433505501 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17937402531031925644295698433414193448522975205245839065454322272473788276179220605956922103848694320466821115453018710907152026901186255654481832809754592527581 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanH0) + (((-q11EdgeS003G015082P00AtanDown) * q11EdgeS003G015082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G015082P00AtanUp - q11EdgeS003G015082P00AtanDown)) = N3.frac (-17937402531031925644295698433414193448522975205245839065454322272473788276179220605956922103848694320466821115453018710907152026901186255654481832809754592527581) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G015082P00AtanSeries.lo = N3.frac (-17937402531189940381564828157532754720434317204117694936156455890509178507981541691953772965523672456308431434705759711026455692171174305884880926369547276270371) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c52cc8e8d39d77b
  have hBridge53 : q11EdgeS003G015082P00AtanSeries.hi = N3.frac (-17937402531031925644295698433414193448522975205245839065454322272473788276179220605956922103848694320466821115453018710907152026901186255654481832809754592527581) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_716cb001ab5292f2
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-17937402531189940381564828157532754720434317204117694936156455890509178507981541691953772965523672456308431434705759711026455692171174305884880926369547276270371 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-17937402531189940381564828157532754720434317204117694936156455890509178507981541691953772965523672456308431434705759711026455692171174305884880926369547276270371 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanH0) - (((-q11EdgeS003G015082P00AtanDown) * q11EdgeS003G015082P00AtanP6) / (13 : Rat))) = q11EdgeS003G015082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-17937402531031925644295698433414193448522975205245839065454322272473788276179220605956922103848694320466821115453018710907152026901186255654481832809754592527581 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-17937402531031925644295698433414193448522975205245839065454322272473788276179220605956922103848694320466821115453018710907152026901186255654481832809754592527581 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G015082P00AtanDown * q11EdgeS003G015082P00AtanH0) + (((-q11EdgeS003G015082P00AtanDown) * q11EdgeS003G015082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G015082P00AtanUp - q11EdgeS003G015082P00AtanDown)) = q11EdgeS003G015082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_bf0dd425571fea46 : q11EdgeS003G015082P00AtanShifted.lo = N3.frac (1901563436708869491401172371231341952041985201657084857824977824416104129761723481804320203185675815712861703325511847106247686167846645970845257446856566542559503717817347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c110bb32f88eb2f7 : q11EdgeS003G015082P00AtanShifted.hi = N3.frac (1901563436723938951085387395675840451580664488648821959205710869148230882993582182796509959042297133834721350911031277319055911572263426965325510047453940501464475518084879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P00AtanShifted_exact : atanS q11EdgeS003G015082P00AtanReduced = q11EdgeS003G015082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G015082P00AtanReduced q11EdgeS003G015082P00AtanRatio q11EdgeS003G015082P00AtanIndex q11EdgeS003G015082P00AtanSeries q11EdgeS003G015082P00AtanShifted
    q11EdgeS003G015082P00AtanIndex_exact q11EdgeS003G015082P00AtanRatio_exact q11EdgeS003G015082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G015082P00AtanSeries.lo = N3.frac (-17937402531189940381564828157532754720434317204117694936156455890509178507981541691953772965523672456308431434705759711026455692171174305884880926369547276270371) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c52cc8e8d39d77b
  have hBridge9 : q11EdgeS003G015082P00AtanSeries.hi = N3.frac (-17937402531031925644295698433414193448522975205245839065454322272473788276179220605956922103848694320466821115453018710907152026901186255654481832809754592527581) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_716cb001ab5292f2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-17937402531189940381564828157532754720434317204117694936156455890509178507981541691953772965523672456308431434705759711026455692171174305884880926369547276270371 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1901563436708869491401172371231341952041985201657084857824977824416104129761723481804320203185675815712861703325511847106247686167846645970845257446856566542559503717817347149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G015082P00AtanSeries.lo) = N3.frac (1901563436708869491401172371231341952041985201657084857824977824416104129761723481804320203185675815712861703325511847106247686167846645970845257446856566542559503717817347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-17937402531031925644295698433414193448522975205245839065454322272473788276179220605956922103848694320466821115453018710907152026901186255654481832809754592527581 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1901563436723938951085387395675840451580664488648821959205710869148230882993582182796509959042297133834721350911031277319055911572263426965325510047453940501464475518084879283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G015082P00AtanSeries.hi) = N3.frac (1901563436723938951085387395675840451580664488648821959205710869148230882993582182796509959042297133834721350911031277319055911572263426965325510047453940501464475518084879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G015082P00AtanShifted.lo = N3.frac (1901563436708869491401172371231341952041985201657084857824977824416104129761723481804320203185675815712861703325511847106247686167846645970845257446856566542559503717817347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf0dd425571fea46
  have hBridge21 : q11EdgeS003G015082P00AtanShifted.hi = N3.frac (1901563436723938951085387395675840451580664488648821959205710869148230882993582182796509959042297133834721350911031277319055911572263426965325510047453940501464475518084879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c110bb32f88eb2f7
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1901563436708869491401172371231341952041985201657084857824977824416104129761723481804320203185675815712861703325511847106247686167846645970845257446856566542559503717817347149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1901563436708869491401172371231341952041985201657084857824977824416104129761723481804320203185675815712861703325511847106247686167846645970845257446856566542559503717817347149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G015082P00AtanSeries.lo) = q11EdgeS003G015082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1901563436723938951085387395675840451580664488648821959205710869148230882993582182796509959042297133834721350911031277319055911572263426965325510047453940501464475518084879283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1901563436723938951085387395675840451580664488648821959205710869148230882993582182796509959042297133834721350911031277319055911572263426965325510047453940501464475518084879283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G015082P00AtanSeries.hi) = q11EdgeS003G015082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G015082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c398e0cbd843d203 : q11EdgeS003G015082P00AtanPositive.lo = N3.frac (21259809541736557978887581232189558005348768325283104598682071457524386271191119469812095988657590217651955475086821817091173303887468668441778261931161003642020444214061132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca9e523203af86bf : q11EdgeS003G015082P00AtanPositive.hi = N3.frac (21259809541751627438645521196600397360154819677221641301968603822738517951144115600642230917943735818436173573326751423683412374635148421135563610192313081365969007776960385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P00AtanPositive_exact : atanP q11EdgeS003G015082P00AtanMagnitude = q11EdgeS003G015082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G015082P00AtanMagnitude q11EdgeS003G015082P00AtanReduced q11EdgeS003G015082P00AtanShifted q11EdgeS003G015082P00AtanPositive
    q11EdgeS003G015082P00AtanReduced_exact q11EdgeS003G015082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P00AtanMagnitude = N3.frac (10752323841656657510631) (1394394888850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt7 : (1 : Int) * 1394394888850000000000 < (10752323841656657510631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9357928952806657510630 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G015082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G015082P00AtanShifted.lo = N3.frac (1901563436708869491401172371231341952041985201657084857824977824416104129761723481804320203185675815712861703325511847106247686167846645970845257446856566542559503717817347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf0dd425571fea46
  have hBridge24 : q11EdgeS003G015082P00AtanShifted.hi = N3.frac (1901563436723938951085387395675840451580664488648821959205710869148230882993582182796509959042297133834721350911031277319055911572263426965325510047453940501464475518084879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c110bb32f88eb2f7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1901563436723938951085387395675840451580664488648821959205710869148230882993582182796509959042297133834721350911031277319055911572263426965325510047453940501464475518084879283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21259809541736557978887581232189558005348768325283104598682071457524386271191119469812095988657590217651955475086821817091173303887468668441778261931161003642020444214061132877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082P00AtanShifted.hi) = N3.frac (21259809541736557978887581232189558005348768325283104598682071457524386271191119469812095988657590217651955475086821817091173303887468668441778261931161003642020444214061132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1901563436708869491401172371231341952041985201657084857824977824416104129761723481804320203185675815712861703325511847106247686167846645970845257446856566542559503717817347149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21259809541751627438645521196600397360154819677221641301968603822738517951144115600642230917943735818436173573326751423683412374635148421135563610192313081365969007776960385971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082P00AtanShifted.lo) = N3.frac (21259809541751627438645521196600397360154819677221641301968603822738517951144115600642230917943735818436173573326751423683412374635148421135563610192313081365969007776960385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G015082P00AtanPositive.lo = N3.frac (21259809541736557978887581232189558005348768325283104598682071457524386271191119469812095988657590217651955475086821817091173303887468668441778261931161003642020444214061132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c398e0cbd843d203
  have hBridge46 : q11EdgeS003G015082P00AtanPositive.hi = N3.frac (21259809541751627438645521196600397360154819677221641301968603822738517951144115600642230917943735818436173573326751423683412374635148421135563610192313081365969007776960385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca9e523203af86bf
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21259809541736557978887581232189558005348768325283104598682071457524386271191119469812095988657590217651955475086821817091173303887468668441778261931161003642020444214061132877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21259809541736557978887581232189558005348768325283104598682071457524386271191119469812095988657590217651955475086821817091173303887468668441778261931161003642020444214061132877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082P00AtanShifted.hi) = q11EdgeS003G015082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21259809541751627438645521196600397360154819677221641301968603822738517951144115600642230917943735818436173573326751423683412374635148421135563610192313081365969007776960385971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21259809541751627438645521196600397360154819677221641301968603822738517951144115600642230917943735818436173573326751423683412374635148421135563610192313081365969007776960385971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082P00AtanShifted.lo) = q11EdgeS003G015082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G015082P00AtanValue_exact : atanI q11EdgeS003G015082P00AtanArgument = q11EdgeS003G015082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G015082P00AtanArgument q11EdgeS003G015082P00AtanMagnitude q11EdgeS003G015082P00AtanPositive q11EdgeS003G015082P00AtanValue
    q11EdgeS003G015082P00AtanMagnitude_exact q11EdgeS003G015082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P00AtanArgument = N3.frac (10752323841656657510631) (1394394888850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt7 : (0 : Int) * 1394394888850000000000 ≤ (10752323841656657510631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10752323841656657510631 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G015082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082P00AtanPositive.lo = N3.frac (21259809541736557978887581232189558005348768325283104598682071457524386271191119469812095988657590217651955475086821817091173303887468668441778261931161003642020444214061132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c398e0cbd843d203
  have hBridge10 : q11EdgeS003G015082P00AtanPositive.hi = N3.frac (21259809541751627438645521196600397360154819677221641301968603822738517951144115600642230917943735818436173573326751423683412374635148421135563610192313081365969007776960385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca9e523203af86bf
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1585312094259 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21259809541736557978887581232189558005348768325283104598682071457524386271191119469812095988657590217651955475086821817091173303887468668441778261931161003642020444214061132877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10725426543921147883320667676954297787467052639353816781079217296714364737151834325365899212658164723994990797744253434164503687697111530955973883390569283272957197164899991552 rfl
  have hInt13 : (21259809541736557978887581232189558005348768325283104598682071457524386271191119469812095988657590217651955475086821817091173303887468668441778261931161003642020444214061132877 : Int) * 1099511627776 < ((1585312094259 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4019561449347023170153745312405622593692811457047168563148268670874669948753022207105790918223870551891178270908340905696515444413829222052744469135774908727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G015082P00AtanPositive.lo) = N3.frac (1585312094259) 1099511627776 := root129_rdn_cert (1585312094259 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1585312094261 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21259809541751627438645521196600397360154819677221641301968603822738517951144115600642230917943735818436173573326751423683412374635148421135563610192313081365969007776960385971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12549484778810474039691742508837508151293132277048761251948973552653573028518492046018812284973232775292904072979740060630474815087219923705627654207379392413317128443444330495 rfl
  have hInt17 : (21259809541751627438645521196600397360154819677221641301968603822738517951144115600642230917943735818436173573326751423683412374635148421135563610192313081365969007776960385971 : Int) * 1099511627776 ≤ (1585312094261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2195503214457697013782670480522412229866731819352224092278512414935461657386364486452877845908802500593264995672854279230544317023720829303090698318964799586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G015082P00AtanPositive.hi) = N3.frac (1585312094261) 1099511627776 := root129_rup_cert (1585312094261 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G015082P00AtanValue.lo = N3.frac (1585312094259) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G015082P00AtanValue.hi = N3.frac (1585312094261) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1585312094259 : Int) * 1099511627776 = (1585312094259 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G015082P00AtanPositive.lo) = q11EdgeS003G015082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1585312094261 : Int) * 1099511627776 = (1585312094261 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G015082P00AtanPositive.hi) = q11EdgeS003G015082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G015082P00 : EV := ⟨⟨((-977786435 : Rat) / 8589934592), ((-31289165919 : Rat) / 274877906944)⟩, ⟨((1669720897513 : Rat) / 2199023255552), ((1669720897515 : Rat) / 2199023255552)⟩, ⟨((1585312094259 : Rat) / 1099511627776), ((1585312094261 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G015082P00AtU_exact : edge q11EdgeS003G015082P00U q11EdgeS003G015082Y = q11EdgeS003G015082P00 := by
  refine q11Edge082_exact q11EdgeS003G015082P00U q11EdgeS003G015082Y q11EdgeS003G015082P00LogArgument q11EdgeS003G015082P00AtanArgument q11EdgeS003G015082P00LogValue q11EdgeS003G015082P00AtanValue q11EdgeS003G015082P00
    q11EdgeS003G015082P00LogArgument_exact q11EdgeS003G015082P00AtanArgument_exact q11EdgeS003G015082P00LogValue_exact q11EdgeS003G015082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P00U = N3.frac (10752323841656657510631) (5074153319198756845000) := rfl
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
  have hInt18 : (0 : Int) * 5074153319198756845000 ≤ (10752323841656657510631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10752323841656657510631 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G015082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1014830663839751369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1014830663839751368 rfl
  have hInt22 : (0 : Int) * 1014830663839751369 ≤ (278878977770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 278878977770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G015082P00LogValue.lo = N3.frac (1669720897513) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G015082P00LogValue.hi = N3.frac (1669720897515) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1669720897513 : Int) * (2199023255552 : Int) = (1669720897513 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P00LogValue.lo) = N3.frac (1669720897513) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1669720897515 : Int) * (2199023255552 : Int) = (1669720897515 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P00LogValue.hi) = N3.frac (1669720897515) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G015082P00AtanValue.lo = N3.frac (1585312094259) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G015082P00AtanValue.hi = N3.frac (1585312094261) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1669720897513 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-529302358039 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P00LogValue.lo) - (1 : Rat)) = N3.frac (-529302358039) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (858321627011879761649472634880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10752323841656657510631 : Int) * (-529302358039 : Int) * (858321627011879761649472634880000 : Int) = (-437786951060602159738462154677893 : Int) * 5074153319198756845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P00LogValue.lo) - (1 : Rat))) = N3.frac (-437786951060602159738462154677893) (858321627011879761649472634880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (278878977770000000 : Int) * (1585312094259 : Int) * (8717329024339403829252456448 : Int) = (3453986064791935981425234375 : Int) * 1014830663839751369 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G015082Y * q11EdgeS003G015082P00AtanValue.lo) = N3.frac (3453986064791935981425234375) (8717329024339403829252456448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (858321627011879761649472634880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11158181151154436901443144253440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-437786951060602159738462154677893 : Int) * 8717329024339403829252456448 + (3453986064791935981425234375 : Int) * 858321627011879761649472634880000) * (11158181151154436901443144253440000 : Int) = (-1270128200854150020375708010812609 : Int) * 858321627011879761649472634880000 * 8717329024339403829252456448 := rfl
  have hBridge57 : ((q11EdgeS003G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P00AtanValue.lo)) = N3.frac (-1270128200854150020375708010812609) (11158181151154436901443144253440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1669720897515 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-529302358037 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P00LogValue.hi) - (1 : Rat)) = N3.frac (-529302358037) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11158181151154436901443144253440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10752323841656657510631 : Int) * (-529302358037 : Int) * (11158181151154436901443144253440000 : Int) = (-5691230363766323428916694695791347 : Int) * 5074153319198756845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P00LogValue.hi) - (1 : Rat))) = N3.frac (-5691230363766323428916694695791347) (11158181151154436901443144253440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (278878977770000000 : Int) * (1585312094261 : Int) * (8717329024339403829252456448 : Int) = (3453986064796293465452890625 : Int) * 1014830663839751369 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G015082Y * q11EdgeS003G015082P00AtanValue.hi) = N3.frac (3453986064796293465452890625) (8717329024339403829252456448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11158181151154436901443144253440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11158181151154436901443144253440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5691230363766323428916694695791347 : Int) * 8717329024339403829252456448 + (3453986064796293465452890625 : Int) * 11158181151154436901443144253440000) * (11158181151154436901443144253440000 : Int) = (-1270128200827067793136994695791347 : Int) * 11158181151154436901443144253440000 * 8717329024339403829252456448 := rfl
  have hBridge77 : ((q11EdgeS003G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P00AtanValue.hi)) = N3.frac (-1270128200827067793136994695791347) (11158181151154436901443144253440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11158181151154436901443144253440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-125156663680 : Int) * 11158181151154436901443144253440000 ≤ (-1270128200854150020375708010812609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10202340545502629912460032963772416 rfl
  have hInt80 : (-1270128200854150020375708010812609 : Int) * 1099511627776 < ((-125156663680 : Int)+1) * 11158181151154436901443144253440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 955840605651806988983111289667583 rfl
  have hBridge81 : (rdn ((q11EdgeS003G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P00AtanValue.lo))) = N3.frac (-125156663680) 1099511627776 := root129_rdn_cert (-125156663680 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11158181151154436901443144253440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-125156663676 : Int)-1) * 11158181151154436901443144253440000 < (-1270128200827067793136994695791347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6505020847076521930963453873225727 rfl
  have hInt84 : (-1270128200827067793136994695791347 : Int) * 1099511627776 ≤ (-125156663676 : Int) * 11158181151154436901443144253440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4653160304077914970479690380214272 rfl
  have hBridge85 : (rup ((q11EdgeS003G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P00AtanValue.hi))) = N3.frac (-125156663676) 1099511627776 := root129_rup_cert (-125156663676 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G015082P00.g.lo = N3.frac (-977786435) (8589934592) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-125156663680 : Int) * 8589934592 = (-977786435 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P00AtanValue.lo))) = q11EdgeS003G015082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G015082P00.g.hi = N3.frac (-31289165919) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-125156663676 : Int) * 274877906944 = (-31289165919 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P00AtanValue.hi))) = q11EdgeS003G015082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G015082P00.l.lo = N3.frac (1669720897513) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1669720897513 : Int) * 2199023255552 = (1669720897513 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P00LogValue.lo) = q11EdgeS003G015082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G015082P00.l.hi = N3.frac (1669720897515) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1669720897515 : Int) * 2199023255552 = (1669720897515 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P00LogValue.hi) = q11EdgeS003G015082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G015082P00.a.lo = N3.frac (1585312094259) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1585312094259 : Int) * 1099511627776 = (1585312094259 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G015082P00AtanValue.lo = q11EdgeS003G015082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G015082P00.a.hi = N3.frac (1585312094261) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1585312094261 : Int) * 1099511627776 = (1585312094261 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G015082P00AtanValue.hi = q11EdgeS003G015082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G015082P00_exact : edge (q11EdgeS003G015082X - pinnedEdge 0) q11EdgeS003G015082Y = q11EdgeS003G015082P00 := by
  rw [q11EdgeS003G015082P00U_exact]
  exact q11EdgeS003G015082P00AtU_exact

end Li2Lean.P0.Q11Data
end
