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
def q11EdgeS003G015082P08U : Rat := ((5678170522457900665631 : Rat) / 5074153319198756845000)
def q11EdgeS003G015082P08LogArgument : Rat := ((34185957588160832461712418478349312864628161 : Rat) / 25747031906735761170500941393434354025000000)
def q11EdgeS003G015082P08AtanArgument : Rat := ((5678170522457900665631 : Rat) / 1394394888850000000000)
theorem q11EdgeS003G015082P08U_exact : q11EdgeS003G015082X - pinnedEdge 8 = q11EdgeS003G015082P08U := by
  have hBridge1 : q11EdgeS003G015082X = N3.frac (12020862171456346721881) (5074153319198756845000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12020862171456346721881 : Int) * 32 - (40 : Int) * 5074153319198756845000) * (5074153319198756845000 : Int) = (5678170522457900665631 : Int) * 5074153319198756845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G015082X - pinnedEdge 8) = N3.frac (5678170522457900665631) (5074153319198756845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G015082P08U = N3.frac (5678170522457900665631) (5074153319198756845000) := rfl
  have hInt9 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5678170522457900665631 : Int) * 5074153319198756845000 = (5678170522457900665631 : Int) * 5074153319198756845000 := rfl
  have hBridge12 : (q11EdgeS003G015082X - pinnedEdge 8) = q11EdgeS003G015082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G015082P08LogArgument_exact : q11EdgeS003G015082P08U ^ 2 + q11EdgeS003G015082Y ^ 2 = q11EdgeS003G015082P08LogArgument := by
  have hBridge1 : q11EdgeS003G015082P08U = N3.frac (5678170522457900665631) (5074153319198756845000) := rfl
  have hInt2 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5678170522457900665631 : Int) * (5678170522457900665631 : Int) * (25747031906735761170500941393434354025000000 : Int) = (32241620482109828607389918478349312864628161 : Int) * 5074153319198756845000 * 5074153319198756845000 := rfl
  have hBridge6 : (q11EdgeS003G015082P08U * q11EdgeS003G015082P08U) = N3.frac (32241620482109828607389918478349312864628161) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P08U ^ 2) = (q11EdgeS003G015082P08U * q11EdgeS003G015082P08U) := pow_two q11EdgeS003G015082P08U
  have hBridge8 : (q11EdgeS003G015082P08U ^ 2) = N3.frac (32241620482109828607389918478349312864628161) (25747031906735761170500941393434354025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((32241620482109828607389918478349312864628161 : Int) * 1029881276269430446820037655737374161 + (77773484242040154172900000000000000 : Int) * 25747031906735761170500941393434354025000000) * (25747031906735761170500941393434354025000000 : Int) = (34185957588160832461712418478349312864628161 : Int) * 25747031906735761170500941393434354025000000 * 1029881276269430446820037655737374161 := rfl
  have hBridge21 : ((q11EdgeS003G015082P08U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = N3.frac (34185957588160832461712418478349312864628161) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G015082P08LogArgument = N3.frac (34185957588160832461712418478349312864628161) (25747031906735761170500941393434354025000000) := rfl
  have hInt23 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34185957588160832461712418478349312864628161 : Int) * 25747031906735761170500941393434354025000000 = (34185957588160832461712418478349312864628161 : Int) * 25747031906735761170500941393434354025000000 := rfl
  have hBridge26 : ((q11EdgeS003G015082P08U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = q11EdgeS003G015082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G015082P08AtanArgument_exact : q11EdgeS003G015082P08U / q11EdgeS003G015082Y = q11EdgeS003G015082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G015082P08U = N3.frac (5678170522457900665631) (5074153319198756845000) := rfl
  have hBridge2 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (278878977770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5678170522457900665631 : Int) * 1014830663839751369 * (1394394888850000000000 : Int) = (5678170522457900665631 : Int) * 5074153319198756845000 * (278878977770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G015082P08U / q11EdgeS003G015082Y) = N3.frac (5678170522457900665631) (1394394888850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G015082P08AtanArgument = N3.frac (5678170522457900665631) (1394394888850000000000) := rfl
  have hInt10 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5678170522457900665631 : Int) * 1394394888850000000000 = (5678170522457900665631 : Int) * 1394394888850000000000 := rfl
  have hBridge13 : (q11EdgeS003G015082P08U / q11EdgeS003G015082Y) = q11EdgeS003G015082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G015082P08LogK : Int := 0
def q11EdgeS003G015082P08LogDown : Rat := ((364972727837 : Rat) / 274877906944)
def q11EdgeS003G015082P08LogUp : Rat := ((1459890911349 : Rat) / 1099511627776)
def q11EdgeS003G015082P08LogY : Rat := ((90094820893 : Rat) / 639850634781)
theorem q11EdgeS003G015082P08LogK_exact : logRed q11EdgeS003G015082P08LogArgument = q11EdgeS003G015082P08LogK := by
  have hBridge1 : q11EdgeS003G015082P08LogArgument = N3.frac (34185957588160832461712418478349312864628161) (25747031906735761170500941393434354025000000) := rfl
  have hInt2 : (25747031906735761170500941393434354025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10790431068181953541005464119042150676621441 : Int) * 34185957588160832461712418478349312864628161 + (-14327135655521407404574366986249131297001129 : Int) * 25747031906735761170500941393434354025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G015082P08LogArgument.num = (34185957588160832461712418478349312864628161 : Int) ∧ q11EdgeS003G015082P08LogArgument.den = (25747031906735761170500941393434354025000000 : Nat) := N3.canonical hInt2 (10790431068181953541005464119042150676621441) (-14327135655521407404574366986249131297001129) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 34185957588160832461712418478349312864628161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (34185957588160832461712418478349312864628161 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 34185957588160832461712418478349312864628161 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25747031906735761170500941393434354025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25747031906735761170500941393434354025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25747031906735761170500941393434354025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34185957588160832461712418478349312864628161 : Int) * 1 * (25747031906735761170500941393434354025000000 : Int) = (34185957588160832461712418478349312864628161 : Int) * 25747031906735761170500941393434354025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G015082P08LogArgument / pow2z (0 : Int)) = N3.frac (34185957588160832461712418478349312864628161) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (34185957588160832461712418478349312864628161 : Int) * 3 ≤ (4 : Int) * 25747031906735761170500941393434354025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 430254862460547296866510138689477506115517 rfl
  have hBridge42 : (q11EdgeS003G015082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25747031906735761170500941393434354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25747031906735761170500941393434354024999999 rfl
  have hInt45 : (2 : Int) * 25747031906735761170500941393434354025000000 ≤ (34185957588160832461712418478349312864628161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51063808951010975044135372648179230543884483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G015082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G015082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G015082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 34185957588160832461712418478349312864628161 : Int) - (Nat.log2 25747031906735761170500941393434354025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G015082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G015082P08LogDown_exact : rdn (q11EdgeS003G015082P08LogArgument / pow2z q11EdgeS003G015082P08LogK) = q11EdgeS003G015082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G015082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G015082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P08LogArgument = N3.frac (34185957588160832461712418478349312864628161) (25747031906735761170500941393434354025000000) := rfl
  have hInt10 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34185957588160832461712418478349312864628161 : Int) * 1 * (25747031906735761170500941393434354025000000 : Int) = (34185957588160832461712418478349312864628161 : Int) * 25747031906735761170500941393434354025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P08LogArgument / pow2z q11EdgeS003G015082P08LogK) = N3.frac (34185957588160832461712418478349312864628161) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25747031906735761170500941393434354025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1459890911348 : Int) * 25747031906735761170500941393434354025000000 ≤ (34185957588160832461712418478349312864628161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9511411039551892970737880149484858379399936 rfl
  have hInt18 : (34185957588160832461712418478349312864628161 : Int) * 1099511627776 < ((1459890911348 : Int)+1) * 25747031906735761170500941393434354025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16235620867183868199763061243949495645600063 rfl
  have hBridge19 : (rdn (q11EdgeS003G015082P08LogArgument / pow2z q11EdgeS003G015082P08LogK)) = N3.frac (1459890911348) 1099511627776 := root129_rdn_cert (1459890911348 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082P08LogDown = N3.frac (364972727837) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1459890911348 : Int) * 274877906944 = (364972727837 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G015082P08LogArgument / pow2z q11EdgeS003G015082P08LogK)) = q11EdgeS003G015082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082P08LogUp_exact : rup (q11EdgeS003G015082P08LogArgument / pow2z q11EdgeS003G015082P08LogK) = q11EdgeS003G015082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G015082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G015082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P08LogArgument = N3.frac (34185957588160832461712418478349312864628161) (25747031906735761170500941393434354025000000) := rfl
  have hInt10 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34185957588160832461712418478349312864628161 : Int) * 1 * (25747031906735761170500941393434354025000000 : Int) = (34185957588160832461712418478349312864628161 : Int) * 25747031906735761170500941393434354025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P08LogArgument / pow2z q11EdgeS003G015082P08LogK) = N3.frac (34185957588160832461712418478349312864628161) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25747031906735761170500941393434354025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1459890911349 : Int)-1) * 25747031906735761170500941393434354025000000 < (34185957588160832461712418478349312864628161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9511411039551892970737880149484858379399935 rfl
  have hInt18 : (34185957588160832461712418478349312864628161 : Int) * 1099511627776 ≤ (1459890911349 : Int) * 25747031906735761170500941393434354025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16235620867183868199763061243949495645600064 rfl
  have hBridge19 : (rup (q11EdgeS003G015082P08LogArgument / pow2z q11EdgeS003G015082P08LogK)) = N3.frac (1459890911349) 1099511627776 := root129_rup_cert (1459890911349 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082P08LogUp = N3.frac (1459890911349) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1459890911349 : Int) * 1099511627776 = (1459890911349 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G015082P08LogArgument / pow2z q11EdgeS003G015082P08LogK)) = q11EdgeS003G015082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082P08LogY_exact : logCoordinate q11EdgeS003G015082P08LogDown = q11EdgeS003G015082P08LogY := by
  have hBridge1 : q11EdgeS003G015082P08LogDown = N3.frac (364972727837) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((364972727837 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (90094820893 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G015082P08LogDown - (1 : Rat)) = N3.frac (90094820893) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((364972727837 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (639850634781 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G015082P08LogDown + (1 : Rat)) = N3.frac (639850634781) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90094820893 : Int) * 274877906944 * (639850634781 : Int) = (90094820893 : Int) * 274877906944 * (639850634781 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G015082P08LogDown - (1 : Rat)) / (q11EdgeS003G015082P08LogDown + (1 : Rat))) = N3.frac (90094820893) (639850634781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G015082P08LogDown = ((q11EdgeS003G015082P08LogDown - (1 : Rat)) / (q11EdgeS003G015082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G015082P08LogDown = N3.frac (90094820893) (639850634781) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G015082P08LogY = N3.frac (90094820893) (639850634781) := rfl
  have hInt23 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90094820893 : Int) * 639850634781 = (90094820893 : Int) * 639850634781 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G015082P08LogDown = q11EdgeS003G015082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G015082P08LogH0 : Rat := ((6432927618620364180690280306824206271581285047331680831789503759375395043020790037599358938858540397861120359894623164 : Rat) / 6390186689635608605868504710675478907860762424071403613944393641641154206395943423931482846774430847964541946374425445)
def q11EdgeS003G015082P08LogH1 : Rat := ((5265556836774309765561231956036758276885829908699178216878806041537671466620580721805900483231 : Rat) / 15608326313462454010580468661621052521536373202424700862903231766873588060323998530453950525245)
def q11EdgeS003G015082P08LogH2 : Rat := ((7734483838657830861043228461189533358875607639145893658430414866645984 : Rat) / 38124058363217635344223135536462216258913451127123403020780142877097045)
def q11EdgeS003G015082P08LogH3 : Rat := ((18915803942235573967272636799357882346093168045 : Rat) / 130367684250665965457695514963806736458872309183)
def q11EdgeS003G015082P08LogH4 : Rat := ((5136420733885309607132 : Rat) / 45489870536627627435329)
def q11EdgeS003G015082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082P08LogP1 : Rat := ((8117076751741749317449 : Rat) / 409408834829648646917961)
def q11EdgeS003G015082P08LogP2 : Rat := ((65886934993666388281020985106334057375867601 : Rat) / 167615594036570527017037090667751518304264397521)
def q11EdgeS003G015082P08LogP3 : Rat := ((534809308280609361626372969395201768068623854276376948085943069849 : Rat) / 68623305053791743619601643965631989266044212028822125437404257178774681)
def q11EdgeS003G015082P08LogP4 : Rat := ((4341088202859620472752897396080788565150315137911331000722964683228272959650967481495201 : Rat) / 28094987364232417219044843590917894538765471764364461553225817180372458508583197354817110945441)
def q11EdgeS003G015082P08LogP5 : Rat := ((35236946128692196267523201957243455725508326152125353887066922895295667245989133184381887001843510879719062249 : Rat) / 11502336041344095490563308479215862034149372363328526505099908554954077571512698163076669124193975526336175503473965801)
def q11EdgeS003G015082P08LogP6 : Rat := ((286020996223583861098186178456666630973977786032259851296263857200933536959620863042348276410559476852559226792621092959070092882801 : Rat) / 4709157996505759460673006866346901207380707014346460867106172687135042568588049577537839163166670361615389807592810603349912058394420566651761)
theorem q11EdgeS003G015082P08LogH6_exact : hsum (q11EdgeS003G015082P08LogY ^ 2) 6 0 = q11EdgeS003G015082P08LogH6 := by
  have hBridge1 : q11EdgeS003G015082P08LogY = N3.frac (90094820893) (639850634781) := rfl
  have hInt2 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90094820893 : Int) * (90094820893 : Int) * (409408834829648646917961 : Int) = (8117076751741749317449 : Int) * 639850634781 * 639850634781 := rfl
  have hBridge6 : (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogY) = N3.frac (8117076751741749317449) (409408834829648646917961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P08LogY ^ 2) = (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogY) := pow_two q11EdgeS003G015082P08LogY
  have hBridge8 : (q11EdgeS003G015082P08LogY ^ 2) = N3.frac (8117076751741749317449) (409408834829648646917961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G015082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G015082P08LogH5_exact : hsum (q11EdgeS003G015082P08LogY ^ 2) 5 1 = q11EdgeS003G015082P08LogH5 := by
  have hBridge1 : q11EdgeS003G015082P08LogY = N3.frac (90094820893) (639850634781) := rfl
  have hInt2 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90094820893 : Int) * (90094820893 : Int) * (409408834829648646917961 : Int) = (8117076751741749317449 : Int) * 639850634781 * 639850634781 := rfl
  have hBridge6 : (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogY) = N3.frac (8117076751741749317449) (409408834829648646917961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P08LogY ^ 2) = (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogY) := pow_two q11EdgeS003G015082P08LogY
  have hBridge8 : (q11EdgeS003G015082P08LogY ^ 2) = N3.frac (8117076751741749317449) (409408834829648646917961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8117076751741749317449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 409408834829648646917961 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G015082P08LogY ^ 2) * q11EdgeS003G015082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082P08LogY ^ 2) * q11EdgeS003G015082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082P08LogY ^ 2) * q11EdgeS003G015082P08LogH6)) = q11EdgeS003G015082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P08LogY ^ 2) 5 0 q11EdgeS003G015082P08LogH6 q11EdgeS003G015082P08LogH5 q11EdgeS003G015082P08LogH6_exact hBridge32
theorem q11EdgeS003G015082P08LogH4_exact : hsum (q11EdgeS003G015082P08LogY ^ 2) 4 2 = q11EdgeS003G015082P08LogH4 := by
  have hBridge1 : q11EdgeS003G015082P08LogY = N3.frac (90094820893) (639850634781) := rfl
  have hInt2 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90094820893 : Int) * (90094820893 : Int) * (409408834829648646917961 : Int) = (8117076751741749317449 : Int) * 639850634781 * 639850634781 := rfl
  have hBridge6 : (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogY) = N3.frac (8117076751741749317449) (409408834829648646917961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P08LogY ^ 2) = (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogY) := pow_two q11EdgeS003G015082P08LogY
  have hBridge8 : (q11EdgeS003G015082P08LogY ^ 2) = N3.frac (8117076751741749317449) (409408834829648646917961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P08LogH4 = N3.frac (5136420733885309607132) (45489870536627627435329) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8117076751741749317449 : Int) * (1 : Int) * (409408834829648646917961 : Int) = (737916068340159028859 : Int) * 409408834829648646917961 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G015082P08LogY ^ 2) * q11EdgeS003G015082P08LogH5) = N3.frac (737916068340159028859) (409408834829648646917961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45489870536627627435329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 409408834829648646917961 + (737916068340159028859 : Int) * 9) * (45489870536627627435329 : Int) = (5136420733885309607132 : Int) * 9 * 409408834829648646917961 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082P08LogY ^ 2) * q11EdgeS003G015082P08LogH5)) = N3.frac (5136420733885309607132) (45489870536627627435329) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45489870536627627435329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45489870536627627435329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5136420733885309607132 : Int) * 45489870536627627435329 = (5136420733885309607132 : Int) * 45489870536627627435329 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082P08LogY ^ 2) * q11EdgeS003G015082P08LogH5)) = q11EdgeS003G015082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P08LogY ^ 2) 4 1 q11EdgeS003G015082P08LogH5 q11EdgeS003G015082P08LogH4 q11EdgeS003G015082P08LogH5_exact hBridge32
theorem q11EdgeS003G015082P08LogH3_exact : hsum (q11EdgeS003G015082P08LogY ^ 2) 3 3 = q11EdgeS003G015082P08LogH3 := by
  have hBridge1 : q11EdgeS003G015082P08LogY = N3.frac (90094820893) (639850634781) := rfl
  have hInt2 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90094820893 : Int) * (90094820893 : Int) * (409408834829648646917961 : Int) = (8117076751741749317449 : Int) * 639850634781 * 639850634781 := rfl
  have hBridge6 : (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogY) = N3.frac (8117076751741749317449) (409408834829648646917961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P08LogY ^ 2) = (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogY) := pow_two q11EdgeS003G015082P08LogY
  have hBridge8 : (q11EdgeS003G015082P08LogY ^ 2) = N3.frac (8117076751741749317449) (409408834829648646917961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P08LogH3 = N3.frac (18915803942235573967272636799357882346093168045) (130367684250665965457695514963806736458872309183) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P08LogH4 = N3.frac (5136420733885309607132) (45489870536627627435329) := rfl
  have hInt19 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45489870536627627435329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18623954892952280779670787851972390922696044169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8117076751741749317449 : Int) * (5136420733885309607132 : Int) * (18623954892952280779670787851972390922696044169 : Int) = (41692721326184741085978421055070203342446268 : Int) * 409408834829648646917961 * 45489870536627627435329 := rfl
  have hBridge23 : ((q11EdgeS003G015082P08LogY ^ 2) * q11EdgeS003G015082P08LogH4) = N3.frac (41692721326184741085978421055070203342446268) (18623954892952280779670787851972390922696044169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18623954892952280779670787851972390922696044169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130367684250665965457695514963806736458872309183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18623954892952280779670787851972390922696044169 + (41692721326184741085978421055070203342446268 : Int) * 7) * (130367684250665965457695514963806736458872309183 : Int) = (18915803942235573967272636799357882346093168045 : Int) * 7 * 18623954892952280779670787851972390922696044169 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082P08LogY ^ 2) * q11EdgeS003G015082P08LogH4)) = N3.frac (18915803942235573967272636799357882346093168045) (130367684250665965457695514963806736458872309183) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130367684250665965457695514963806736458872309183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130367684250665965457695514963806736458872309183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18915803942235573967272636799357882346093168045 : Int) * 130367684250665965457695514963806736458872309183 = (18915803942235573967272636799357882346093168045 : Int) * 130367684250665965457695514963806736458872309183 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082P08LogY ^ 2) * q11EdgeS003G015082P08LogH4)) = q11EdgeS003G015082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P08LogY ^ 2) 3 2 q11EdgeS003G015082P08LogH4 q11EdgeS003G015082P08LogH3 q11EdgeS003G015082P08LogH4_exact hBridge32
theorem q11EdgeS003G015082P08LogH2_exact : hsum (q11EdgeS003G015082P08LogY ^ 2) 2 4 = q11EdgeS003G015082P08LogH2 := by
  have hBridge1 : q11EdgeS003G015082P08LogY = N3.frac (90094820893) (639850634781) := rfl
  have hInt2 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90094820893 : Int) * (90094820893 : Int) * (409408834829648646917961 : Int) = (8117076751741749317449 : Int) * 639850634781 * 639850634781 := rfl
  have hBridge6 : (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogY) = N3.frac (8117076751741749317449) (409408834829648646917961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P08LogY ^ 2) = (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogY) := pow_two q11EdgeS003G015082P08LogY
  have hBridge8 : (q11EdgeS003G015082P08LogY ^ 2) = N3.frac (8117076751741749317449) (409408834829648646917961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P08LogH2 = N3.frac (7734483838657830861043228461189533358875607639145893658430414866645984) (38124058363217635344223135536462216258913451127123403020780142877097045) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P08LogH3 = N3.frac (18915803942235573967272636799357882346093168045) (130367684250665965457695514963806736458872309183) := rfl
  have hInt19 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130367684250665965457695514963806736458872309183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7624811672643527068844627107292443251782690225424680604156028575419409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8117076751741749317449 : Int) * (18915803942235573967272636799357882346093168045 : Int) * (7624811672643527068844627107292443251782690225424680604156028575419409 : Int) = (21934433202860758439720270779418021418583482744242610854877258245315 : Int) * 409408834829648646917961 * 130367684250665965457695514963806736458872309183 := rfl
  have hBridge23 : ((q11EdgeS003G015082P08LogY ^ 2) * q11EdgeS003G015082P08LogH3) = N3.frac (21934433202860758439720270779418021418583482744242610854877258245315) (7624811672643527068844627107292443251782690225424680604156028575419409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7624811672643527068844627107292443251782690225424680604156028575419409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38124058363217635344223135536462216258913451127123403020780142877097045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7624811672643527068844627107292443251782690225424680604156028575419409 + (21934433202860758439720270779418021418583482744242610854877258245315 : Int) * 5) * (38124058363217635344223135536462216258913451127123403020780142877097045 : Int) = (7734483838657830861043228461189533358875607639145893658430414866645984 : Int) * 5 * 7624811672643527068844627107292443251782690225424680604156028575419409 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082P08LogY ^ 2) * q11EdgeS003G015082P08LogH3)) = N3.frac (7734483838657830861043228461189533358875607639145893658430414866645984) (38124058363217635344223135536462216258913451127123403020780142877097045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38124058363217635344223135536462216258913451127123403020780142877097045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38124058363217635344223135536462216258913451127123403020780142877097045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7734483838657830861043228461189533358875607639145893658430414866645984 : Int) * 38124058363217635344223135536462216258913451127123403020780142877097045 = (7734483838657830861043228461189533358875607639145893658430414866645984 : Int) * 38124058363217635344223135536462216258913451127123403020780142877097045 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082P08LogY ^ 2) * q11EdgeS003G015082P08LogH3)) = q11EdgeS003G015082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P08LogY ^ 2) 2 3 q11EdgeS003G015082P08LogH3 q11EdgeS003G015082P08LogH2 q11EdgeS003G015082P08LogH3_exact hBridge32
theorem q11EdgeS003G015082P08LogH1_exact : hsum (q11EdgeS003G015082P08LogY ^ 2) 1 5 = q11EdgeS003G015082P08LogH1 := by
  have hBridge1 : q11EdgeS003G015082P08LogY = N3.frac (90094820893) (639850634781) := rfl
  have hInt2 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90094820893 : Int) * (90094820893 : Int) * (409408834829648646917961 : Int) = (8117076751741749317449 : Int) * 639850634781 * 639850634781 := rfl
  have hBridge6 : (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogY) = N3.frac (8117076751741749317449) (409408834829648646917961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P08LogY ^ 2) = (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogY) := pow_two q11EdgeS003G015082P08LogY
  have hBridge8 : (q11EdgeS003G015082P08LogY ^ 2) = N3.frac (8117076751741749317449) (409408834829648646917961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P08LogH1 = N3.frac (5265556836774309765561231956036758276885829908699178216878806041537671466620580721805900483231) (15608326313462454010580468661621052521536373202424700862903231766873588060323998530453950525245) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P08LogH2 = N3.frac (7734483838657830861043228461189533358875607639145893658430414866645984) (38124058363217635344223135536462216258913451127123403020780142877097045) := rfl
  have hInt19 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38124058363217635344223135536462216258913451127123403020780142877097045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15608326313462454010580468661621052521536373202424700862903231766873588060323998530453950525245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8117076751741749317449 : Int) * (7734483838657830861043228461189533358875607639145893658430414866645984 : Int) * (15608326313462454010580468661621052521536373202424700862903231766873588060323998530453950525245 : Int) = (62781398953491762034409068829740769707038841224277929244395452579808779845914544987916974816 : Int) * 409408834829648646917961 * 38124058363217635344223135536462216258913451127123403020780142877097045 := rfl
  have hBridge23 : ((q11EdgeS003G015082P08LogY ^ 2) * q11EdgeS003G015082P08LogH2) = N3.frac (62781398953491762034409068829740769707038841224277929244395452579808779845914544987916974816) (15608326313462454010580468661621052521536373202424700862903231766873588060323998530453950525245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15608326313462454010580468661621052521536373202424700862903231766873588060323998530453950525245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15608326313462454010580468661621052521536373202424700862903231766873588060323998530453950525245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15608326313462454010580468661621052521536373202424700862903231766873588060323998530453950525245 + (62781398953491762034409068829740769707038841224277929244395452579808779845914544987916974816 : Int) * 3) * (15608326313462454010580468661621052521536373202424700862903231766873588060323998530453950525245 : Int) = (5265556836774309765561231956036758276885829908699178216878806041537671466620580721805900483231 : Int) * 3 * 15608326313462454010580468661621052521536373202424700862903231766873588060323998530453950525245 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082P08LogY ^ 2) * q11EdgeS003G015082P08LogH2)) = N3.frac (5265556836774309765561231956036758276885829908699178216878806041537671466620580721805900483231) (15608326313462454010580468661621052521536373202424700862903231766873588060323998530453950525245) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15608326313462454010580468661621052521536373202424700862903231766873588060323998530453950525245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15608326313462454010580468661621052521536373202424700862903231766873588060323998530453950525245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5265556836774309765561231956036758276885829908699178216878806041537671466620580721805900483231 : Int) * 15608326313462454010580468661621052521536373202424700862903231766873588060323998530453950525245 = (5265556836774309765561231956036758276885829908699178216878806041537671466620580721805900483231 : Int) * 15608326313462454010580468661621052521536373202424700862903231766873588060323998530453950525245 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082P08LogY ^ 2) * q11EdgeS003G015082P08LogH2)) = q11EdgeS003G015082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P08LogY ^ 2) 1 4 q11EdgeS003G015082P08LogH2 q11EdgeS003G015082P08LogH1 q11EdgeS003G015082P08LogH2_exact hBridge32
theorem q11EdgeS003G015082P08LogH0_exact : hsum (q11EdgeS003G015082P08LogY ^ 2) 0 6 = q11EdgeS003G015082P08LogH0 := by
  have hBridge1 : q11EdgeS003G015082P08LogY = N3.frac (90094820893) (639850634781) := rfl
  have hInt2 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90094820893 : Int) * (90094820893 : Int) * (409408834829648646917961 : Int) = (8117076751741749317449 : Int) * 639850634781 * 639850634781 := rfl
  have hBridge6 : (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogY) = N3.frac (8117076751741749317449) (409408834829648646917961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P08LogY ^ 2) = (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogY) := pow_two q11EdgeS003G015082P08LogY
  have hBridge8 : (q11EdgeS003G015082P08LogY ^ 2) = N3.frac (8117076751741749317449) (409408834829648646917961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P08LogH0 = N3.frac (6432927618620364180690280306824206271581285047331680831789503759375395043020790037599358938858540397861120359894623164) (6390186689635608605868504710675478907860762424071403613944393641641154206395943423931482846774430847964541946374425445) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P08LogH1 = N3.frac (5265556836774309765561231956036758276885829908699178216878806041537671466620580721805900483231) (15608326313462454010580468661621052521536373202424700862903231766873588060323998530453950525245) := rfl
  have hInt19 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15608326313462454010580468661621052521536373202424700862903231766873588060323998530453950525245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6390186689635608605868504710675478907860762424071403613944393641641154206395943423931482846774430847964541946374425445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8117076751741749317449 : Int) * (5265556836774309765561231956036758276885829908699178216878806041537671466620580721805900483231 : Int) * (6390186689635608605868504710675478907860762424071403613944393641641154206395943423931482846774430847964541946374425445 : Int) = (42740928984755574821775596148727363720522623260277217845110117734240836624846613667876092084109549896578413520197719 : Int) * 409408834829648646917961 * 15608326313462454010580468661621052521536373202424700862903231766873588060323998530453950525245 := rfl
  have hBridge23 : ((q11EdgeS003G015082P08LogY ^ 2) * q11EdgeS003G015082P08LogH1) = N3.frac (42740928984755574821775596148727363720522623260277217845110117734240836624846613667876092084109549896578413520197719) (6390186689635608605868504710675478907860762424071403613944393641641154206395943423931482846774430847964541946374425445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6390186689635608605868504710675478907860762424071403613944393641641154206395943423931482846774430847964541946374425445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6390186689635608605868504710675478907860762424071403613944393641641154206395943423931482846774430847964541946374425445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6390186689635608605868504710675478907860762424071403613944393641641154206395943423931482846774430847964541946374425445 + (42740928984755574821775596148727363720522623260277217845110117734240836624846613667876092084109549896578413520197719 : Int) * 1) * (6390186689635608605868504710675478907860762424071403613944393641641154206395943423931482846774430847964541946374425445 : Int) = (6432927618620364180690280306824206271581285047331680831789503759375395043020790037599358938858540397861120359894623164 : Int) * 1 * 6390186689635608605868504710675478907860762424071403613944393641641154206395943423931482846774430847964541946374425445 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082P08LogY ^ 2) * q11EdgeS003G015082P08LogH1)) = N3.frac (6432927618620364180690280306824206271581285047331680831789503759375395043020790037599358938858540397861120359894623164) (6390186689635608605868504710675478907860762424071403613944393641641154206395943423931482846774430847964541946374425445) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6390186689635608605868504710675478907860762424071403613944393641641154206395943423931482846774430847964541946374425445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6390186689635608605868504710675478907860762424071403613944393641641154206395943423931482846774430847964541946374425445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6432927618620364180690280306824206271581285047331680831789503759375395043020790037599358938858540397861120359894623164 : Int) * 6390186689635608605868504710675478907860762424071403613944393641641154206395943423931482846774430847964541946374425445 = (6432927618620364180690280306824206271581285047331680831789503759375395043020790037599358938858540397861120359894623164 : Int) * 6390186689635608605868504710675478907860762424071403613944393641641154206395943423931482846774430847964541946374425445 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082P08LogY ^ 2) * q11EdgeS003G015082P08LogH1)) = q11EdgeS003G015082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P08LogY ^ 2) 0 5 q11EdgeS003G015082P08LogH1 q11EdgeS003G015082P08LogH0 q11EdgeS003G015082P08LogH1_exact hBridge32
theorem q11EdgeS003G015082P08LogP0_exact : (q11EdgeS003G015082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G015082P08LogP0 := by
  have hBridge1 : q11EdgeS003G015082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G015082P08LogP1_exact : (q11EdgeS003G015082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G015082P08LogP1 := by
  have hBridge1 : q11EdgeS003G015082P08LogP1 = N3.frac (8117076751741749317449) (409408834829648646917961) := rfl
  have hBridge2 : q11EdgeS003G015082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082P08LogY = N3.frac (90094820893) (639850634781) := rfl
  have hInt4 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90094820893 : Int) * (90094820893 : Int) * (409408834829648646917961 : Int) = (8117076751741749317449 : Int) * 639850634781 * 639850634781 := rfl
  have hBridge8 : (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogY) = N3.frac (8117076751741749317449) (409408834829648646917961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P08LogY ^ 2) = (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogY) := pow_two q11EdgeS003G015082P08LogY
  have hBridge10 : (q11EdgeS003G015082P08LogY ^ 2) = N3.frac (8117076751741749317449) (409408834829648646917961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8117076751741749317449 : Int) * (409408834829648646917961 : Int) = (8117076751741749317449 : Int) * 1 * 409408834829648646917961 := rfl
  have hBridge15 : (q11EdgeS003G015082P08LogP0 * (q11EdgeS003G015082P08LogY ^ 2)) = N3.frac (8117076751741749317449) (409408834829648646917961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8117076751741749317449 : Int) * 409408834829648646917961 = (8117076751741749317449 : Int) * 409408834829648646917961 := rfl
  have hBridge19 : (q11EdgeS003G015082P08LogP0 * (q11EdgeS003G015082P08LogY ^ 2)) = q11EdgeS003G015082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P08LogY ^ 2) 0 q11EdgeS003G015082P08LogP0 q11EdgeS003G015082P08LogP1 q11EdgeS003G015082P08LogP0_exact hBridge19
theorem q11EdgeS003G015082P08LogP2_exact : (q11EdgeS003G015082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G015082P08LogP2 := by
  have hBridge1 : q11EdgeS003G015082P08LogP2 = N3.frac (65886934993666388281020985106334057375867601) (167615594036570527017037090667751518304264397521) := rfl
  have hBridge2 : q11EdgeS003G015082P08LogP1 = N3.frac (8117076751741749317449) (409408834829648646917961) := rfl
  have hBridge3 : q11EdgeS003G015082P08LogY = N3.frac (90094820893) (639850634781) := rfl
  have hInt4 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90094820893 : Int) * (90094820893 : Int) * (409408834829648646917961 : Int) = (8117076751741749317449 : Int) * 639850634781 * 639850634781 := rfl
  have hBridge8 : (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogY) = N3.frac (8117076751741749317449) (409408834829648646917961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P08LogY ^ 2) = (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogY) := pow_two q11EdgeS003G015082P08LogY
  have hBridge10 : (q11EdgeS003G015082P08LogY ^ 2) = N3.frac (8117076751741749317449) (409408834829648646917961) := hBridge9.trans hBridge8
  have hInt11 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (167615594036570527017037090667751518304264397521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8117076751741749317449 : Int) * (8117076751741749317449 : Int) * (167615594036570527017037090667751518304264397521 : Int) = (65886934993666388281020985106334057375867601 : Int) * 409408834829648646917961 * 409408834829648646917961 := rfl
  have hBridge15 : (q11EdgeS003G015082P08LogP1 * (q11EdgeS003G015082P08LogY ^ 2)) = N3.frac (65886934993666388281020985106334057375867601) (167615594036570527017037090667751518304264397521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (167615594036570527017037090667751518304264397521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (167615594036570527017037090667751518304264397521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65886934993666388281020985106334057375867601 : Int) * 167615594036570527017037090667751518304264397521 = (65886934993666388281020985106334057375867601 : Int) * 167615594036570527017037090667751518304264397521 := rfl
  have hBridge19 : (q11EdgeS003G015082P08LogP1 * (q11EdgeS003G015082P08LogY ^ 2)) = q11EdgeS003G015082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P08LogY ^ 2) 1 q11EdgeS003G015082P08LogP1 q11EdgeS003G015082P08LogP2 q11EdgeS003G015082P08LogP1_exact hBridge19
theorem q11EdgeS003G015082P08LogP3_exact : (q11EdgeS003G015082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G015082P08LogP3 := by
  have hBridge1 : q11EdgeS003G015082P08LogP3 = N3.frac (534809308280609361626372969395201768068623854276376948085943069849) (68623305053791743619601643965631989266044212028822125437404257178774681) := rfl
  have hBridge2 : q11EdgeS003G015082P08LogP2 = N3.frac (65886934993666388281020985106334057375867601) (167615594036570527017037090667751518304264397521) := rfl
  have hBridge3 : q11EdgeS003G015082P08LogY = N3.frac (90094820893) (639850634781) := rfl
  have hInt4 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90094820893 : Int) * (90094820893 : Int) * (409408834829648646917961 : Int) = (8117076751741749317449 : Int) * 639850634781 * 639850634781 := rfl
  have hBridge8 : (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogY) = N3.frac (8117076751741749317449) (409408834829648646917961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P08LogY ^ 2) = (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogY) := pow_two q11EdgeS003G015082P08LogY
  have hBridge10 : (q11EdgeS003G015082P08LogY ^ 2) = N3.frac (8117076751741749317449) (409408834829648646917961) := hBridge9.trans hBridge8
  have hInt11 : (167615594036570527017037090667751518304264397521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (68623305053791743619601643965631989266044212028822125437404257178774681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65886934993666388281020985106334057375867601 : Int) * (8117076751741749317449 : Int) * (68623305053791743619601643965631989266044212028822125437404257178774681 : Int) = (534809308280609361626372969395201768068623854276376948085943069849 : Int) * 167615594036570527017037090667751518304264397521 * 409408834829648646917961 := rfl
  have hBridge15 : (q11EdgeS003G015082P08LogP2 * (q11EdgeS003G015082P08LogY ^ 2)) = N3.frac (534809308280609361626372969395201768068623854276376948085943069849) (68623305053791743619601643965631989266044212028822125437404257178774681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (68623305053791743619601643965631989266044212028822125437404257178774681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (68623305053791743619601643965631989266044212028822125437404257178774681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (534809308280609361626372969395201768068623854276376948085943069849 : Int) * 68623305053791743619601643965631989266044212028822125437404257178774681 = (534809308280609361626372969395201768068623854276376948085943069849 : Int) * 68623305053791743619601643965631989266044212028822125437404257178774681 := rfl
  have hBridge19 : (q11EdgeS003G015082P08LogP2 * (q11EdgeS003G015082P08LogY ^ 2)) = q11EdgeS003G015082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P08LogY ^ 2) 2 q11EdgeS003G015082P08LogP2 q11EdgeS003G015082P08LogP3 q11EdgeS003G015082P08LogP2_exact hBridge19
theorem q11EdgeS003G015082P08LogP4_exact : (q11EdgeS003G015082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G015082P08LogP4 := by
  have hBridge1 : q11EdgeS003G015082P08LogP4 = N3.frac (4341088202859620472752897396080788565150315137911331000722964683228272959650967481495201) (28094987364232417219044843590917894538765471764364461553225817180372458508583197354817110945441) := rfl
  have hBridge2 : q11EdgeS003G015082P08LogP3 = N3.frac (534809308280609361626372969395201768068623854276376948085943069849) (68623305053791743619601643965631989266044212028822125437404257178774681) := rfl
  have hBridge3 : q11EdgeS003G015082P08LogY = N3.frac (90094820893) (639850634781) := rfl
  have hInt4 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90094820893 : Int) * (90094820893 : Int) * (409408834829648646917961 : Int) = (8117076751741749317449 : Int) * 639850634781 * 639850634781 := rfl
  have hBridge8 : (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogY) = N3.frac (8117076751741749317449) (409408834829648646917961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P08LogY ^ 2) = (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogY) := pow_two q11EdgeS003G015082P08LogY
  have hBridge10 : (q11EdgeS003G015082P08LogY ^ 2) = N3.frac (8117076751741749317449) (409408834829648646917961) := hBridge9.trans hBridge8
  have hInt11 : (68623305053791743619601643965631989266044212028822125437404257178774681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28094987364232417219044843590917894538765471764364461553225817180372458508583197354817110945441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (534809308280609361626372969395201768068623854276376948085943069849 : Int) * (8117076751741749317449 : Int) * (28094987364232417219044843590917894538765471764364461553225817180372458508583197354817110945441 : Int) = (4341088202859620472752897396080788565150315137911331000722964683228272959650967481495201 : Int) * 68623305053791743619601643965631989266044212028822125437404257178774681 * 409408834829648646917961 := rfl
  have hBridge15 : (q11EdgeS003G015082P08LogP3 * (q11EdgeS003G015082P08LogY ^ 2)) = N3.frac (4341088202859620472752897396080788565150315137911331000722964683228272959650967481495201) (28094987364232417219044843590917894538765471764364461553225817180372458508583197354817110945441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28094987364232417219044843590917894538765471764364461553225817180372458508583197354817110945441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28094987364232417219044843590917894538765471764364461553225817180372458508583197354817110945441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4341088202859620472752897396080788565150315137911331000722964683228272959650967481495201 : Int) * 28094987364232417219044843590917894538765471764364461553225817180372458508583197354817110945441 = (4341088202859620472752897396080788565150315137911331000722964683228272959650967481495201 : Int) * 28094987364232417219044843590917894538765471764364461553225817180372458508583197354817110945441 := rfl
  have hBridge19 : (q11EdgeS003G015082P08LogP3 * (q11EdgeS003G015082P08LogY ^ 2)) = q11EdgeS003G015082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P08LogY ^ 2) 3 q11EdgeS003G015082P08LogP3 q11EdgeS003G015082P08LogP4 q11EdgeS003G015082P08LogP3_exact hBridge19
theorem q11EdgeS003G015082P08LogP5_exact : (q11EdgeS003G015082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G015082P08LogP5 := by
  have hBridge1 : q11EdgeS003G015082P08LogP5 = N3.frac (35236946128692196267523201957243455725508326152125353887066922895295667245989133184381887001843510879719062249) (11502336041344095490563308479215862034149372363328526505099908554954077571512698163076669124193975526336175503473965801) := rfl
  have hBridge2 : q11EdgeS003G015082P08LogP4 = N3.frac (4341088202859620472752897396080788565150315137911331000722964683228272959650967481495201) (28094987364232417219044843590917894538765471764364461553225817180372458508583197354817110945441) := rfl
  have hBridge3 : q11EdgeS003G015082P08LogY = N3.frac (90094820893) (639850634781) := rfl
  have hInt4 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90094820893 : Int) * (90094820893 : Int) * (409408834829648646917961 : Int) = (8117076751741749317449 : Int) * 639850634781 * 639850634781 := rfl
  have hBridge8 : (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogY) = N3.frac (8117076751741749317449) (409408834829648646917961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P08LogY ^ 2) = (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogY) := pow_two q11EdgeS003G015082P08LogY
  have hBridge10 : (q11EdgeS003G015082P08LogY ^ 2) = N3.frac (8117076751741749317449) (409408834829648646917961) := hBridge9.trans hBridge8
  have hInt11 : (28094987364232417219044843590917894538765471764364461553225817180372458508583197354817110945441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11502336041344095490563308479215862034149372363328526505099908554954077571512698163076669124193975526336175503473965801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4341088202859620472752897396080788565150315137911331000722964683228272959650967481495201 : Int) * (8117076751741749317449 : Int) * (11502336041344095490563308479215862034149372363328526505099908554954077571512698163076669124193975526336175503473965801 : Int) = (35236946128692196267523201957243455725508326152125353887066922895295667245989133184381887001843510879719062249 : Int) * 28094987364232417219044843590917894538765471764364461553225817180372458508583197354817110945441 * 409408834829648646917961 := rfl
  have hBridge15 : (q11EdgeS003G015082P08LogP4 * (q11EdgeS003G015082P08LogY ^ 2)) = N3.frac (35236946128692196267523201957243455725508326152125353887066922895295667245989133184381887001843510879719062249) (11502336041344095490563308479215862034149372363328526505099908554954077571512698163076669124193975526336175503473965801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11502336041344095490563308479215862034149372363328526505099908554954077571512698163076669124193975526336175503473965801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11502336041344095490563308479215862034149372363328526505099908554954077571512698163076669124193975526336175503473965801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35236946128692196267523201957243455725508326152125353887066922895295667245989133184381887001843510879719062249 : Int) * 11502336041344095490563308479215862034149372363328526505099908554954077571512698163076669124193975526336175503473965801 = (35236946128692196267523201957243455725508326152125353887066922895295667245989133184381887001843510879719062249 : Int) * 11502336041344095490563308479215862034149372363328526505099908554954077571512698163076669124193975526336175503473965801 := rfl
  have hBridge19 : (q11EdgeS003G015082P08LogP4 * (q11EdgeS003G015082P08LogY ^ 2)) = q11EdgeS003G015082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P08LogY ^ 2) 4 q11EdgeS003G015082P08LogP4 q11EdgeS003G015082P08LogP5 q11EdgeS003G015082P08LogP4_exact hBridge19
theorem q11EdgeS003G015082P08LogP6_exact : (q11EdgeS003G015082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G015082P08LogP6 := by
  have hBridge1 : q11EdgeS003G015082P08LogP6 = N3.frac (286020996223583861098186178456666630973977786032259851296263857200933536959620863042348276410559476852559226792621092959070092882801) (4709157996505759460673006866346901207380707014346460867106172687135042568588049577537839163166670361615389807592810603349912058394420566651761) := rfl
  have hBridge2 : q11EdgeS003G015082P08LogP5 = N3.frac (35236946128692196267523201957243455725508326152125353887066922895295667245989133184381887001843510879719062249) (11502336041344095490563308479215862034149372363328526505099908554954077571512698163076669124193975526336175503473965801) := rfl
  have hBridge3 : q11EdgeS003G015082P08LogY = N3.frac (90094820893) (639850634781) := rfl
  have hInt4 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90094820893 : Int) * (90094820893 : Int) * (409408834829648646917961 : Int) = (8117076751741749317449 : Int) * 639850634781 * 639850634781 := rfl
  have hBridge8 : (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogY) = N3.frac (8117076751741749317449) (409408834829648646917961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P08LogY ^ 2) = (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogY) := pow_two q11EdgeS003G015082P08LogY
  have hBridge10 : (q11EdgeS003G015082P08LogY ^ 2) = N3.frac (8117076751741749317449) (409408834829648646917961) := hBridge9.trans hBridge8
  have hInt11 : (11502336041344095490563308479215862034149372363328526505099908554954077571512698163076669124193975526336175503473965801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4709157996505759460673006866346901207380707014346460867106172687135042568588049577537839163166670361615389807592810603349912058394420566651761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35236946128692196267523201957243455725508326152125353887066922895295667245989133184381887001843510879719062249 : Int) * (8117076751741749317449 : Int) * (4709157996505759460673006866346901207380707014346460867106172687135042568588049577537839163166670361615389807592810603349912058394420566651761 : Int) = (286020996223583861098186178456666630973977786032259851296263857200933536959620863042348276410559476852559226792621092959070092882801 : Int) * 11502336041344095490563308479215862034149372363328526505099908554954077571512698163076669124193975526336175503473965801 * 409408834829648646917961 := rfl
  have hBridge15 : (q11EdgeS003G015082P08LogP5 * (q11EdgeS003G015082P08LogY ^ 2)) = N3.frac (286020996223583861098186178456666630973977786032259851296263857200933536959620863042348276410559476852559226792621092959070092882801) (4709157996505759460673006866346901207380707014346460867106172687135042568588049577537839163166670361615389807592810603349912058394420566651761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4709157996505759460673006866346901207380707014346460867106172687135042568588049577537839163166670361615389807592810603349912058394420566651761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4709157996505759460673006866346901207380707014346460867106172687135042568588049577537839163166670361615389807592810603349912058394420566651761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (286020996223583861098186178456666630973977786032259851296263857200933536959620863042348276410559476852559226792621092959070092882801 : Int) * 4709157996505759460673006866346901207380707014346460867106172687135042568588049577537839163166670361615389807592810603349912058394420566651761 = (286020996223583861098186178456666630973977786032259851296263857200933536959620863042348276410559476852559226792621092959070092882801 : Int) * 4709157996505759460673006866346901207380707014346460867106172687135042568588049577537839163166670361615389807592810603349912058394420566651761 := rfl
  have hBridge19 : (q11EdgeS003G015082P08LogP5 * (q11EdgeS003G015082P08LogY ^ 2)) = q11EdgeS003G015082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P08LogY ^ 2) 5 q11EdgeS003G015082P08LogP5 q11EdgeS003G015082P08LogP6 q11EdgeS003G015082P08LogP5_exact hBridge19
def q11EdgeS003G015082P08LogPositive : QI := ⟨((311706717623 : Rat) / 1099511627776), ((311706717663 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G015082P08LogPositive_exact : logPos q11EdgeS003G015082P08LogArgument q11EdgeS003G015082P08LogK = q11EdgeS003G015082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G015082P08LogArgument q11EdgeS003G015082P08LogK q11EdgeS003G015082P08LogDown q11EdgeS003G015082P08LogUp q11EdgeS003G015082P08LogY q11EdgeS003G015082P08LogH0 q11EdgeS003G015082P08LogP6 q11EdgeS003G015082P08LogPositive
    q11EdgeS003G015082P08LogDown_exact q11EdgeS003G015082P08LogUp_exact q11EdgeS003G015082P08LogY_exact q11EdgeS003G015082P08LogH0_exact q11EdgeS003G015082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P08LogDown = N3.frac (364972727837) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G015082P08LogUp = N3.frac (1459890911349) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G015082P08LogY = N3.frac (90094820893) (639850634781) := rfl
  have hBridge7 : q11EdgeS003G015082P08LogH0 = N3.frac (6432927618620364180690280306824206271581285047331680831789503759375395043020790037599358938858540397861120359894623164) (6390186689635608605868504710675478907860762424071403613944393641641154206395943423931482846774430847964541946374425445) := rfl
  have hBridge8 : q11EdgeS003G015082P08LogP6 = N3.frac (286020996223583861098186178456666630973977786032259851296263857200933536959620863042348276410559476852559226792621092959070092882801) (4709157996505759460673006866346901207380707014346460867106172687135042568588049577537839163166670361615389807592810603349912058394420566651761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (364972727837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364972727836 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G015082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (639850634781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 639850634780 rfl
  have hInt15 : (0 : Int) * 639850634781 ≤ (90094820893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90094820893 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G015082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6390186689635608605868504710675478907860762424071403613944393641641154206395943423931482846774430847964541946374425445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4088765009732441200046229180940993926485885447804719916851977734840232753575952690025921886159232536390100266167577382487408402545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90094820893 : Int) * (6432927618620364180690280306824206271581285047331680831789503759375395043020790037599358938858540397861120359894623164 : Int) * (4088765009732441200046229180940993926485885447804719916851977734840232753575952690025921886159232536390100266167577382487408402545 : Int) = (579573461617234722621723493349291949675003192230126812104716601878276385952078108112872979288078735008702599113021774314308965452 : Int) * 639850634781 * 6390186689635608605868504710675478907860762424071403613944393641641154206395943423931482846774430847964541946374425445 := rfl
  have hBridge21 : (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogH0) = N3.frac (579573461617234722621723493349291949675003192230126812104716601878276385952078108112872979288078735008702599113021774314308965452) (4088765009732441200046229180940993926485885447804719916851977734840232753575952690025921886159232536390100266167577382487408402545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4088765009732441200046229180940993926485885447804719916851977734840232753575952690025921886159232536390100266167577382487408402545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4088765009732441200046229180940993926485885447804719916851977734840232753575952690025921886159232536390100266167577382487408402545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (579573461617234722621723493349291949675003192230126812104716601878276385952078108112872979288078735008702599113021774314308965452 : Int) * (4088765009732441200046229180940993926485885447804719916851977734840232753575952690025921886159232536390100266167577382487408402545 : Int) = (1159146923234469445243446986698583899350006384460253624209433203756552771904156216225745958576157470017405198226043548628617930904 : Int) * 1 * 4088765009732441200046229180940993926485885447804719916851977734840232753575952690025921886159232536390100266167577382487408402545 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogH0)) = N3.frac (1159146923234469445243446986698583899350006384460253624209433203756552771904156216225745958576157470017405198226043548628617930904) (4088765009732441200046229180940993926485885447804719916851977734840232753575952690025921886159232536390100266167577382487408402545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4709157996505759460673006866346901207380707014346460867106172687135042568588049577537839163166670361615389807592810603349912058394420566651761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3013157733348232370834119648904036364094840705462162259678660276386761499780520253078285267599275864981785984967017318125348835624196339240810995621499341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90094820893 : Int) * (286020996223583861098186178456666630973977786032259851296263857200933536959620863042348276410559476852559226792621092959070092882801 : Int) * (3013157733348232370834119648904036364094840705462162259678660276386761499780520253078285267599275864981785984967017318125348835624196339240810995621499341 : Int) = (25769010426401217348206474035221515279410254776337128422571706094587435324774037428986451037336613000955102906555764224161323398108830135161293 : Int) * 639850634781 * 4709157996505759460673006866346901207380707014346460867106172687135042568588049577537839163166670361615389807592810603349912058394420566651761 := rfl
  have hBridge31 : (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogP6) = N3.frac (25769010426401217348206474035221515279410254776337128422571706094587435324774037428986451037336613000955102906555764224161323398108830135161293) (3013157733348232370834119648904036364094840705462162259678660276386761499780520253078285267599275864981785984967017318125348835624196339240810995621499341) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (639850634781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (90094820893 : Int) * (90094820893 : Int) * (409408834829648646917961 : Int) = (8117076751741749317449 : Int) * 639850634781 * 639850634781 := rfl
  have hBridge36 : (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogY) = N3.frac (8117076751741749317449) (409408834829648646917961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G015082P08LogY ^ 2) = (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogY) := pow_two q11EdgeS003G015082P08LogY
  have hBridge38 : (q11EdgeS003G015082P08LogY ^ 2) = N3.frac (8117076751741749317449) (409408834829648646917961) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 409408834829648646917961 - (8117076751741749317449 : Int) * 1) * (409408834829648646917961 : Int) = (401291758077906897600512 : Int) * 1 * 409408834829648646917961 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G015082P08LogY ^ 2)) = N3.frac (401291758077906897600512) (409408834829648646917961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3013157733348232370834119648904036364094840705462162259678660276386761499780520253078285267599275864981785984967017318125348835624196339240810995621499341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (409408834829648646917961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2953417858421330584303132926502291048176544719029591202808122966658269140078605835277439029266950592340027182615100706622566423743099150185315605489385472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (401291758077906897600512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (25769010426401217348206474035221515279410254776337128422571706094587435324774037428986451037336613000955102906555764224161323398108830135161293 : Int) * 409408834829648646917961 * (2953417858421330584303132926502291048176544719029591202808122966658269140078605835277439029266950592340027182615100706622566423743099150185315605489385472 : Int) = (25769010426401217348206474035221515279410254776337128422571706094587435324774037428986451037336613000955102906555764224161323398108830135161293 : Int) * 3013157733348232370834119648904036364094840705462162259678660276386761499780520253078285267599275864981785984967017318125348835624196339240810995621499341 * (401291758077906897600512 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogP6) / ((1 : Rat) - (q11EdgeS003G015082P08LogY ^ 2))) = N3.frac (25769010426401217348206474035221515279410254776337128422571706094587435324774037428986451037336613000955102906555764224161323398108830135161293) (2953417858421330584303132926502291048176544719029591202808122966658269140078605835277439029266950592340027182615100706622566423743099150185315605489385472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2953417858421330584303132926502291048176544719029591202808122966658269140078605835277439029266950592340027182615100706622566423743099150185315605489385472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1476708929210665292151566463251145524088272359514795601404061483329134570039302917638719514633475296170013591307550353311283211871549575092657802744692736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (25769010426401217348206474035221515279410254776337128422571706094587435324774037428986451037336613000955102906555764224161323398108830135161293 : Int) * (1476708929210665292151566463251145524088272359514795601404061483329134570039302917638719514633475296170013591307550353311283211871549575092657802744692736 : Int) = (25769010426401217348206474035221515279410254776337128422571706094587435324774037428986451037336613000955102906555764224161323398108830135161293 : Int) * 1 * 2953417858421330584303132926502291048176544719029591202808122966658269140078605835277439029266950592340027182615100706622566423743099150185315605489385472 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogP6) / ((1 : Rat) - (q11EdgeS003G015082P08LogY ^ 2)))) = N3.frac (25769010426401217348206474035221515279410254776337128422571706094587435324774037428986451037336613000955102906555764224161323398108830135161293) (1476708929210665292151566463251145524088272359514795601404061483329134570039302917638719514633475296170013591307550353311283211871549575092657802744692736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G015082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G015082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G015082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G015082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1459890911349 : Int) * 274877906944 - (364972727837 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G015082P08LogUp - q11EdgeS003G015082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1459890911348 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (364972727837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1459890911348 : Int) = (1 : Int) * 1099511627776 * (364972727837 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G015082P08LogUp - q11EdgeS003G015082P08LogDown) / q11EdgeS003G015082P08LogDown) = N3.frac (1) (1459890911348) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4088765009732441200046229180940993926485885447804719916851977734840232753575952690025921886159232536390100266167577382487408402545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1476708929210665292151566463251145524088272359514795601404061483329134570039302917638719514633475296170013591307550353311283211871549575092657802744692736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1159146923234469445243446986698583899350006384460253624209433203756552771904156216225745958576157470017405198226043548628617930904 : Int) * 1476708929210665292151566463251145524088272359514795601404061483329134570039302917638719514633475296170013591307550353311283211871549575092657802744692736 - (25769010426401217348206474035221515279410254776337128422571706094587435324774037428986451037336613000955102906555764224161323398108830135161293 : Int) * 4088765009732441200046229180940993926485885447804719916851977734840232753575952690025921886159232536390100266167577382487408402545) * (7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680 : Int) = (2093202480000260685259311617868543059875597483053571467145063866603523961250562321882744302127993176814856193540432445321524227951131897965574300473796351 : Int) * 4088765009732441200046229180940993926485885447804719916851977734840232753575952690025921886159232536390100266167577382487408402545 * 1476708929210665292151566463251145524088272359514795601404061483329134570039302917638719514633475296170013591307550353311283211871549575092657802744692736 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogP6) / ((1 : Rat) - (q11EdgeS003G015082P08LogY ^ 2))))) = N3.frac (2093202480000260685259311617868543059875597483053571467145063866603523961250562321882744302127993176814856193540432445321524227951131897965574300473796351) (7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G015082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2093202480000260685259311617868543059875597483053571467145063866603523961250562321882744302127993176814856193540432445321524227951131897965574300473796351 : Int) * 1 + (0 : Int) * 7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680) * (7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680 : Int) = (2093202480000260685259311617868543059875597483053571467145063866603523961250562321882744302127993176814856193540432445321524227951131897965574300473796351 : Int) * 7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogP6) / ((1 : Rat) - (q11EdgeS003G015082P08LogY ^ 2))))) + ((q11EdgeS003G015082P08LogK : Rat) * L2.lo)) = N3.frac (2093202480000260685259311617868543059875597483053571467145063866603523961250562321882744302127993176814856193540432445321524227951131897965574300473796351) (7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4088765009732441200046229180940993926485885447804719916851977734840232753575952690025921886159232536390100266167577382487408402545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1476708929210665292151566463251145524088272359514795601404061483329134570039302917638719514633475296170013591307550353311283211871549575092657802744692736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1159146923234469445243446986698583899350006384460253624209433203756552771904156216225745958576157470017405198226043548628617930904 : Int) * 1476708929210665292151566463251145524088272359514795601404061483329134570039302917638719514633475296170013591307550353311283211871549575092657802744692736 + (25769010426401217348206474035221515279410254776337128422571706094587435324774037428986451037336613000955102906555764224161323398108830135161293 : Int) * 4088765009732441200046229180940993926485885447804719916851977734840232753575952690025921886159232536390100266167577382487408402545) * (7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680 : Int) = (2093202480257950789523323791350607800227812635847674014908435150829241022196436675130484676417857687188222323549983474387081870192745131946662601825409281 : Int) * 4088765009732441200046229180940993926485885447804719916851977734840232753575952690025921886159232536390100266167577382487408402545 * 1476708929210665292151566463251145524088272359514795601404061483329134570039302917638719514633475296170013591307550353311283211871549575092657802744692736 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogP6) / ((1 : Rat) - (q11EdgeS003G015082P08LogY ^ 2))))) = N3.frac (2093202480257950789523323791350607800227812635847674014908435150829241022196436675130484676417857687188222323549983474387081870192745131946662601825409281) (7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1459890911348 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2093202480257950789523323791350607800227812635847674014908435150829241022196436675130484676417857687188222323549983474387081870192745131946662601825409281 : Int) * 1459890911348 + (1 : Int) * 7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680) * (7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680 : Int) = (2093202480263008389778698818869966966057648217248631568695165143895988918285925655455436058648300600437494030722152802222990854545384950186231798737885441 : Int) * 7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680 * 1459890911348 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogP6) / ((1 : Rat) - (q11EdgeS003G015082P08LogY ^ 2))))) + ((q11EdgeS003G015082P08LogUp - q11EdgeS003G015082P08LogDown) / q11EdgeS003G015082P08LogDown)) = N3.frac (2093202480263008389778698818869966966057648217248631568695165143895988918285925655455436058648300600437494030722152802222990854545384950186231798737885441) (7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G015082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2093202480263008389778698818869966966057648217248631568695165143895988918285925655455436058648300600437494030722152802222990854545384950186231798737885441 : Int) * 1 + (0 : Int) * 7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680) * (7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680 : Int) = (2093202480263008389778698818869966966057648217248631568695165143895988918285925655455436058648300600437494030722152802222990854545384950186231798737885441 : Int) * 7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogP6) / ((1 : Rat) - (q11EdgeS003G015082P08LogY ^ 2))))) + ((q11EdgeS003G015082P08LogUp - q11EdgeS003G015082P08LogDown) / q11EdgeS003G015082P08LogDown)) + ((q11EdgeS003G015082P08LogK : Rat) * L2.hi)) = N3.frac (2093202480263008389778698818869966966057648217248631568695165143895988918285925655455436058648300600437494030722152802222990854545384950186231798737885441) (7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (311706717623 : Int) * 7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680 ≤ (2093202480000260685259311617868543059875597483053571467145063866603523961250562321882744302127993176814856193540432445321524227951131897965574300473796351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5688998450527297235161745308048736186829289763926399945695798091382774327768404242957416103860316810122547789163023850842786759541343021078488811082612736 rfl
  have hInt114 : (2093202480000260685259311617868543059875597483053571467145063866603523961250562321882744302127993176814856193540432445321524227951131897965574300473796351 : Int) * 1099511627776 < ((311706717623 : Int)+1) * 7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1694546195526029225596087008206991433612072033647578061324509325262898522428110345236181469307059670727520167374727915713629299816404854384800202640850943 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogP6) / ((1 : Rat) - (q11EdgeS003G015082P08LogY ^ 2))))) + ((q11EdgeS003G015082P08LogK : Rat) * L2.lo))) = N3.frac (311706717623) 1099511627776 := root129_rdn_cert (311706717623 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((311706717663 : Int)-1) * 7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680 < (2093202480263008389778698818869966966057648217248631568695165143895988918285925655455436058648300600437494030722152802222990854545384950186231798737885441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6624913544966458388702381354102271138242617012044973885398699771591775262200318136946987697595957179571303412957951203529304978580633327338706947650093055 rfl
  have hInt118 : (2093202480263008389778698818869966966057648217248631568695165143895988918285925655455436058648300600437494030722152802222990854545384950186231798737885441 : Int) * 1099511627776 ≤ (311706717663 : Int) * 7383544646053326460757832316255727620441361797573978007020307416645672850196514588193597573167376480850067956537751766556416059357747875463289013723463680 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 758631101086868072055450962153456482198744785529004121621607645053897587996196451246609875571419301278764543579800563027111080777114548124582066073370624 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogP6) / ((1 : Rat) - (q11EdgeS003G015082P08LogY ^ 2))))) + ((q11EdgeS003G015082P08LogUp - q11EdgeS003G015082P08LogDown) / q11EdgeS003G015082P08LogDown)) + ((q11EdgeS003G015082P08LogK : Rat) * L2.hi))) = N3.frac (311706717663) 1099511627776 := root129_rup_cert (311706717663 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G015082P08LogPositive.lo = N3.frac (311706717623) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G015082P08LogPositive.hi = N3.frac (311706717663) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (311706717623 : Int) * 1099511627776 = (311706717623 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogP6) / ((1 : Rat) - (q11EdgeS003G015082P08LogY ^ 2))))) + ((q11EdgeS003G015082P08LogK : Rat) * L2.lo))) = q11EdgeS003G015082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (311706717663 : Int) * 1099511627776 = (311706717663 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082P08LogY * q11EdgeS003G015082P08LogP6) / ((1 : Rat) - (q11EdgeS003G015082P08LogY ^ 2))))) + ((q11EdgeS003G015082P08LogUp - q11EdgeS003G015082P08LogDown) / q11EdgeS003G015082P08LogDown)) + ((q11EdgeS003G015082P08LogK : Rat) * L2.hi))) = q11EdgeS003G015082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G015082P08LogValue : QI := ⟨((311706717623 : Rat) / 1099511627776), ((311706717663 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G015082P08LogValue_exact : logI q11EdgeS003G015082P08LogArgument = q11EdgeS003G015082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G015082P08LogArgument q11EdgeS003G015082P08LogK q11EdgeS003G015082P08LogPositive q11EdgeS003G015082P08LogValue q11EdgeS003G015082P08LogK_exact q11EdgeS003G015082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P08LogArgument = N3.frac (34185957588160832461712418478349312864628161) (25747031906735761170500941393434354025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25747031906735761170500941393434354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25747031906735761170500941393434354024999999 rfl
  have hInt7 : (0 : Int) * 25747031906735761170500941393434354025000000 < (34185957588160832461712418478349312864628161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34185957588160832461712418478349312864628160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G015082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082P08LogPositive.lo = N3.frac (311706717623) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G015082P08LogPositive.hi = N3.frac (311706717663) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G015082P08LogValue.lo = N3.frac (311706717623) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G015082P08LogValue.hi = N3.frac (311706717663) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (311706717623 : Int) * 1099511627776 = (311706717623 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G015082P08LogPositive.lo = q11EdgeS003G015082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (311706717663 : Int) * 1099511627776 = (311706717663 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G015082P08LogPositive.hi = q11EdgeS003G015082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G015082P08AtanMagnitude : Rat := ((5678170522457900665631 : Rat) / 1394394888850000000000)
def q11EdgeS003G015082P08AtanReduced : Rat := ((1394394888850000000000 : Rat) / 5678170522457900665631)
def q11EdgeS003G015082P08AtanRatio : Rat := ((-100590967057900665631 : Rat) / 24107076978681602662524)
def q11EdgeS003G015082P08AtanDown : Rat := ((-4587903297 : Rat) / 1099511627776)
def q11EdgeS003G015082P08AtanUp : Rat := ((-71685989 : Rat) / 17179869184)
def q11EdgeS003G015082P08AtanIndex : Nat := 1
theorem q11EdgeS003G015082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G015082P08AtanArgument = q11EdgeS003G015082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G015082P08AtanArgument = N3.frac (5678170522457900665631) (1394394888850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt5 : (0 : Int) * 1394394888850000000000 ≤ (5678170522457900665631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5678170522457900665631 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G015082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G015082P08AtanMagnitude = N3.frac (5678170522457900665631) (1394394888850000000000) := rfl
  have hInt8 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5678170522457900665631 : Int) * 1394394888850000000000 = (5678170522457900665631 : Int) * 1394394888850000000000 := rfl
  have hBridge11 : q11EdgeS003G015082P08AtanArgument = q11EdgeS003G015082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G015082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G015082P08AtanMagnitude = q11EdgeS003G015082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G015082P08AtanMagnitude = N3.frac (5678170522457900665631) (1394394888850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt5 : (1 : Int) * 1394394888850000000000 < (5678170522457900665631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4283775633607900665630 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G015082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5678170522457900665631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5678170522457900665631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1394394888850000000000 * (5678170522457900665631 : Int) = (1394394888850000000000 : Int) * 1 * (5678170522457900665631 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G015082P08AtanMagnitude) = N3.frac (1394394888850000000000) (5678170522457900665631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G015082P08AtanReduced = N3.frac (1394394888850000000000) (5678170522457900665631) := rfl
  have hInt14 : (5678170522457900665631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5678170522457900665631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1394394888850000000000 : Int) * 5678170522457900665631 = (1394394888850000000000 : Int) * 5678170522457900665631 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G015082P08AtanMagnitude) = q11EdgeS003G015082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G015082P08AtanIndex_exact : atIdx q11EdgeS003G015082P08AtanReduced = q11EdgeS003G015082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G015082P08AtanReduced = N3.frac (1394394888850000000000) (5678170522457900665631) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5678170522457900665631 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5678170522457900665630 rfl
  have hInt12 : (1 : Int) * 5678170522457900665631 ≤ (1394394888850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5476988588342099334369 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G015082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5678170522457900665631 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5678170522457900665630 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1394394888850000000000 : Int) * 8 < (3 : Int) * 5678170522457900665631 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5879352456573701996892 rfl
  have hBridge25 : q11EdgeS003G015082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G015082P08AtanIndex]
theorem q11EdgeS003G015082P08AtanRatio_exact : (q11EdgeS003G015082P08AtanReduced - (q11EdgeS003G015082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G015082P08AtanReduced * ((q11EdgeS003G015082P08AtanIndex : Rat) / 4)) = q11EdgeS003G015082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G015082P08AtanReduced = N3.frac (1394394888850000000000) (5678170522457900665631) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G015082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G015082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G015082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G015082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5678170522457900665631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22712682089831602662524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1394394888850000000000 : Int) * 4 - (1 : Int) * 5678170522457900665631) * (22712682089831602662524 : Int) = (-100590967057900665631 : Int) * 5678170522457900665631 * 4 := rfl
  have hBridge16 : (q11EdgeS003G015082P08AtanReduced - ((q11EdgeS003G015082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-100590967057900665631) (22712682089831602662524) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5678170522457900665631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5678170522457900665631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1394394888850000000000 : Int) * (1 : Int) * (5678170522457900665631 : Int) = (348598722212500000000 : Int) * 5678170522457900665631 * 4 := rfl
  have hBridge22 : (q11EdgeS003G015082P08AtanReduced * ((q11EdgeS003G015082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (348598722212500000000) (5678170522457900665631) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5678170522457900665631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5678170522457900665631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5678170522457900665631 + (348598722212500000000 : Int) * 1) * (5678170522457900665631 : Int) = (6026769244670400665631 : Int) * 1 * 5678170522457900665631 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G015082P08AtanReduced * ((q11EdgeS003G015082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6026769244670400665631) (5678170522457900665631) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22712682089831602662524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5678170522457900665631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24107076978681602662524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6026769244670400665631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-100590967057900665631 : Int) * 5678170522457900665631 * (24107076978681602662524 : Int) = (-100590967057900665631 : Int) * 22712682089831602662524 * (6026769244670400665631 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G015082P08AtanReduced - ((q11EdgeS003G015082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082P08AtanReduced * ((q11EdgeS003G015082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-100590967057900665631) (24107076978681602662524) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G015082P08AtanRatio = N3.frac (-100590967057900665631) (24107076978681602662524) := rfl
  have hInt35 : (24107076978681602662524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24107076978681602662524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-100590967057900665631 : Int) * 24107076978681602662524 = (-100590967057900665631 : Int) * 24107076978681602662524 := rfl
  have hBridge38 : ((q11EdgeS003G015082P08AtanReduced - ((q11EdgeS003G015082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082P08AtanReduced * ((q11EdgeS003G015082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G015082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G015082P08AtanDown_exact : rdn q11EdgeS003G015082P08AtanRatio = q11EdgeS003G015082P08AtanDown := by
  have hBridge1 : q11EdgeS003G015082P08AtanRatio = N3.frac (-100590967057900665631) (24107076978681602662524) := rfl
  have hInt2 : 0 < (24107076978681602662524 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-4587903297 : Int) * 24107076978681602662524 ≤ (-100590967057900665631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22131769059383129774972 rfl
  have hInt4 : (-100590967057900665631 : Int) * 1099511627776 < ((-4587903297 : Int)+1) * 24107076978681602662524 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1975307919298472887551 rfl
  have hBridge5 : (rdn q11EdgeS003G015082P08AtanRatio) = N3.frac (-4587903297) 1099511627776 := root129_rdn_cert (-4587903297 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082P08AtanDown = N3.frac (-4587903297) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-4587903297 : Int) * 1099511627776 = (-4587903297 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G015082P08AtanRatio) = q11EdgeS003G015082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G015082P08AtanUp_exact : rup q11EdgeS003G015082P08AtanRatio = q11EdgeS003G015082P08AtanUp := by
  have hBridge1 : q11EdgeS003G015082P08AtanRatio = N3.frac (-100590967057900665631) (24107076978681602662524) := rfl
  have hInt2 : 0 < (24107076978681602662524 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-4587903296 : Int)-1) * 24107076978681602662524 < (-100590967057900665631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22131769059383129774971 rfl
  have hInt4 : (-100590967057900665631 : Int) * 1099511627776 ≤ (-4587903296 : Int) * 24107076978681602662524 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1975307919298472887552 rfl
  have hBridge5 : (rup q11EdgeS003G015082P08AtanRatio) = N3.frac (-4587903296) 1099511627776 := root129_rup_cert (-4587903296 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082P08AtanUp = N3.frac (-71685989) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-4587903296 : Int) * 17179869184 = (-71685989 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G015082P08AtanRatio) = q11EdgeS003G015082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G015082P08AtanH0 : Rat := ((994160433246166492854661411605580279593340925293682588762931060943385379983242421049957588577094398307120688617616303983197 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G015082P08AtanH1 : Rat := ((822346418020839297845896115233504775845193381981154266879902762056759592529997446879847773891631721 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G015082P08AtanH2 : Rat := ((136045532049231694247686508454058555367915461900146741146563639063116740957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G015082P08AtanH3 : Rat := ((16076300304743029712825725964256247773013614617351 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G015082P08AtanH4 : Rat := ((13297994576050957310536055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G015082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082P08AtanP1 : Rat := ((21048856662623470209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G015082P08AtanP2 : Rat := ((443054366803668452368925079817510503681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G015082P08AtanP3 : Rat := ((9325787860599819548354324180060847974279957328411688339329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G015082P08AtanP4 : Rat := ((196297171943799589922913580013156223551388174984455639600008855226762314549761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G015082P08AtanP5 : Rat := ((4131831035523390926759697241693546647366139019816815543735804536971475662671356598003445231570049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G015082P08AtanP6 : Rat := ((86970319220910959324826662324419805642875919102673943871596786824729281501639603202906598257956095594563469848170241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G015082P08AtanH6_exact : hsum (-q11EdgeS003G015082P08AtanDown ^ 2) 6 0 = q11EdgeS003G015082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G015082P08AtanDown = N3.frac (-4587903297) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4587903297 : Int) * (-4587903297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (21048856662623470209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanDown) = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P08AtanDown ^ 2) = (q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanDown) := pow_two q11EdgeS003G015082P08AtanDown
  have hBridge8 : (q11EdgeS003G015082P08AtanDown ^ 2) = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P08AtanDown ^ 2)) = N3.frac (-21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G015082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G015082P08AtanH5_exact : hsum (-q11EdgeS003G015082P08AtanDown ^ 2) 5 1 = q11EdgeS003G015082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G015082P08AtanDown = N3.frac (-4587903297) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4587903297 : Int) * (-4587903297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (21048856662623470209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanDown) = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P08AtanDown ^ 2) = (q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanDown) := pow_two q11EdgeS003G015082P08AtanDown
  have hBridge8 : (q11EdgeS003G015082P08AtanDown ^ 2) = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P08AtanDown ^ 2)) = N3.frac (-21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-21048856662623470209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P08AtanDown ^ 2)) * q11EdgeS003G015082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082P08AtanDown ^ 2)) * q11EdgeS003G015082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082P08AtanDown ^ 2)) * q11EdgeS003G015082P08AtanH6)) = q11EdgeS003G015082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P08AtanDown ^ 2) 5 0 q11EdgeS003G015082P08AtanH6 q11EdgeS003G015082P08AtanH5 q11EdgeS003G015082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7c63fd142849dfa5 : q11EdgeS003G015082P08AtanH4 = N3.frac (13297994576050957310536055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G015082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P08AtanH4_exact : hsum (-q11EdgeS003G015082P08AtanDown ^ 2) 4 2 = q11EdgeS003G015082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G015082P08AtanDown = N3.frac (-4587903297) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4587903297 : Int) * (-4587903297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (21048856662623470209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanDown) = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P08AtanDown ^ 2) = (q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanDown) := pow_two q11EdgeS003G015082P08AtanDown
  have hBridge8 : (q11EdgeS003G015082P08AtanDown ^ 2) = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P08AtanDown ^ 2)) = N3.frac (-21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P08AtanH4 = N3.frac (13297994576050957310536055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7c63fd142849dfa5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-21048856662623470209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-21048856662623470209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P08AtanDown ^ 2)) * q11EdgeS003G015082P08AtanH5) = N3.frac (-21048856662623470209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-21048856662623470209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297994576050957310536055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082P08AtanDown ^ 2)) * q11EdgeS003G015082P08AtanH5)) = N3.frac (13297994576050957310536055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297994576050957310536055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297994576050957310536055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082P08AtanDown ^ 2)) * q11EdgeS003G015082P08AtanH5)) = q11EdgeS003G015082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P08AtanDown ^ 2) 4 1 q11EdgeS003G015082P08AtanH5 q11EdgeS003G015082P08AtanH4 q11EdgeS003G015082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_30e38233bebe433d : q11EdgeS003G015082P08AtanH3 = N3.frac (16076300304743029712825725964256247773013614617351) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G015082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P08AtanH3_exact : hsum (-q11EdgeS003G015082P08AtanDown ^ 2) 3 3 = q11EdgeS003G015082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G015082P08AtanDown = N3.frac (-4587903297) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4587903297 : Int) * (-4587903297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (21048856662623470209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanDown) = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P08AtanDown ^ 2) = (q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanDown) := pow_two q11EdgeS003G015082P08AtanDown
  have hBridge8 : (q11EdgeS003G015082P08AtanDown ^ 2) = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P08AtanDown ^ 2)) = N3.frac (-21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P08AtanH3 = N3.frac (16076300304743029712825725964256247773013614617351) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_30e38233bebe433d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P08AtanH4 = N3.frac (13297994576050957310536055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7c63fd142849dfa5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-21048856662623470209 : Int) * (13297994576050957310536055 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-31100842414626773543885088980777600234765055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P08AtanDown ^ 2)) * q11EdgeS003G015082P08AtanH4) = N3.frac (-31100842414626773543885088980777600234765055) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-31100842414626773543885088980777600234765055 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076300304743029712825725964256247773013614617351 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082P08AtanDown ^ 2)) * q11EdgeS003G015082P08AtanH4)) = N3.frac (16076300304743029712825725964256247773013614617351) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076300304743029712825725964256247773013614617351 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076300304743029712825725964256247773013614617351 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082P08AtanDown ^ 2)) * q11EdgeS003G015082P08AtanH4)) = q11EdgeS003G015082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P08AtanDown ^ 2) 3 2 q11EdgeS003G015082P08AtanH4 q11EdgeS003G015082P08AtanH3 q11EdgeS003G015082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_864262ff56d02a5f : q11EdgeS003G015082P08AtanH2 = N3.frac (136045532049231694247686508454058555367915461900146741146563639063116740957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G015082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P08AtanH2_exact : hsum (-q11EdgeS003G015082P08AtanDown ^ 2) 2 4 = q11EdgeS003G015082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G015082P08AtanDown = N3.frac (-4587903297) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4587903297 : Int) * (-4587903297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (21048856662623470209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanDown) = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P08AtanDown ^ 2) = (q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanDown) := pow_two q11EdgeS003G015082P08AtanDown
  have hBridge8 : (q11EdgeS003G015082P08AtanDown ^ 2) = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P08AtanDown ^ 2)) = N3.frac (-21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P08AtanH2 = N3.frac (136045532049231694247686508454058555367915461900146741146563639063116740957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_864262ff56d02a5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P08AtanH3 = N3.frac (16076300304743029712825725964256247773013614617351) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_30e38233bebe433d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-21048856662623470209 : Int) * (16076300304743029712825725964256247773013614617351 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-338387740779826045479820629234070160159631855183725760007687282996359 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P08AtanDown ^ 2)) * q11EdgeS003G015082P08AtanH3) = N3.frac (-338387740779826045479820629234070160159631855183725760007687282996359) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-338387740779826045479820629234070160159631855183725760007687282996359 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136045532049231694247686508454058555367915461900146741146563639063116740957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082P08AtanDown ^ 2)) * q11EdgeS003G015082P08AtanH3)) = N3.frac (136045532049231694247686508454058555367915461900146741146563639063116740957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136045532049231694247686508454058555367915461900146741146563639063116740957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136045532049231694247686508454058555367915461900146741146563639063116740957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082P08AtanDown ^ 2)) * q11EdgeS003G015082P08AtanH3)) = q11EdgeS003G015082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P08AtanDown ^ 2) 2 3 q11EdgeS003G015082P08AtanH3 q11EdgeS003G015082P08AtanH2 q11EdgeS003G015082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_68007c3bf1d34942 : q11EdgeS003G015082P08AtanH1 = N3.frac (822346418020839297845896115233504775845193381981154266879902762056759592529997446879847773891631721) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G015082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P08AtanH1_exact : hsum (-q11EdgeS003G015082P08AtanDown ^ 2) 1 5 = q11EdgeS003G015082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G015082P08AtanDown = N3.frac (-4587903297) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4587903297 : Int) * (-4587903297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (21048856662623470209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanDown) = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P08AtanDown ^ 2) = (q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanDown) := pow_two q11EdgeS003G015082P08AtanDown
  have hBridge8 : (q11EdgeS003G015082P08AtanDown ^ 2) = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P08AtanDown ^ 2)) = N3.frac (-21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P08AtanH1 = N3.frac (822346418020839297845896115233504775845193381981154266879902762056759592529997446879847773891631721) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_68007c3bf1d34942
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P08AtanH2 = N3.frac (136045532049231694247686508454058555367915461900146741146563639063116740957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_864262ff56d02a5f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-21048856662623470209 : Int) * (136045532049231694247686508454058555367915461900146741146563639063116740957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-2863602903694625395747213924262758949286375385683183236085651598333965183054959664209859650013 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P08AtanDown ^ 2)) * q11EdgeS003G015082P08AtanH2) = N3.frac (-2863602903694625395747213924262758949286375385683183236085651598333965183054959664209859650013) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-2863602903694625395747213924262758949286375385683183236085651598333965183054959664209859650013 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822346418020839297845896115233504775845193381981154266879902762056759592529997446879847773891631721 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082P08AtanDown ^ 2)) * q11EdgeS003G015082P08AtanH2)) = N3.frac (822346418020839297845896115233504775845193381981154266879902762056759592529997446879847773891631721) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822346418020839297845896115233504775845193381981154266879902762056759592529997446879847773891631721 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822346418020839297845896115233504775845193381981154266879902762056759592529997446879847773891631721 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082P08AtanDown ^ 2)) * q11EdgeS003G015082P08AtanH2)) = q11EdgeS003G015082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P08AtanDown ^ 2) 1 4 q11EdgeS003G015082P08AtanH2 q11EdgeS003G015082P08AtanH1 q11EdgeS003G015082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bec3a3422d844add : q11EdgeS003G015082P08AtanH0 = N3.frac (994160433246166492854661411605580279593340925293682588762931060943385379983242421049957588577094398307120688617616303983197) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G015082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P08AtanH0_exact : hsum (-q11EdgeS003G015082P08AtanDown ^ 2) 0 6 = q11EdgeS003G015082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G015082P08AtanDown = N3.frac (-4587903297) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4587903297 : Int) * (-4587903297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (21048856662623470209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanDown) = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P08AtanDown ^ 2) = (q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanDown) := pow_two q11EdgeS003G015082P08AtanDown
  have hBridge8 : (q11EdgeS003G015082P08AtanDown ^ 2) = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P08AtanDown ^ 2)) = N3.frac (-21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P08AtanH0 = N3.frac (994160433246166492854661411605580279593340925293682588762931060943385379983242421049957588577094398307120688617616303983197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bec3a3422d844add
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P08AtanH1 = N3.frac (822346418020839297845896115233504775845193381981154266879902762056759592529997446879847773891631721) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_68007c3bf1d34942
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-21048856662623470209 : Int) * (822346418020839297845896115233504775845193381981154266879902762056759592529997446879847773891631721 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-5769817293314162867469615579292023595804945568463676872791324763954493241438882455872435758666795702032591891480966563 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P08AtanDown ^ 2)) * q11EdgeS003G015082P08AtanH1) = N3.frac (-5769817293314162867469615579292023595804945568463676872791324763954493241438882455872435758666795702032591891480966563) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-5769817293314162867469615579292023595804945568463676872791324763954493241438882455872435758666795702032591891480966563 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994160433246166492854661411605580279593340925293682588762931060943385379983242421049957588577094398307120688617616303983197 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082P08AtanDown ^ 2)) * q11EdgeS003G015082P08AtanH1)) = N3.frac (994160433246166492854661411605580279593340925293682588762931060943385379983242421049957588577094398307120688617616303983197) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994160433246166492854661411605580279593340925293682588762931060943385379983242421049957588577094398307120688617616303983197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994160433246166492854661411605580279593340925293682588762931060943385379983242421049957588577094398307120688617616303983197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082P08AtanDown ^ 2)) * q11EdgeS003G015082P08AtanH1)) = q11EdgeS003G015082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P08AtanDown ^ 2) 0 5 q11EdgeS003G015082P08AtanH1 q11EdgeS003G015082P08AtanH0 q11EdgeS003G015082P08AtanH1_exact hBridge33
theorem q11EdgeS003G015082P08AtanP0_exact : (q11EdgeS003G015082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G015082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G015082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_11665f4f67608abb : q11EdgeS003G015082P08AtanP1 = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G015082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P08AtanP1_exact : (q11EdgeS003G015082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G015082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G015082P08AtanP1 = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_11665f4f67608abb
  have hBridge2 : q11EdgeS003G015082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082P08AtanDown = N3.frac (-4587903297) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4587903297 : Int) * (-4587903297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (21048856662623470209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanDown) = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P08AtanDown ^ 2) = (q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanDown) := pow_two q11EdgeS003G015082P08AtanDown
  have hBridge10 : (q11EdgeS003G015082P08AtanDown ^ 2) = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (21048856662623470209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (21048856662623470209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P08AtanP0 * (q11EdgeS003G015082P08AtanDown ^ 2)) = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21048856662623470209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (21048856662623470209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P08AtanP0 * (q11EdgeS003G015082P08AtanDown ^ 2)) = q11EdgeS003G015082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P08AtanDown ^ 2) 0 q11EdgeS003G015082P08AtanP0 q11EdgeS003G015082P08AtanP1 q11EdgeS003G015082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ad1528629b555d70 : q11EdgeS003G015082P08AtanP2 = N3.frac (443054366803668452368925079817510503681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G015082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P08AtanP2_exact : (q11EdgeS003G015082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G015082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G015082P08AtanP2 = N3.frac (443054366803668452368925079817510503681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ad1528629b555d70
  have hBridge2 : q11EdgeS003G015082P08AtanP1 = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_11665f4f67608abb
  have hBridge3 : q11EdgeS003G015082P08AtanDown = N3.frac (-4587903297) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4587903297 : Int) * (-4587903297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (21048856662623470209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanDown) = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P08AtanDown ^ 2) = (q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanDown) := pow_two q11EdgeS003G015082P08AtanDown
  have hBridge10 : (q11EdgeS003G015082P08AtanDown ^ 2) = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21048856662623470209 : Int) * (21048856662623470209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (443054366803668452368925079817510503681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P08AtanP1 * (q11EdgeS003G015082P08AtanDown ^ 2)) = N3.frac (443054366803668452368925079817510503681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (443054366803668452368925079817510503681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (443054366803668452368925079817510503681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P08AtanP1 * (q11EdgeS003G015082P08AtanDown ^ 2)) = q11EdgeS003G015082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P08AtanDown ^ 2) 1 q11EdgeS003G015082P08AtanP1 q11EdgeS003G015082P08AtanP2 q11EdgeS003G015082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ddaa55a2d666e154 : q11EdgeS003G015082P08AtanP3 = N3.frac (9325787860599819548354324180060847974279957328411688339329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G015082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P08AtanP3_exact : (q11EdgeS003G015082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G015082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G015082P08AtanP3 = N3.frac (9325787860599819548354324180060847974279957328411688339329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ddaa55a2d666e154
  have hBridge2 : q11EdgeS003G015082P08AtanP2 = N3.frac (443054366803668452368925079817510503681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ad1528629b555d70
  have hBridge3 : q11EdgeS003G015082P08AtanDown = N3.frac (-4587903297) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4587903297 : Int) * (-4587903297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (21048856662623470209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanDown) = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P08AtanDown ^ 2) = (q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanDown) := pow_two q11EdgeS003G015082P08AtanDown
  have hBridge10 : (q11EdgeS003G015082P08AtanDown ^ 2) = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (443054366803668452368925079817510503681 : Int) * (21048856662623470209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (9325787860599819548354324180060847974279957328411688339329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P08AtanP2 * (q11EdgeS003G015082P08AtanDown ^ 2)) = N3.frac (9325787860599819548354324180060847974279957328411688339329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9325787860599819548354324180060847974279957328411688339329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (9325787860599819548354324180060847974279957328411688339329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P08AtanP2 * (q11EdgeS003G015082P08AtanDown ^ 2)) = q11EdgeS003G015082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P08AtanDown ^ 2) 2 q11EdgeS003G015082P08AtanP2 q11EdgeS003G015082P08AtanP3 q11EdgeS003G015082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_54879acd47dcbedc : q11EdgeS003G015082P08AtanP4 = N3.frac (196297171943799589922913580013156223551388174984455639600008855226762314549761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G015082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P08AtanP4_exact : (q11EdgeS003G015082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G015082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G015082P08AtanP4 = N3.frac (196297171943799589922913580013156223551388174984455639600008855226762314549761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_54879acd47dcbedc
  have hBridge2 : q11EdgeS003G015082P08AtanP3 = N3.frac (9325787860599819548354324180060847974279957328411688339329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ddaa55a2d666e154
  have hBridge3 : q11EdgeS003G015082P08AtanDown = N3.frac (-4587903297) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4587903297 : Int) * (-4587903297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (21048856662623470209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanDown) = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P08AtanDown ^ 2) = (q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanDown) := pow_two q11EdgeS003G015082P08AtanDown
  have hBridge10 : (q11EdgeS003G015082P08AtanDown ^ 2) = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9325787860599819548354324180060847974279957328411688339329 : Int) * (21048856662623470209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (196297171943799589922913580013156223551388174984455639600008855226762314549761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P08AtanP3 * (q11EdgeS003G015082P08AtanDown ^ 2)) = N3.frac (196297171943799589922913580013156223551388174984455639600008855226762314549761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (196297171943799589922913580013156223551388174984455639600008855226762314549761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (196297171943799589922913580013156223551388174984455639600008855226762314549761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P08AtanP3 * (q11EdgeS003G015082P08AtanDown ^ 2)) = q11EdgeS003G015082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P08AtanDown ^ 2) 3 q11EdgeS003G015082P08AtanP3 q11EdgeS003G015082P08AtanP4 q11EdgeS003G015082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9d32370a5af7d002 : q11EdgeS003G015082P08AtanP5 = N3.frac (4131831035523390926759697241693546647366139019816815543735804536971475662671356598003445231570049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G015082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P08AtanP5_exact : (q11EdgeS003G015082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G015082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G015082P08AtanP5 = N3.frac (4131831035523390926759697241693546647366139019816815543735804536971475662671356598003445231570049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d32370a5af7d002
  have hBridge2 : q11EdgeS003G015082P08AtanP4 = N3.frac (196297171943799589922913580013156223551388174984455639600008855226762314549761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_54879acd47dcbedc
  have hBridge3 : q11EdgeS003G015082P08AtanDown = N3.frac (-4587903297) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4587903297 : Int) * (-4587903297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (21048856662623470209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanDown) = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P08AtanDown ^ 2) = (q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanDown) := pow_two q11EdgeS003G015082P08AtanDown
  have hBridge10 : (q11EdgeS003G015082P08AtanDown ^ 2) = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (196297171943799589922913580013156223551388174984455639600008855226762314549761 : Int) * (21048856662623470209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4131831035523390926759697241693546647366139019816815543735804536971475662671356598003445231570049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P08AtanP4 * (q11EdgeS003G015082P08AtanDown ^ 2)) = N3.frac (4131831035523390926759697241693546647366139019816815543735804536971475662671356598003445231570049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4131831035523390926759697241693546647366139019816815543735804536971475662671356598003445231570049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4131831035523390926759697241693546647366139019816815543735804536971475662671356598003445231570049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P08AtanP4 * (q11EdgeS003G015082P08AtanDown ^ 2)) = q11EdgeS003G015082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P08AtanDown ^ 2) 4 q11EdgeS003G015082P08AtanP4 q11EdgeS003G015082P08AtanP5 q11EdgeS003G015082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_73491d2e6aabfd28 : q11EdgeS003G015082P08AtanP6 = N3.frac (86970319220910959324826662324419805642875919102673943871596786824729281501639603202906598257956095594563469848170241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G015082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P08AtanP6_exact : (q11EdgeS003G015082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G015082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G015082P08AtanP6 = N3.frac (86970319220910959324826662324419805642875919102673943871596786824729281501639603202906598257956095594563469848170241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_73491d2e6aabfd28
  have hBridge2 : q11EdgeS003G015082P08AtanP5 = N3.frac (4131831035523390926759697241693546647366139019816815543735804536971475662671356598003445231570049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d32370a5af7d002
  have hBridge3 : q11EdgeS003G015082P08AtanDown = N3.frac (-4587903297) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4587903297 : Int) * (-4587903297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (21048856662623470209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanDown) = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P08AtanDown ^ 2) = (q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanDown) := pow_two q11EdgeS003G015082P08AtanDown
  have hBridge10 : (q11EdgeS003G015082P08AtanDown ^ 2) = N3.frac (21048856662623470209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4131831035523390926759697241693546647366139019816815543735804536971475662671356598003445231570049 : Int) * (21048856662623470209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (86970319220910959324826662324419805642875919102673943871596786824729281501639603202906598257956095594563469848170241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P08AtanP5 * (q11EdgeS003G015082P08AtanDown ^ 2)) = N3.frac (86970319220910959324826662324419805642875919102673943871596786824729281501639603202906598257956095594563469848170241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86970319220910959324826662324419805642875919102673943871596786824729281501639603202906598257956095594563469848170241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (86970319220910959324826662324419805642875919102673943871596786824729281501639603202906598257956095594563469848170241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P08AtanP5 * (q11EdgeS003G015082P08AtanDown ^ 2)) = q11EdgeS003G015082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P08AtanDown ^ 2) 5 q11EdgeS003G015082P08AtanP5 q11EdgeS003G015082P08AtanP6 q11EdgeS003G015082P08AtanP5_exact hBridge19
def q11EdgeS003G015082P08AtanSeries : QI := ⟨((-71682597709433503148081748801829854210346711187000186195249059352936489572243582272425454700139275724295579402354825507596776547996867789025129691679670028737 : Rat) / (5005 * 2 ^ 520)), ((-71682597693809151653750207683457721286224948733273502534926461034247200771282538156807069052382751822027765732940793771893473355261301083434312963383775573567 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G015082P08AtanShifted : QI := ⟨((394520197697845397646022898585839189101165809118085303615846144660124865018226189804780880472168933191925345043045524887200381395028031055014982497643163015588619886018333711 : Rat) / (477313995361328125 * 2 ^ 520)), ((394520197699335451922364322899129387860970170075529404635968302901006454180574015210744971704531851325006897993992772562463278050229936152982760920784115722636266695748580337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G015082P08AtanPositive : QI := ⟨((2178965688796275318074632191308137107353411253694684657351563066729284340728837279523544578039900076617957193783546460149784412556406963336695435965728655848862057718934309903 : Rat) / (477313995361328125 * 2 ^ 520)), ((2178965688797765372359165275617687401142923621868439825250107371690388699526867041578169244097765692824634130140539282978317403138638087512363780573375686752025659168956969969 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G015082P08AtanValue : QI := ⟨((1462339814183 : Rat) / 1099511627776), ((1462339814185 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0fe012ec0f2397b2 : q11EdgeS003G015082P08AtanSeries.lo = N3.frac (-71682597709433503148081748801829854210346711187000186195249059352936489572243582272425454700139275724295579402354825507596776547996867789025129691679670028737) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aad9b324a2c9e5e2 : q11EdgeS003G015082P08AtanSeries.hi = N3.frac (-71682597693809151653750207683457721286224948733273502534926461034247200771282538156807069052382751822027765732940793771893473355261301083434312963383775573567) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P08AtanSeries_exact : atser q11EdgeS003G015082P08AtanRatio = q11EdgeS003G015082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G015082P08AtanRatio q11EdgeS003G015082P08AtanDown q11EdgeS003G015082P08AtanUp q11EdgeS003G015082P08AtanH0 q11EdgeS003G015082P08AtanP6 q11EdgeS003G015082P08AtanSeries
    q11EdgeS003G015082P08AtanDown_exact q11EdgeS003G015082P08AtanUp_exact q11EdgeS003G015082P08AtanH0_exact q11EdgeS003G015082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P08AtanDown = N3.frac (-4587903297) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G015082P08AtanUp = N3.frac (-71685989) (17179869184) := rfl
  have hBridge6 : q11EdgeS003G015082P08AtanH0 = N3.frac (994160433246166492854661411605580279593340925293682588762931060943385379983242421049957588577094398307120688617616303983197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bec3a3422d844add
  have hBridge7 : q11EdgeS003G015082P08AtanP6 = N3.frac (86970319220910959324826662324419805642875919102673943871596786824729281501639603202906598257956095594563469848170241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_73491d2e6aabfd28
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-4587903297 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4587903296 rfl
  have hBridge11 : q11EdgeS003G015082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-4587903297 : Int) * (994160433246166492854661411605580279593340925293682588762931060943385379983242421049957588577094398307120688617616303983197 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-4561111929437035665178828032123915828344470650399917042256946565885865715166715708285362622343020928673470225885672213325463748900509 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanH0) = N3.frac (-4561111929437035665178828032123915828344470650399917042256946565885865715166715708285362622343020928673470225885672213325463748900509) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G015082P08AtanDown) = N3.frac (4587903297) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-4587903297) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (4587903297 : Int) * (86970319220910959324826662324419805642875919102673943871596786824729281501639603202906598257956095594563469848170241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (399011414294759861629805138031711309921049633813063068604491842927781631733813446440386942130731227459544918592180338101184577 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G015082P08AtanDown) * q11EdgeS003G015082P08AtanP6) = N3.frac (399011414294759861629805138031711309921049633813063068604491842927781631733813446440386942130731227459544918592180338101184577) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (399011414294759861629805138031711309921049633813063068604491842927781631733813446440386942130731227459544918592180338101184577 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (399011414294759861629805138031711309921049633813063068604491842927781631733813446440386942130731227459544918592180338101184577 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G015082P08AtanDown) * q11EdgeS003G015082P08AtanP6) / (13 : Rat)) = N3.frac (399011414294759861629805138031711309921049633813063068604491842927781631733813446440386942130731227459544918592180338101184577) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-4561111929437035665178828032123915828344470650399917042256946565885865715166715708285362622343020928673470225885672213325463748900509 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (399011414294759861629805138031711309921049633813063068604491842927781631733813446440386942130731227459544918592180338101184577 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-71682597709433503148081748801829854210346711187000186195249059352936489572243582272425454700139275724295579402354825507596776547996867789025129691679670028737 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanH0) - (((-q11EdgeS003G015082P08AtanDown) * q11EdgeS003G015082P08AtanP6) / (13 : Rat))) = N3.frac (-71682597709433503148081748801829854210346711187000186195249059352936489572243582272425454700139275724295579402354825507596776547996867789025129691679670028737) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-4561111929437035665178828032123915828344470650399917042256946565885865715166715708285362622343020928673470225885672213325463748900509 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (399011414294759861629805138031711309921049633813063068604491842927781631733813446440386942130731227459544918592180338101184577 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-71682597709433503148081748801522615421339746093545236238964641644297281354207523709599995981084883867860543048595727562156113502853018201709150831341757904447 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanH0) + (((-q11EdgeS003G015082P08AtanDown) * q11EdgeS003G015082P08AtanP6) / (13 : Rat))) = N3.frac (-71682597709433503148081748801522615421339746093545236238964641644297281354207523709599995981084883867860543048595727562156113502853018201709150831341757904447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-71685989 : Int) * 1099511627776 - (-4587903297 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G015082P08AtanUp - q11EdgeS003G015082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-71682597709433503148081748801522615421339746093545236238964641644297281354207523709599995981084883867860543048595727562156113502853018201709150831341757904447 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-71682597693809151653750207683457721286224948733273502534926461034247200771282538156807069052382751822027765732940793771893473355261301083434312963383775573567 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanH0) + (((-q11EdgeS003G015082P08AtanDown) * q11EdgeS003G015082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G015082P08AtanUp - q11EdgeS003G015082P08AtanDown)) = N3.frac (-71682597693809151653750207683457721286224948733273502534926461034247200771282538156807069052382751822027765732940793771893473355261301083434312963383775573567) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G015082P08AtanSeries.lo = N3.frac (-71682597709433503148081748801829854210346711187000186195249059352936489572243582272425454700139275724295579402354825507596776547996867789025129691679670028737) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fe012ec0f2397b2
  have hBridge53 : q11EdgeS003G015082P08AtanSeries.hi = N3.frac (-71682597693809151653750207683457721286224948733273502534926461034247200771282538156807069052382751822027765732940793771893473355261301083434312963383775573567) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aad9b324a2c9e5e2
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-71682597709433503148081748801829854210346711187000186195249059352936489572243582272425454700139275724295579402354825507596776547996867789025129691679670028737 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-71682597709433503148081748801829854210346711187000186195249059352936489572243582272425454700139275724295579402354825507596776547996867789025129691679670028737 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanH0) - (((-q11EdgeS003G015082P08AtanDown) * q11EdgeS003G015082P08AtanP6) / (13 : Rat))) = q11EdgeS003G015082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-71682597693809151653750207683457721286224948733273502534926461034247200771282538156807069052382751822027765732940793771893473355261301083434312963383775573567 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-71682597693809151653750207683457721286224948733273502534926461034247200771282538156807069052382751822027765732940793771893473355261301083434312963383775573567 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G015082P08AtanDown * q11EdgeS003G015082P08AtanH0) + (((-q11EdgeS003G015082P08AtanDown) * q11EdgeS003G015082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G015082P08AtanUp - q11EdgeS003G015082P08AtanDown)) = q11EdgeS003G015082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_fdb0443ac69b2c96 : q11EdgeS003G015082P08AtanShifted.lo = N3.frac (394520197697845397646022898585839189101165809118085303615846144660124865018226189804780880472168933191925345043045524887200381395028031055014982497643163015588619886018333711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2bef58936d483f9 : q11EdgeS003G015082P08AtanShifted.hi = N3.frac (394520197699335451922364322899129387860970170075529404635968302901006454180574015210744971704531851325006897993992772562463278050229936152982760920784115722636266695748580337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P08AtanShifted_exact : atanS q11EdgeS003G015082P08AtanReduced = q11EdgeS003G015082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G015082P08AtanReduced q11EdgeS003G015082P08AtanRatio q11EdgeS003G015082P08AtanIndex q11EdgeS003G015082P08AtanSeries q11EdgeS003G015082P08AtanShifted
    q11EdgeS003G015082P08AtanIndex_exact q11EdgeS003G015082P08AtanRatio_exact q11EdgeS003G015082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G015082P08AtanSeries.lo = N3.frac (-71682597709433503148081748801829854210346711187000186195249059352936489572243582272425454700139275724295579402354825507596776547996867789025129691679670028737) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fe012ec0f2397b2
  have hBridge9 : q11EdgeS003G015082P08AtanSeries.hi = N3.frac (-71682597693809151653750207683457721286224948733273502534926461034247200771282538156807069052382751822027765732940793771893473355261301083434312963383775573567) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aad9b324a2c9e5e2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-71682597709433503148081748801829854210346711187000186195249059352936489572243582272425454700139275724295579402354825507596776547996867789025129691679670028737 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (394520197697845397646022898585839189101165809118085303615846144660124865018226189804780880472168933191925345043045524887200381395028031055014982497643163015588619886018333711 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G015082P08AtanSeries.lo) = N3.frac (394520197697845397646022898585839189101165809118085303615846144660124865018226189804780880472168933191925345043045524887200381395028031055014982497643163015588619886018333711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-71682597693809151653750207683457721286224948733273502534926461034247200771282538156807069052382751822027765732940793771893473355261301083434312963383775573567 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (394520197699335451922364322899129387860970170075529404635968302901006454180574015210744971704531851325006897993992772562463278050229936152982760920784115722636266695748580337 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G015082P08AtanSeries.hi) = N3.frac (394520197699335451922364322899129387860970170075529404635968302901006454180574015210744971704531851325006897993992772562463278050229936152982760920784115722636266695748580337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G015082P08AtanShifted.lo = N3.frac (394520197697845397646022898585839189101165809118085303615846144660124865018226189804780880472168933191925345043045524887200381395028031055014982497643163015588619886018333711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fdb0443ac69b2c96
  have hBridge21 : q11EdgeS003G015082P08AtanShifted.hi = N3.frac (394520197699335451922364322899129387860970170075529404635968302901006454180574015210744971704531851325006897993992772562463278050229936152982760920784115722636266695748580337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2bef58936d483f9
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (394520197697845397646022898585839189101165809118085303615846144660124865018226189804780880472168933191925345043045524887200381395028031055014982497643163015588619886018333711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (394520197697845397646022898585839189101165809118085303615846144660124865018226189804780880472168933191925345043045524887200381395028031055014982497643163015588619886018333711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G015082P08AtanSeries.lo) = q11EdgeS003G015082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (394520197699335451922364322899129387860970170075529404635968302901006454180574015210744971704531851325006897993992772562463278050229936152982760920784115722636266695748580337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (394520197699335451922364322899129387860970170075529404635968302901006454180574015210744971704531851325006897993992772562463278050229936152982760920784115722636266695748580337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G015082P08AtanSeries.hi) = q11EdgeS003G015082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G015082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9fabcc2d1c9096a8 : q11EdgeS003G015082P08AtanPositive.lo = N3.frac (2178965688796275318074632191308137107353411253694684657351563066729284340728837279523544578039900076617957193783546460149784412556406963336695435965728655848862057718934309903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7d0dcedfc4ffccc9 : q11EdgeS003G015082P08AtanPositive.hi = N3.frac (2178965688797765372359165275617687401142923621868439825250107371690388699526867041578169244097765692824634130140539282978317403138638087512363780573375686752025659168956969969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P08AtanPositive_exact : atanP q11EdgeS003G015082P08AtanMagnitude = q11EdgeS003G015082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G015082P08AtanMagnitude q11EdgeS003G015082P08AtanReduced q11EdgeS003G015082P08AtanShifted q11EdgeS003G015082P08AtanPositive
    q11EdgeS003G015082P08AtanReduced_exact q11EdgeS003G015082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P08AtanMagnitude = N3.frac (5678170522457900665631) (1394394888850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt7 : (1 : Int) * 1394394888850000000000 < (5678170522457900665631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4283775633607900665630 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G015082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G015082P08AtanShifted.lo = N3.frac (394520197697845397646022898585839189101165809118085303615846144660124865018226189804780880472168933191925345043045524887200381395028031055014982497643163015588619886018333711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fdb0443ac69b2c96
  have hBridge24 : q11EdgeS003G015082P08AtanShifted.hi = N3.frac (394520197699335451922364322899129387860970170075529404635968302901006454180574015210744971704531851325006897993992772562463278050229936152982760920784115722636266695748580337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2bef58936d483f9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (394520197699335451922364322899129387860970170075529404635968302901006454180574015210744971704531851325006897993992772562463278050229936152982760920784115722636266695748580337 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2178965688796275318074632191308137107353411253694684657351563066729284340728837279523544578039900076617957193783546460149784412556406963336695435965728655848862057718934309903 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082P08AtanShifted.hi) = N3.frac (2178965688796275318074632191308137107353411253694684657351563066729284340728837279523544578039900076617957193783546460149784412556406963336695435965728655848862057718934309903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (394520197697845397646022898585839189101165809118085303615846144660124865018226189804780880472168933191925345043045524887200381395028031055014982497643163015588619886018333711 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2178965688797765372359165275617687401142923621868439825250107371690388699526867041578169244097765692824634130140539282978317403138638087512363780573375686752025659168956969969 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082P08AtanShifted.lo) = N3.frac (2178965688797765372359165275617687401142923621868439825250107371690388699526867041578169244097765692824634130140539282978317403138638087512363780573375686752025659168956969969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G015082P08AtanPositive.lo = N3.frac (2178965688796275318074632191308137107353411253694684657351563066729284340728837279523544578039900076617957193783546460149784412556406963336695435965728655848862057718934309903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9fabcc2d1c9096a8
  have hBridge46 : q11EdgeS003G015082P08AtanPositive.hi = N3.frac (2178965688797765372359165275617687401142923621868439825250107371690388699526867041578169244097765692824634130140539282978317403138638087512363780573375686752025659168956969969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d0dcedfc4ffccc9
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2178965688796275318074632191308137107353411253694684657351563066729284340728837279523544578039900076617957193783546460149784412556406963336695435965728655848862057718934309903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2178965688796275318074632191308137107353411253694684657351563066729284340728837279523544578039900076617957193783546460149784412556406963336695435965728655848862057718934309903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082P08AtanShifted.hi) = q11EdgeS003G015082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2178965688797765372359165275617687401142923621868439825250107371690388699526867041578169244097765692824634130140539282978317403138638087512363780573375686752025659168956969969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2178965688797765372359165275617687401142923621868439825250107371690388699526867041578169244097765692824634130140539282978317403138638087512363780573375686752025659168956969969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082P08AtanShifted.lo) = q11EdgeS003G015082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G015082P08AtanValue_exact : atanI q11EdgeS003G015082P08AtanArgument = q11EdgeS003G015082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G015082P08AtanArgument q11EdgeS003G015082P08AtanMagnitude q11EdgeS003G015082P08AtanPositive q11EdgeS003G015082P08AtanValue
    q11EdgeS003G015082P08AtanMagnitude_exact q11EdgeS003G015082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P08AtanArgument = N3.frac (5678170522457900665631) (1394394888850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt7 : (0 : Int) * 1394394888850000000000 ≤ (5678170522457900665631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5678170522457900665631 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G015082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082P08AtanPositive.lo = N3.frac (2178965688796275318074632191308137107353411253694684657351563066729284340728837279523544578039900076617957193783546460149784412556406963336695435965728655848862057718934309903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9fabcc2d1c9096a8
  have hBridge10 : q11EdgeS003G015082P08AtanPositive.hi = N3.frac (2178965688797765372359165275617687401142923621868439825250107371690388699526867041578169244097765692824634130140539282978317403138638087512363780573375686752025659168956969969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d0dcedfc4ffccc9
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1462339814183 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2178965688796275318074632191308137107353411253694684657351563066729284340728837279523544578039900076617957193783546460149784412556406963336695435965728655848862057718934309903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 185352885865167428189944556671689439694054241882343539061384569594261331439006973283995026127051396263239146163257592464617087776562950055394015468460215830328577462766665728 rfl
  have hInt13 : (2178965688796275318074632191308137107353411253694684657351563066729284340728837279523544578039900076617957193783546460149784412556406963336695435965728655848862057718934309903 : Int) * 1099511627776 < ((1462339814183 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1452979113386851577751656886590523935990375102162210388075002760137853633661532641435081655082063634390779639242586223075496149124652689167796912590022472169671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G015082P08AtanPositive.lo) = N3.frac (1462339814183) 1099511627776 := root129_rdn_cert (1462339814183 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1462339814185 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2178965688797765372359165275617687401142923621868439825250107371690388699526867041578169244097765692824634130140539282978317403138638087512363780573375686752025659168956969969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 185352898474723011567831700455243512019785956458419580563403148492596864712792164569159028582581099243154429306894790110725175114835063101502093000764386179257458715938258943 rfl
  have hInt17 : (2178965688797765372359165275617687401142923621868439825250107371690388699526867041578169244097765692824634130140539282978317403138638087512363780573375686752025659168956969969 : Int) * 1099511627776 ≤ (1462339814185 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1452979100777295994373769742806969863664643387586134346572984181239518100387747450149917652626533931410864356098949025429388061786380576121688835057718301820742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G015082P08AtanPositive.hi) = N3.frac (1462339814185) 1099511627776 := root129_rup_cert (1462339814185 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G015082P08AtanValue.lo = N3.frac (1462339814183) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G015082P08AtanValue.hi = N3.frac (1462339814185) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1462339814183 : Int) * 1099511627776 = (1462339814183 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G015082P08AtanPositive.lo) = q11EdgeS003G015082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1462339814185 : Int) * 1099511627776 = (1462339814185 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G015082P08AtanPositive.hi) = q11EdgeS003G015082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G015082P08 : EV := ⟨⟨((-654133447425 : Rat) / 1099511627776), ((-654133447401 : Rat) / 1099511627776)⟩, ⟨((311706717623 : Rat) / 2199023255552), ((311706717663 : Rat) / 2199023255552)⟩, ⟨((1462339814183 : Rat) / 1099511627776), ((1462339814185 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G015082P08AtU_exact : edge q11EdgeS003G015082P08U q11EdgeS003G015082Y = q11EdgeS003G015082P08 := by
  refine q11Edge082_exact q11EdgeS003G015082P08U q11EdgeS003G015082Y q11EdgeS003G015082P08LogArgument q11EdgeS003G015082P08AtanArgument q11EdgeS003G015082P08LogValue q11EdgeS003G015082P08AtanValue q11EdgeS003G015082P08
    q11EdgeS003G015082P08LogArgument_exact q11EdgeS003G015082P08AtanArgument_exact q11EdgeS003G015082P08LogValue_exact q11EdgeS003G015082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P08U = N3.frac (5678170522457900665631) (5074153319198756845000) := rfl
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
  have hInt18 : (0 : Int) * 5074153319198756845000 ≤ (5678170522457900665631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5678170522457900665631 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G015082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1014830663839751369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1014830663839751368 rfl
  have hInt22 : (0 : Int) * 1014830663839751369 ≤ (278878977770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 278878977770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G015082P08LogValue.lo = N3.frac (311706717623) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G015082P08LogValue.hi = N3.frac (311706717663) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (311706717623 : Int) * (2199023255552 : Int) = (311706717623 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P08LogValue.lo) = N3.frac (311706717623) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (311706717663 : Int) * (2199023255552 : Int) = (311706717663 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P08LogValue.hi) = N3.frac (311706717663) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G015082P08AtanValue.lo = N3.frac (1462339814183) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G015082P08AtanValue.hi = N3.frac (1462339814185) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((311706717623 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1887316537929 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1887316537929) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11158181151154436901443144253440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5678170522457900665631 : Int) * (-1887316537929 : Int) * (11158181151154436901443144253440000 : Int) = (-10716505132215746227912083558218199 : Int) * 5074153319198756845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P08LogValue.lo) - (1 : Rat))) = N3.frac (-10716505132215746227912083558218199) (11158181151154436901443144253440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (278878977770000000 : Int) * (1462339814183 : Int) * (8717329024339403829252456448 : Int) = (3186061191654115528999296875 : Int) * 1014830663839751369 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G015082Y * q11EdgeS003G015082P08AtanValue.lo) = N3.frac (3186061191654115528999296875) (8717329024339403829252456448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11158181151154436901443144253440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11158181151154436901443144253440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10716505132215746227912083558218199 : Int) * 8717329024339403829252456448 + (3186061191654115528999296875 : Int) * 11158181151154436901443144253440000) * (11158181151154436901443144253440000 : Int) = (-6638346806898478350792983558218199 : Int) * 11158181151154436901443144253440000 * 8717329024339403829252456448 := rfl
  have hBridge57 : ((q11EdgeS003G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P08AtanValue.lo)) = N3.frac (-6638346806898478350792983558218199) (11158181151154436901443144253440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((311706717663 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1887316537889 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1887316537889) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11158181151154436901443144253440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5678170522457900665631 : Int) * (-1887316537889 : Int) * (11158181151154436901443144253440000 : Int) = (-10716505131988619407013767531592959 : Int) * 5074153319198756845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10716505131988619407013767531592959) (11158181151154436901443144253440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (278878977770000000 : Int) * (1462339814185 : Int) * (8717329024339403829252456448 : Int) = (3186061191658473013026953125 : Int) * 1014830663839751369 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G015082Y * q11EdgeS003G015082P08AtanValue.hi) = N3.frac (3186061191658473013026953125) (8717329024339403829252456448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11158181151154436901443144253440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11158181151154436901443144253440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10716505131988619407013767531592959 : Int) * 8717329024339403829252456448 + (3186061191658473013026953125 : Int) * 11158181151154436901443144253440000) * (11158181151154436901443144253440000 : Int) = (-6638346806665773950339267531592959 : Int) * 11158181151154436901443144253440000 * 8717329024339403829252456448 := rfl
  have hBridge77 : ((q11EdgeS003G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P08AtanValue.hi)) = N3.frac (-6638346806665773950339267531592959) (11158181151154436901443144253440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11158181151154436901443144253440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-654133447425 : Int) * 11158181151154436901443144253440000 ≤ (-6638346806898478350792983558218199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2748951467749615638188670714904576 rfl
  have hInt80 : (-6638346806898478350792983558218199 : Int) * 1099511627776 < ((-654133447425 : Int)+1) * 11158181151154436901443144253440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8409229683404821263254473538535423 rfl
  have hBridge81 : (rdn ((q11EdgeS003G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P08AtanValue.lo))) = N3.frac (-654133447425) 1099511627776 := root129_rdn_cert (-654133447425 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11158181151154436901443144253440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-654133447401 : Int)-1) * 11158181151154436901443144253440000 < (-6638346806665773950339267531592959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971979124701028287772941212450815 rfl
  have hInt84 : (-6638346806665773950339267531592959 : Int) * 1099511627776 ≤ (-654133447401 : Int) * 11158181151154436901443144253440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9186202026453408613670203040989184 rfl
  have hBridge85 : (rup ((q11EdgeS003G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P08AtanValue.hi))) = N3.frac (-654133447401) 1099511627776 := root129_rup_cert (-654133447401 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G015082P08.g.lo = N3.frac (-654133447425) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-654133447425 : Int) * 1099511627776 = (-654133447425 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P08AtanValue.lo))) = q11EdgeS003G015082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G015082P08.g.hi = N3.frac (-654133447401) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-654133447401 : Int) * 1099511627776 = (-654133447401 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P08AtanValue.hi))) = q11EdgeS003G015082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G015082P08.l.lo = N3.frac (311706717623) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (311706717623 : Int) * 2199023255552 = (311706717623 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P08LogValue.lo) = q11EdgeS003G015082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G015082P08.l.hi = N3.frac (311706717663) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (311706717663 : Int) * 2199023255552 = (311706717663 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P08LogValue.hi) = q11EdgeS003G015082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G015082P08.a.lo = N3.frac (1462339814183) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1462339814183 : Int) * 1099511627776 = (1462339814183 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G015082P08AtanValue.lo = q11EdgeS003G015082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G015082P08.a.hi = N3.frac (1462339814185) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1462339814185 : Int) * 1099511627776 = (1462339814185 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G015082P08AtanValue.hi = q11EdgeS003G015082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G015082P08_exact : edge (q11EdgeS003G015082X - pinnedEdge 8) q11EdgeS003G015082Y = q11EdgeS003G015082P08 := by
  rw [q11EdgeS003G015082P08U_exact]
  exact q11EdgeS003G015082P08AtU_exact

end Li2Lean.P0.Q11Data
end
