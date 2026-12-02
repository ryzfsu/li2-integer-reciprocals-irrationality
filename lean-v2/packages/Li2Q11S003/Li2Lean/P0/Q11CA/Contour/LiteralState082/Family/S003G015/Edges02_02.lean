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
def q11EdgeS003G015082P02U : Rat := ((9483785511856968299381 : Rat) / 5074153319198756845000)
def q11EdgeS003G015082P02LogArgument : Rat := ((91886524740959142058168570803525963244983161 : Rat) / 25747031906735761170500941393434354025000000)
def q11EdgeS003G015082P02AtanArgument : Rat := ((9483785511856968299381 : Rat) / 1394394888850000000000)
theorem q11EdgeS003G015082P02U_exact : q11EdgeS003G015082X - pinnedEdge 2 = q11EdgeS003G015082P02U := by
  have hBridge1 : q11EdgeS003G015082X = N3.frac (12020862171456346721881) (5074153319198756845000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12020862171456346721881 : Int) * 32 - (16 : Int) * 5074153319198756845000) * (5074153319198756845000 : Int) = (9483785511856968299381 : Int) * 5074153319198756845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G015082X - pinnedEdge 2) = N3.frac (9483785511856968299381) (5074153319198756845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G015082P02U = N3.frac (9483785511856968299381) (5074153319198756845000) := rfl
  have hInt9 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9483785511856968299381 : Int) * 5074153319198756845000 = (9483785511856968299381 : Int) * 5074153319198756845000 := rfl
  have hBridge12 : (q11EdgeS003G015082X - pinnedEdge 2) = q11EdgeS003G015082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G015082P02LogArgument_exact : q11EdgeS003G015082P02U ^ 2 + q11EdgeS003G015082Y ^ 2 = q11EdgeS003G015082P02LogArgument := by
  have hBridge1 : q11EdgeS003G015082P02U = N3.frac (9483785511856968299381) (5074153319198756845000) := rfl
  have hInt2 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9483785511856968299381 : Int) * (9483785511856968299381 : Int) * (25747031906735761170500941393434354025000000 : Int) = (89942187634908138203846070803525963244983161 : Int) * 5074153319198756845000 * 5074153319198756845000 := rfl
  have hBridge6 : (q11EdgeS003G015082P02U * q11EdgeS003G015082P02U) = N3.frac (89942187634908138203846070803525963244983161) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P02U ^ 2) = (q11EdgeS003G015082P02U * q11EdgeS003G015082P02U) := pow_two q11EdgeS003G015082P02U
  have hBridge8 : (q11EdgeS003G015082P02U ^ 2) = N3.frac (89942187634908138203846070803525963244983161) (25747031906735761170500941393434354025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((89942187634908138203846070803525963244983161 : Int) * 1029881276269430446820037655737374161 + (77773484242040154172900000000000000 : Int) * 25747031906735761170500941393434354025000000) * (25747031906735761170500941393434354025000000 : Int) = (91886524740959142058168570803525963244983161 : Int) * 25747031906735761170500941393434354025000000 * 1029881276269430446820037655737374161 := rfl
  have hBridge21 : ((q11EdgeS003G015082P02U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = N3.frac (91886524740959142058168570803525963244983161) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G015082P02LogArgument = N3.frac (91886524740959142058168570803525963244983161) (25747031906735761170500941393434354025000000) := rfl
  have hInt23 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91886524740959142058168570803525963244983161 : Int) * 25747031906735761170500941393434354025000000 = (91886524740959142058168570803525963244983161 : Int) * 25747031906735761170500941393434354025000000 := rfl
  have hBridge26 : ((q11EdgeS003G015082P02U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = q11EdgeS003G015082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G015082P02AtanArgument_exact : q11EdgeS003G015082P02U / q11EdgeS003G015082Y = q11EdgeS003G015082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G015082P02U = N3.frac (9483785511856968299381) (5074153319198756845000) := rfl
  have hBridge2 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (278878977770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9483785511856968299381 : Int) * 1014830663839751369 * (1394394888850000000000 : Int) = (9483785511856968299381 : Int) * 5074153319198756845000 * (278878977770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G015082P02U / q11EdgeS003G015082Y) = N3.frac (9483785511856968299381) (1394394888850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G015082P02AtanArgument = N3.frac (9483785511856968299381) (1394394888850000000000) := rfl
  have hInt10 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9483785511856968299381 : Int) * 1394394888850000000000 = (9483785511856968299381 : Int) * 1394394888850000000000 := rfl
  have hBridge13 : (q11EdgeS003G015082P02U / q11EdgeS003G015082Y) = q11EdgeS003G015082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G015082P02LogK : Int := 2
def q11EdgeS003G015082P02LogDown : Rat := ((980989796751 : Rat) / 1099511627776)
def q11EdgeS003G015082P02LogUp : Rat := ((61311862297 : Rat) / 68719476736)
def q11EdgeS003G015082P02LogY : Rat := ((-118521831025 : Rat) / 2080501424527)
theorem q11EdgeS003G015082P02LogK_exact : logRed q11EdgeS003G015082P02LogArgument = q11EdgeS003G015082P02LogK := by
  have hBridge1 : q11EdgeS003G015082P02LogArgument = N3.frac (91886524740959142058168570803525963244983161) (25747031906735761170500941393434354025000000) := rfl
  have hInt2 : (25747031906735761170500941393434354025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11788603081469589449633554947860478129133559 : Int) * 91886524740959142058168570803525963244983161 + (42071403516745543215306240653398406043533459 : Int) * 25747031906735761170500941393434354025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G015082P02LogArgument.num = (91886524740959142058168570803525963244983161 : Int) ∧ q11EdgeS003G015082P02LogArgument.den = (25747031906735761170500941393434354025000000 : Nat) := N3.canonical hInt2 (-11788603081469589449633554947860478129133559) (42071403516745543215306240653398406043533459) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91886524740959142058168570803525963244983161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91886524740959142058168570803525963244983161 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91886524740959142058168570803525963244983161 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (91886524740959142058168570803525963244983161 : Int) * 1 * (102988127626943044682003765573737416100000000 : Int) = (91886524740959142058168570803525963244983161 : Int) * 25747031906735761170500941393434354025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G015082P02LogArgument / pow2z (2 : Int)) = N3.frac (91886524740959142058168570803525963244983161) (102988127626943044682003765573737416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (91886524740959142058168570803525963244983161 : Int) * 3 ≤ (4 : Int) * 102988127626943044682003765573737416100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136292936284894752553509349884371774665050517 rfl
  have hBridge42 : (q11EdgeS003G015082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (102988127626943044682003765573737416100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102988127626943044682003765573737416099999999 rfl
  have hInt45 : (2 : Int) * 102988127626943044682003765573737416100000000 ≤ (91886524740959142058168570803525963244983161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69683318968991336810498181263103057534949483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G015082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G015082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G015082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91886524740959142058168570803525963244983161 : Int) - (Nat.log2 25747031906735761170500941393434354025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G015082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G015082P02LogDown_exact : rdn (q11EdgeS003G015082P02LogArgument / pow2z q11EdgeS003G015082P02LogK) = q11EdgeS003G015082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G015082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G015082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P02LogArgument = N3.frac (91886524740959142058168570803525963244983161) (25747031906735761170500941393434354025000000) := rfl
  have hInt10 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102988127626943044682003765573737416100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91886524740959142058168570803525963244983161 : Int) * 1 * (102988127626943044682003765573737416100000000 : Int) = (91886524740959142058168570803525963244983161 : Int) * 25747031906735761170500941393434354025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P02LogArgument / pow2z q11EdgeS003G015082P02LogK) = N3.frac (91886524740959142058168570803525963244983161) (102988127626943044682003765573737416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102988127626943044682003765573737416100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (980989796751 : Int) * 102988127626943044682003765573737416100000000 ≤ (91886524740959142058168570803525963244983161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90777669833362743991021404386867325719879936 rfl
  have hInt18 : (91886524740959142058168570803525963244983161 : Int) * 1099511627776 < ((980989796751 : Int)+1) * 102988127626943044682003765573737416100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12210457793580300690982361186870090380120063 rfl
  have hBridge19 : (rdn (q11EdgeS003G015082P02LogArgument / pow2z q11EdgeS003G015082P02LogK)) = N3.frac (980989796751) 1099511627776 := root129_rdn_cert (980989796751 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082P02LogDown = N3.frac (980989796751) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (980989796751 : Int) * 1099511627776 = (980989796751 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G015082P02LogArgument / pow2z q11EdgeS003G015082P02LogK)) = q11EdgeS003G015082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082P02LogUp_exact : rup (q11EdgeS003G015082P02LogArgument / pow2z q11EdgeS003G015082P02LogK) = q11EdgeS003G015082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G015082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G015082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P02LogArgument = N3.frac (91886524740959142058168570803525963244983161) (25747031906735761170500941393434354025000000) := rfl
  have hInt10 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102988127626943044682003765573737416100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91886524740959142058168570803525963244983161 : Int) * 1 * (102988127626943044682003765573737416100000000 : Int) = (91886524740959142058168570803525963244983161 : Int) * 25747031906735761170500941393434354025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P02LogArgument / pow2z q11EdgeS003G015082P02LogK) = N3.frac (91886524740959142058168570803525963244983161) (102988127626943044682003765573737416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102988127626943044682003765573737416100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((980989796752 : Int)-1) * 102988127626943044682003765573737416100000000 < (91886524740959142058168570803525963244983161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90777669833362743991021404386867325719879935 rfl
  have hInt18 : (91886524740959142058168570803525963244983161 : Int) * 1099511627776 ≤ (980989796752 : Int) * 102988127626943044682003765573737416100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12210457793580300690982361186870090380120064 rfl
  have hBridge19 : (rup (q11EdgeS003G015082P02LogArgument / pow2z q11EdgeS003G015082P02LogK)) = N3.frac (980989796752) 1099511627776 := root129_rup_cert (980989796752 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082P02LogUp = N3.frac (61311862297) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (980989796752 : Int) * 68719476736 = (61311862297 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G015082P02LogArgument / pow2z q11EdgeS003G015082P02LogK)) = q11EdgeS003G015082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082P02LogY_exact : logCoordinate q11EdgeS003G015082P02LogDown = q11EdgeS003G015082P02LogY := by
  have hBridge1 : q11EdgeS003G015082P02LogDown = N3.frac (980989796751) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((980989796751 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-118521831025 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G015082P02LogDown - (1 : Rat)) = N3.frac (-118521831025) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((980989796751 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2080501424527 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G015082P02LogDown + (1 : Rat)) = N3.frac (2080501424527) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-118521831025 : Int) * 1099511627776 * (2080501424527 : Int) = (-118521831025 : Int) * 1099511627776 * (2080501424527 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G015082P02LogDown - (1 : Rat)) / (q11EdgeS003G015082P02LogDown + (1 : Rat))) = N3.frac (-118521831025) (2080501424527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G015082P02LogDown = ((q11EdgeS003G015082P02LogDown - (1 : Rat)) / (q11EdgeS003G015082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G015082P02LogDown = N3.frac (-118521831025) (2080501424527) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G015082P02LogY = N3.frac (-118521831025) (2080501424527) := rfl
  have hInt23 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-118521831025 : Int) * 2080501424527 = (-118521831025 : Int) * 2080501424527 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G015082P02LogDown = q11EdgeS003G015082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G015082P02LogH0 : Rat := ((1054105023764012519449963742124026992579516785989459840529766877327145530500465885483001632881577710118945016126813305887131132 : Rat) / 1052963724271119462131564223885861009846462548987768793392936500423709365955617200448208129014009882353629272736451183929636757)
def q11EdgeS003G015082P02LogH1 : Rat := ((81246174244922772447602954019058562809013541426676964173990132561502090876425679519074716725212919111 : Rat) / 243263737274836976798209361678583723602514224934116352220913520696724819016178316969000710770269665333)
def q11EdgeS003G015082P02LogH2 : Rat := ((56331258719765362855014334915723804247443664799083692324693506355461573542752 : Rat) / 281003250676486833666259940786649672774072762915473006610330408244188572729385)
def q11EdgeS003G015082P02LogH3 : Rat := ((1859537812405537755613120925012413565435397690746159 : Rat) / 12983904263797620320204716587567734665001445101450613)
def q11EdgeS003G015082P02LogH4 : Rat := ((47739774771913306921866644 : Rat) / 428520131568428751440199171)
def q11EdgeS003G015082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082P02LogP1 : Rat := ((14047424429518652550625 : Rat) / 4328486177458876277173729)
def q11EdgeS003G015082P02LogP2 : Rat := ((197330133103037441060894568904519818187890625 : Rat) / 18735792588452554574609980645840886962484047765441)
def q11EdgeS003G015082P02LogP3 : Rat := ((2771980132431775500509519158563881536633752293399088863144775390625 : Rat) / 81097619242853343049425668336695432258029657407062916770658126477399299489)
def q11EdgeS003G015082P02LogP4 : Rat := ((38939181430462472907668687022190442153452491363204576345917636375904711893115386962890625 : Rat) / 351029923917513675033491142393338706497134523714453610708388918754292668133013444399712425353924481)
def q11EdgeS003G015082P02LogP5 : Rat := ((546995208491737612459094773160780606843223802663776129781525796444305601236090183853617949905815219879150390625 : Rat) / 1519428173551398935254782429849727286935732393921744290610297980409393024466980087226851557018773279009566050124749183159649)
def q11EdgeS003G015082P02LogP6 : Rat := ((7683873854596483641979916051665120323857391273608677433629359064870599219075459500950486476198051110243318167340784132480621337890625 : Rat) / 6576823846858816833974988269461406342198364978111131872658511004537964816339863765231402400394104348180132494261772344354475071721086380587915661121)
theorem q11EdgeS003G015082P02LogH6_exact : hsum (q11EdgeS003G015082P02LogY ^ 2) 6 0 = q11EdgeS003G015082P02LogH6 := by
  have hBridge1 : q11EdgeS003G015082P02LogY = N3.frac (-118521831025) (2080501424527) := rfl
  have hInt2 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118521831025 : Int) * (-118521831025 : Int) * (4328486177458876277173729 : Int) = (14047424429518652550625 : Int) * 2080501424527 * 2080501424527 := rfl
  have hBridge6 : (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogY) = N3.frac (14047424429518652550625) (4328486177458876277173729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P02LogY ^ 2) = (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogY) := pow_two q11EdgeS003G015082P02LogY
  have hBridge8 : (q11EdgeS003G015082P02LogY ^ 2) = N3.frac (14047424429518652550625) (4328486177458876277173729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G015082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G015082P02LogH5_exact : hsum (q11EdgeS003G015082P02LogY ^ 2) 5 1 = q11EdgeS003G015082P02LogH5 := by
  have hBridge1 : q11EdgeS003G015082P02LogY = N3.frac (-118521831025) (2080501424527) := rfl
  have hInt2 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118521831025 : Int) * (-118521831025 : Int) * (4328486177458876277173729 : Int) = (14047424429518652550625 : Int) * 2080501424527 * 2080501424527 := rfl
  have hBridge6 : (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogY) = N3.frac (14047424429518652550625) (4328486177458876277173729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P02LogY ^ 2) = (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogY) := pow_two q11EdgeS003G015082P02LogY
  have hBridge8 : (q11EdgeS003G015082P02LogY ^ 2) = N3.frac (14047424429518652550625) (4328486177458876277173729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14047424429518652550625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4328486177458876277173729 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G015082P02LogY ^ 2) * q11EdgeS003G015082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082P02LogY ^ 2) * q11EdgeS003G015082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082P02LogY ^ 2) * q11EdgeS003G015082P02LogH6)) = q11EdgeS003G015082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P02LogY ^ 2) 5 0 q11EdgeS003G015082P02LogH6 q11EdgeS003G015082P02LogH5 q11EdgeS003G015082P02LogH6_exact hBridge32
theorem q11EdgeS003G015082P02LogH4_exact : hsum (q11EdgeS003G015082P02LogY ^ 2) 4 2 = q11EdgeS003G015082P02LogH4 := by
  have hBridge1 : q11EdgeS003G015082P02LogY = N3.frac (-118521831025) (2080501424527) := rfl
  have hInt2 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118521831025 : Int) * (-118521831025 : Int) * (4328486177458876277173729 : Int) = (14047424429518652550625 : Int) * 2080501424527 * 2080501424527 := rfl
  have hBridge6 : (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogY) = N3.frac (14047424429518652550625) (4328486177458876277173729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P02LogY ^ 2) = (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogY) := pow_two q11EdgeS003G015082P02LogY
  have hBridge8 : (q11EdgeS003G015082P02LogY ^ 2) = N3.frac (14047424429518652550625) (4328486177458876277173729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P02LogH4 = N3.frac (47739774771913306921866644) (428520131568428751440199171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47613347952047639048911019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14047424429518652550625 : Int) * (1 : Int) * (47613347952047639048911019 : Int) = (14047424429518652550625 : Int) * 4328486177458876277173729 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G015082P02LogY ^ 2) * q11EdgeS003G015082P02LogH5) = N3.frac (14047424429518652550625) (47613347952047639048911019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47613347952047639048911019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (428520131568428751440199171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47613347952047639048911019 + (14047424429518652550625 : Int) * 9) * (428520131568428751440199171 : Int) = (47739774771913306921866644 : Int) * 9 * 47613347952047639048911019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082P02LogY ^ 2) * q11EdgeS003G015082P02LogH5)) = N3.frac (47739774771913306921866644) (428520131568428751440199171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (428520131568428751440199171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (428520131568428751440199171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47739774771913306921866644 : Int) * 428520131568428751440199171 = (47739774771913306921866644 : Int) * 428520131568428751440199171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082P02LogY ^ 2) * q11EdgeS003G015082P02LogH5)) = q11EdgeS003G015082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P02LogY ^ 2) 4 1 q11EdgeS003G015082P02LogH5 q11EdgeS003G015082P02LogH4 q11EdgeS003G015082P02LogH5_exact hBridge32
theorem q11EdgeS003G015082P02LogH3_exact : hsum (q11EdgeS003G015082P02LogY ^ 2) 3 3 = q11EdgeS003G015082P02LogH3 := by
  have hBridge1 : q11EdgeS003G015082P02LogY = N3.frac (-118521831025) (2080501424527) := rfl
  have hInt2 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118521831025 : Int) * (-118521831025 : Int) * (4328486177458876277173729 : Int) = (14047424429518652550625 : Int) * 2080501424527 * 2080501424527 := rfl
  have hBridge6 : (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogY) = N3.frac (14047424429518652550625) (4328486177458876277173729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P02LogY ^ 2) = (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogY) := pow_two q11EdgeS003G015082P02LogY
  have hBridge8 : (q11EdgeS003G015082P02LogY ^ 2) = N3.frac (14047424429518652550625) (4328486177458876277173729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P02LogH3 = N3.frac (1859537812405537755613120925012413565435397690746159) (12983904263797620320204716587567734665001445101450613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P02LogH4 = N3.frac (47739774771913306921866644) (428520131568428751440199171) := rfl
  have hInt19 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (428520131568428751440199171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1854843466256802902886388083938247809285920728778659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14047424429518652550625 : Int) * (47739774771913306921866644 : Int) * (1854843466256802902886388083938247809285920728778659 : Int) = (670620878390693246676120153452250878496708852500 : Int) * 4328486177458876277173729 * 428520131568428751440199171 := rfl
  have hBridge23 : ((q11EdgeS003G015082P02LogY ^ 2) * q11EdgeS003G015082P02LogH4) = N3.frac (670620878390693246676120153452250878496708852500) (1854843466256802902886388083938247809285920728778659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1854843466256802902886388083938247809285920728778659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12983904263797620320204716587567734665001445101450613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1854843466256802902886388083938247809285920728778659 + (670620878390693246676120153452250878496708852500 : Int) * 7) * (12983904263797620320204716587567734665001445101450613 : Int) = (1859537812405537755613120925012413565435397690746159 : Int) * 7 * 1854843466256802902886388083938247809285920728778659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082P02LogY ^ 2) * q11EdgeS003G015082P02LogH4)) = N3.frac (1859537812405537755613120925012413565435397690746159) (12983904263797620320204716587567734665001445101450613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12983904263797620320204716587567734665001445101450613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12983904263797620320204716587567734665001445101450613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1859537812405537755613120925012413565435397690746159 : Int) * 12983904263797620320204716587567734665001445101450613 = (1859537812405537755613120925012413565435397690746159 : Int) * 12983904263797620320204716587567734665001445101450613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082P02LogY ^ 2) * q11EdgeS003G015082P02LogH4)) = q11EdgeS003G015082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P02LogY ^ 2) 3 2 q11EdgeS003G015082P02LogH4 q11EdgeS003G015082P02LogH3 q11EdgeS003G015082P02LogH4_exact hBridge32
theorem q11EdgeS003G015082P02LogH2_exact : hsum (q11EdgeS003G015082P02LogY ^ 2) 2 4 = q11EdgeS003G015082P02LogH2 := by
  have hBridge1 : q11EdgeS003G015082P02LogY = N3.frac (-118521831025) (2080501424527) := rfl
  have hInt2 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118521831025 : Int) * (-118521831025 : Int) * (4328486177458876277173729 : Int) = (14047424429518652550625 : Int) * 2080501424527 * 2080501424527 := rfl
  have hBridge6 : (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogY) = N3.frac (14047424429518652550625) (4328486177458876277173729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P02LogY ^ 2) = (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogY) := pow_two q11EdgeS003G015082P02LogY
  have hBridge8 : (q11EdgeS003G015082P02LogY ^ 2) = N3.frac (14047424429518652550625) (4328486177458876277173729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P02LogH2 = N3.frac (56331258719765362855014334915723804247443664799083692324693506355461573542752) (281003250676486833666259940786649672774072762915473006610330408244188572729385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P02LogH3 = N3.frac (1859537812405537755613120925012413565435397690746159) (12983904263797620320204716587567734665001445101450613) := rfl
  have hInt19 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12983904263797620320204716587567734665001445101450613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56200650135297366733251988157329934554814552583094601322066081648837714545877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14047424429518652550625 : Int) * (1859537812405537755613120925012413565435397690746159 : Int) * (56200650135297366733251988157329934554814552583094601322066081648837714545877 : Int) = (26121716893599224352469351678773938525822443197818200525484941324771799375 : Int) * 4328486177458876277173729 * 12983904263797620320204716587567734665001445101450613 := rfl
  have hBridge23 : ((q11EdgeS003G015082P02LogY ^ 2) * q11EdgeS003G015082P02LogH3) = N3.frac (26121716893599224352469351678773938525822443197818200525484941324771799375) (56200650135297366733251988157329934554814552583094601322066081648837714545877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56200650135297366733251988157329934554814552583094601322066081648837714545877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (281003250676486833666259940786649672774072762915473006610330408244188572729385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56200650135297366733251988157329934554814552583094601322066081648837714545877 + (26121716893599224352469351678773938525822443197818200525484941324771799375 : Int) * 5) * (281003250676486833666259940786649672774072762915473006610330408244188572729385 : Int) = (56331258719765362855014334915723804247443664799083692324693506355461573542752 : Int) * 5 * 56200650135297366733251988157329934554814552583094601322066081648837714545877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082P02LogY ^ 2) * q11EdgeS003G015082P02LogH3)) = N3.frac (56331258719765362855014334915723804247443664799083692324693506355461573542752) (281003250676486833666259940786649672774072762915473006610330408244188572729385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (281003250676486833666259940786649672774072762915473006610330408244188572729385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (281003250676486833666259940786649672774072762915473006610330408244188572729385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56331258719765362855014334915723804247443664799083692324693506355461573542752 : Int) * 281003250676486833666259940786649672774072762915473006610330408244188572729385 = (56331258719765362855014334915723804247443664799083692324693506355461573542752 : Int) * 281003250676486833666259940786649672774072762915473006610330408244188572729385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082P02LogY ^ 2) * q11EdgeS003G015082P02LogH3)) = q11EdgeS003G015082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P02LogY ^ 2) 2 3 q11EdgeS003G015082P02LogH3 q11EdgeS003G015082P02LogH2 q11EdgeS003G015082P02LogH3_exact hBridge32
theorem q11EdgeS003G015082P02LogH1_exact : hsum (q11EdgeS003G015082P02LogY ^ 2) 1 5 = q11EdgeS003G015082P02LogH1 := by
  have hBridge1 : q11EdgeS003G015082P02LogY = N3.frac (-118521831025) (2080501424527) := rfl
  have hInt2 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118521831025 : Int) * (-118521831025 : Int) * (4328486177458876277173729 : Int) = (14047424429518652550625 : Int) * 2080501424527 * 2080501424527 := rfl
  have hBridge6 : (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogY) = N3.frac (14047424429518652550625) (4328486177458876277173729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P02LogY ^ 2) = (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogY) := pow_two q11EdgeS003G015082P02LogY
  have hBridge8 : (q11EdgeS003G015082P02LogY ^ 2) = N3.frac (14047424429518652550625) (4328486177458876277173729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P02LogH1 = N3.frac (81246174244922772447602954019058562809013541426676964173990132561502090876425679519074716725212919111) (243263737274836976798209361678583723602514224934116352220913520696724819016178316969000710770269665333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P02LogH2 = N3.frac (56331258719765362855014334915723804247443664799083692324693506355461573542752) (281003250676486833666259940786649672774072762915473006610330408244188572729385) := rfl
  have hInt19 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (281003250676486833666259940786649672774072762915473006610330408244188572729385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (243263737274836976798209361678583723602514224934116352220913520696724819016178316969000710770269665333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14047424429518652550625 : Int) * (56331258719765362855014334915723804247443664799083692324693506355461573542752 : Int) * (243263737274836976798209361678583723602514224934116352220913520696724819016178316969000710770269665333 : Int) = (158261819977113514866500126197321608175466448638180100352292329260484537699573862741146468456364000 : Int) * 4328486177458876277173729 * 281003250676486833666259940786649672774072762915473006610330408244188572729385 := rfl
  have hBridge23 : ((q11EdgeS003G015082P02LogY ^ 2) * q11EdgeS003G015082P02LogH2) = N3.frac (158261819977113514866500126197321608175466448638180100352292329260484537699573862741146468456364000) (243263737274836976798209361678583723602514224934116352220913520696724819016178316969000710770269665333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (243263737274836976798209361678583723602514224934116352220913520696724819016178316969000710770269665333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (243263737274836976798209361678583723602514224934116352220913520696724819016178316969000710770269665333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 243263737274836976798209361678583723602514224934116352220913520696724819016178316969000710770269665333 + (158261819977113514866500126197321608175466448638180100352292329260484537699573862741146468456364000 : Int) * 3) * (243263737274836976798209361678583723602514224934116352220913520696724819016178316969000710770269665333 : Int) = (81246174244922772447602954019058562809013541426676964173990132561502090876425679519074716725212919111 : Int) * 3 * 243263737274836976798209361678583723602514224934116352220913520696724819016178316969000710770269665333 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082P02LogY ^ 2) * q11EdgeS003G015082P02LogH2)) = N3.frac (81246174244922772447602954019058562809013541426676964173990132561502090876425679519074716725212919111) (243263737274836976798209361678583723602514224934116352220913520696724819016178316969000710770269665333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (243263737274836976798209361678583723602514224934116352220913520696724819016178316969000710770269665333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (243263737274836976798209361678583723602514224934116352220913520696724819016178316969000710770269665333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (81246174244922772447602954019058562809013541426676964173990132561502090876425679519074716725212919111 : Int) * 243263737274836976798209361678583723602514224934116352220913520696724819016178316969000710770269665333 = (81246174244922772447602954019058562809013541426676964173990132561502090876425679519074716725212919111 : Int) * 243263737274836976798209361678583723602514224934116352220913520696724819016178316969000710770269665333 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082P02LogY ^ 2) * q11EdgeS003G015082P02LogH2)) = q11EdgeS003G015082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P02LogY ^ 2) 1 4 q11EdgeS003G015082P02LogH2 q11EdgeS003G015082P02LogH1 q11EdgeS003G015082P02LogH2_exact hBridge32
theorem q11EdgeS003G015082P02LogH0_exact : hsum (q11EdgeS003G015082P02LogY ^ 2) 0 6 = q11EdgeS003G015082P02LogH0 := by
  have hBridge1 : q11EdgeS003G015082P02LogY = N3.frac (-118521831025) (2080501424527) := rfl
  have hInt2 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118521831025 : Int) * (-118521831025 : Int) * (4328486177458876277173729 : Int) = (14047424429518652550625 : Int) * 2080501424527 * 2080501424527 := rfl
  have hBridge6 : (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogY) = N3.frac (14047424429518652550625) (4328486177458876277173729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P02LogY ^ 2) = (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogY) := pow_two q11EdgeS003G015082P02LogY
  have hBridge8 : (q11EdgeS003G015082P02LogY ^ 2) = N3.frac (14047424429518652550625) (4328486177458876277173729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P02LogH0 = N3.frac (1054105023764012519449963742124026992579516785989459840529766877327145530500465885483001632881577710118945016126813305887131132) (1052963724271119462131564223885861009846462548987768793392936500423709365955617200448208129014009882353629272736451183929636757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P02LogH1 = N3.frac (81246174244922772447602954019058562809013541426676964173990132561502090876425679519074716725212919111) (243263737274836976798209361678583723602514224934116352220913520696724819016178316969000710770269665333) := rfl
  have hInt19 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (243263737274836976798209361678583723602514224934116352220913520696724819016178316969000710770269665333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1052963724271119462131564223885861009846462548987768793392936500423709365955617200448208129014009882353629272736451183929636757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14047424429518652550625 : Int) * (81246174244922772447602954019058562809013541426676964173990132561502090876425679519074716725212919111 : Int) * (1052963724271119462131564223885861009846462548987768793392936500423709365955617200448208129014009882353629272736451183929636757 : Int) = (1141299492893057318399518238165982733054237001691047136830376903436164544848685034793503867567827765315743390362121957494375 : Int) * 4328486177458876277173729 * 243263737274836976798209361678583723602514224934116352220913520696724819016178316969000710770269665333 := rfl
  have hBridge23 : ((q11EdgeS003G015082P02LogY ^ 2) * q11EdgeS003G015082P02LogH1) = N3.frac (1141299492893057318399518238165982733054237001691047136830376903436164544848685034793503867567827765315743390362121957494375) (1052963724271119462131564223885861009846462548987768793392936500423709365955617200448208129014009882353629272736451183929636757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1052963724271119462131564223885861009846462548987768793392936500423709365955617200448208129014009882353629272736451183929636757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1052963724271119462131564223885861009846462548987768793392936500423709365955617200448208129014009882353629272736451183929636757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1052963724271119462131564223885861009846462548987768793392936500423709365955617200448208129014009882353629272736451183929636757 + (1141299492893057318399518238165982733054237001691047136830376903436164544848685034793503867567827765315743390362121957494375 : Int) * 1) * (1052963724271119462131564223885861009846462548987768793392936500423709365955617200448208129014009882353629272736451183929636757 : Int) = (1054105023764012519449963742124026992579516785989459840529766877327145530500465885483001632881577710118945016126813305887131132 : Int) * 1 * 1052963724271119462131564223885861009846462548987768793392936500423709365955617200448208129014009882353629272736451183929636757 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082P02LogY ^ 2) * q11EdgeS003G015082P02LogH1)) = N3.frac (1054105023764012519449963742124026992579516785989459840529766877327145530500465885483001632881577710118945016126813305887131132) (1052963724271119462131564223885861009846462548987768793392936500423709365955617200448208129014009882353629272736451183929636757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1052963724271119462131564223885861009846462548987768793392936500423709365955617200448208129014009882353629272736451183929636757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1052963724271119462131564223885861009846462548987768793392936500423709365955617200448208129014009882353629272736451183929636757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1054105023764012519449963742124026992579516785989459840529766877327145530500465885483001632881577710118945016126813305887131132 : Int) * 1052963724271119462131564223885861009846462548987768793392936500423709365955617200448208129014009882353629272736451183929636757 = (1054105023764012519449963742124026992579516785989459840529766877327145530500465885483001632881577710118945016126813305887131132 : Int) * 1052963724271119462131564223885861009846462548987768793392936500423709365955617200448208129014009882353629272736451183929636757 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082P02LogY ^ 2) * q11EdgeS003G015082P02LogH1)) = q11EdgeS003G015082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P02LogY ^ 2) 0 5 q11EdgeS003G015082P02LogH1 q11EdgeS003G015082P02LogH0 q11EdgeS003G015082P02LogH1_exact hBridge32
theorem q11EdgeS003G015082P02LogP0_exact : (q11EdgeS003G015082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G015082P02LogP0 := by
  have hBridge1 : q11EdgeS003G015082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G015082P02LogP1_exact : (q11EdgeS003G015082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G015082P02LogP1 := by
  have hBridge1 : q11EdgeS003G015082P02LogP1 = N3.frac (14047424429518652550625) (4328486177458876277173729) := rfl
  have hBridge2 : q11EdgeS003G015082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082P02LogY = N3.frac (-118521831025) (2080501424527) := rfl
  have hInt4 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118521831025 : Int) * (-118521831025 : Int) * (4328486177458876277173729 : Int) = (14047424429518652550625 : Int) * 2080501424527 * 2080501424527 := rfl
  have hBridge8 : (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogY) = N3.frac (14047424429518652550625) (4328486177458876277173729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P02LogY ^ 2) = (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogY) := pow_two q11EdgeS003G015082P02LogY
  have hBridge10 : (q11EdgeS003G015082P02LogY ^ 2) = N3.frac (14047424429518652550625) (4328486177458876277173729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (14047424429518652550625 : Int) * (4328486177458876277173729 : Int) = (14047424429518652550625 : Int) * 1 * 4328486177458876277173729 := rfl
  have hBridge15 : (q11EdgeS003G015082P02LogP0 * (q11EdgeS003G015082P02LogY ^ 2)) = N3.frac (14047424429518652550625) (4328486177458876277173729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14047424429518652550625 : Int) * 4328486177458876277173729 = (14047424429518652550625 : Int) * 4328486177458876277173729 := rfl
  have hBridge19 : (q11EdgeS003G015082P02LogP0 * (q11EdgeS003G015082P02LogY ^ 2)) = q11EdgeS003G015082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P02LogY ^ 2) 0 q11EdgeS003G015082P02LogP0 q11EdgeS003G015082P02LogP1 q11EdgeS003G015082P02LogP0_exact hBridge19
theorem q11EdgeS003G015082P02LogP2_exact : (q11EdgeS003G015082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G015082P02LogP2 := by
  have hBridge1 : q11EdgeS003G015082P02LogP2 = N3.frac (197330133103037441060894568904519818187890625) (18735792588452554574609980645840886962484047765441) := rfl
  have hBridge2 : q11EdgeS003G015082P02LogP1 = N3.frac (14047424429518652550625) (4328486177458876277173729) := rfl
  have hBridge3 : q11EdgeS003G015082P02LogY = N3.frac (-118521831025) (2080501424527) := rfl
  have hInt4 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118521831025 : Int) * (-118521831025 : Int) * (4328486177458876277173729 : Int) = (14047424429518652550625 : Int) * 2080501424527 * 2080501424527 := rfl
  have hBridge8 : (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogY) = N3.frac (14047424429518652550625) (4328486177458876277173729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P02LogY ^ 2) = (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogY) := pow_two q11EdgeS003G015082P02LogY
  have hBridge10 : (q11EdgeS003G015082P02LogY ^ 2) = N3.frac (14047424429518652550625) (4328486177458876277173729) := hBridge9.trans hBridge8
  have hInt11 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18735792588452554574609980645840886962484047765441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14047424429518652550625 : Int) * (14047424429518652550625 : Int) * (18735792588452554574609980645840886962484047765441 : Int) = (197330133103037441060894568904519818187890625 : Int) * 4328486177458876277173729 * 4328486177458876277173729 := rfl
  have hBridge15 : (q11EdgeS003G015082P02LogP1 * (q11EdgeS003G015082P02LogY ^ 2)) = N3.frac (197330133103037441060894568904519818187890625) (18735792588452554574609980645840886962484047765441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18735792588452554574609980645840886962484047765441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18735792588452554574609980645840886962484047765441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (197330133103037441060894568904519818187890625 : Int) * 18735792588452554574609980645840886962484047765441 = (197330133103037441060894568904519818187890625 : Int) * 18735792588452554574609980645840886962484047765441 := rfl
  have hBridge19 : (q11EdgeS003G015082P02LogP1 * (q11EdgeS003G015082P02LogY ^ 2)) = q11EdgeS003G015082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P02LogY ^ 2) 1 q11EdgeS003G015082P02LogP1 q11EdgeS003G015082P02LogP2 q11EdgeS003G015082P02LogP1_exact hBridge19
theorem q11EdgeS003G015082P02LogP3_exact : (q11EdgeS003G015082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G015082P02LogP3 := by
  have hBridge1 : q11EdgeS003G015082P02LogP3 = N3.frac (2771980132431775500509519158563881536633752293399088863144775390625) (81097619242853343049425668336695432258029657407062916770658126477399299489) := rfl
  have hBridge2 : q11EdgeS003G015082P02LogP2 = N3.frac (197330133103037441060894568904519818187890625) (18735792588452554574609980645840886962484047765441) := rfl
  have hBridge3 : q11EdgeS003G015082P02LogY = N3.frac (-118521831025) (2080501424527) := rfl
  have hInt4 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118521831025 : Int) * (-118521831025 : Int) * (4328486177458876277173729 : Int) = (14047424429518652550625 : Int) * 2080501424527 * 2080501424527 := rfl
  have hBridge8 : (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogY) = N3.frac (14047424429518652550625) (4328486177458876277173729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P02LogY ^ 2) = (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogY) := pow_two q11EdgeS003G015082P02LogY
  have hBridge10 : (q11EdgeS003G015082P02LogY ^ 2) = N3.frac (14047424429518652550625) (4328486177458876277173729) := hBridge9.trans hBridge8
  have hInt11 : (18735792588452554574609980645840886962484047765441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81097619242853343049425668336695432258029657407062916770658126477399299489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (197330133103037441060894568904519818187890625 : Int) * (14047424429518652550625 : Int) * (81097619242853343049425668336695432258029657407062916770658126477399299489 : Int) = (2771980132431775500509519158563881536633752293399088863144775390625 : Int) * 18735792588452554574609980645840886962484047765441 * 4328486177458876277173729 := rfl
  have hBridge15 : (q11EdgeS003G015082P02LogP2 * (q11EdgeS003G015082P02LogY ^ 2)) = N3.frac (2771980132431775500509519158563881536633752293399088863144775390625) (81097619242853343049425668336695432258029657407062916770658126477399299489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (81097619242853343049425668336695432258029657407062916770658126477399299489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (81097619242853343049425668336695432258029657407062916770658126477399299489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2771980132431775500509519158563881536633752293399088863144775390625 : Int) * 81097619242853343049425668336695432258029657407062916770658126477399299489 = (2771980132431775500509519158563881536633752293399088863144775390625 : Int) * 81097619242853343049425668336695432258029657407062916770658126477399299489 := rfl
  have hBridge19 : (q11EdgeS003G015082P02LogP2 * (q11EdgeS003G015082P02LogY ^ 2)) = q11EdgeS003G015082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P02LogY ^ 2) 2 q11EdgeS003G015082P02LogP2 q11EdgeS003G015082P02LogP3 q11EdgeS003G015082P02LogP2_exact hBridge19
theorem q11EdgeS003G015082P02LogP4_exact : (q11EdgeS003G015082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G015082P02LogP4 := by
  have hBridge1 : q11EdgeS003G015082P02LogP4 = N3.frac (38939181430462472907668687022190442153452491363204576345917636375904711893115386962890625) (351029923917513675033491142393338706497134523714453610708388918754292668133013444399712425353924481) := rfl
  have hBridge2 : q11EdgeS003G015082P02LogP3 = N3.frac (2771980132431775500509519158563881536633752293399088863144775390625) (81097619242853343049425668336695432258029657407062916770658126477399299489) := rfl
  have hBridge3 : q11EdgeS003G015082P02LogY = N3.frac (-118521831025) (2080501424527) := rfl
  have hInt4 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118521831025 : Int) * (-118521831025 : Int) * (4328486177458876277173729 : Int) = (14047424429518652550625 : Int) * 2080501424527 * 2080501424527 := rfl
  have hBridge8 : (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogY) = N3.frac (14047424429518652550625) (4328486177458876277173729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P02LogY ^ 2) = (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogY) := pow_two q11EdgeS003G015082P02LogY
  have hBridge10 : (q11EdgeS003G015082P02LogY ^ 2) = N3.frac (14047424429518652550625) (4328486177458876277173729) := hBridge9.trans hBridge8
  have hInt11 : (81097619242853343049425668336695432258029657407062916770658126477399299489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (351029923917513675033491142393338706497134523714453610708388918754292668133013444399712425353924481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2771980132431775500509519158563881536633752293399088863144775390625 : Int) * (14047424429518652550625 : Int) * (351029923917513675033491142393338706497134523714453610708388918754292668133013444399712425353924481 : Int) = (38939181430462472907668687022190442153452491363204576345917636375904711893115386962890625 : Int) * 81097619242853343049425668336695432258029657407062916770658126477399299489 * 4328486177458876277173729 := rfl
  have hBridge15 : (q11EdgeS003G015082P02LogP3 * (q11EdgeS003G015082P02LogY ^ 2)) = N3.frac (38939181430462472907668687022190442153452491363204576345917636375904711893115386962890625) (351029923917513675033491142393338706497134523714453610708388918754292668133013444399712425353924481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (351029923917513675033491142393338706497134523714453610708388918754292668133013444399712425353924481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (351029923917513675033491142393338706497134523714453610708388918754292668133013444399712425353924481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38939181430462472907668687022190442153452491363204576345917636375904711893115386962890625 : Int) * 351029923917513675033491142393338706497134523714453610708388918754292668133013444399712425353924481 = (38939181430462472907668687022190442153452491363204576345917636375904711893115386962890625 : Int) * 351029923917513675033491142393338706497134523714453610708388918754292668133013444399712425353924481 := rfl
  have hBridge19 : (q11EdgeS003G015082P02LogP3 * (q11EdgeS003G015082P02LogY ^ 2)) = q11EdgeS003G015082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P02LogY ^ 2) 3 q11EdgeS003G015082P02LogP3 q11EdgeS003G015082P02LogP4 q11EdgeS003G015082P02LogP3_exact hBridge19
theorem q11EdgeS003G015082P02LogP5_exact : (q11EdgeS003G015082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G015082P02LogP5 := by
  have hBridge1 : q11EdgeS003G015082P02LogP5 = N3.frac (546995208491737612459094773160780606843223802663776129781525796444305601236090183853617949905815219879150390625) (1519428173551398935254782429849727286935732393921744290610297980409393024466980087226851557018773279009566050124749183159649) := rfl
  have hBridge2 : q11EdgeS003G015082P02LogP4 = N3.frac (38939181430462472907668687022190442153452491363204576345917636375904711893115386962890625) (351029923917513675033491142393338706497134523714453610708388918754292668133013444399712425353924481) := rfl
  have hBridge3 : q11EdgeS003G015082P02LogY = N3.frac (-118521831025) (2080501424527) := rfl
  have hInt4 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118521831025 : Int) * (-118521831025 : Int) * (4328486177458876277173729 : Int) = (14047424429518652550625 : Int) * 2080501424527 * 2080501424527 := rfl
  have hBridge8 : (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogY) = N3.frac (14047424429518652550625) (4328486177458876277173729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P02LogY ^ 2) = (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogY) := pow_two q11EdgeS003G015082P02LogY
  have hBridge10 : (q11EdgeS003G015082P02LogY ^ 2) = N3.frac (14047424429518652550625) (4328486177458876277173729) := hBridge9.trans hBridge8
  have hInt11 : (351029923917513675033491142393338706497134523714453610708388918754292668133013444399712425353924481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1519428173551398935254782429849727286935732393921744290610297980409393024466980087226851557018773279009566050124749183159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38939181430462472907668687022190442153452491363204576345917636375904711893115386962890625 : Int) * (14047424429518652550625 : Int) * (1519428173551398935254782429849727286935732393921744290610297980409393024466980087226851557018773279009566050124749183159649 : Int) = (546995208491737612459094773160780606843223802663776129781525796444305601236090183853617949905815219879150390625 : Int) * 351029923917513675033491142393338706497134523714453610708388918754292668133013444399712425353924481 * 4328486177458876277173729 := rfl
  have hBridge15 : (q11EdgeS003G015082P02LogP4 * (q11EdgeS003G015082P02LogY ^ 2)) = N3.frac (546995208491737612459094773160780606843223802663776129781525796444305601236090183853617949905815219879150390625) (1519428173551398935254782429849727286935732393921744290610297980409393024466980087226851557018773279009566050124749183159649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1519428173551398935254782429849727286935732393921744290610297980409393024466980087226851557018773279009566050124749183159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1519428173551398935254782429849727286935732393921744290610297980409393024466980087226851557018773279009566050124749183159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (546995208491737612459094773160780606843223802663776129781525796444305601236090183853617949905815219879150390625 : Int) * 1519428173551398935254782429849727286935732393921744290610297980409393024466980087226851557018773279009566050124749183159649 = (546995208491737612459094773160780606843223802663776129781525796444305601236090183853617949905815219879150390625 : Int) * 1519428173551398935254782429849727286935732393921744290610297980409393024466980087226851557018773279009566050124749183159649 := rfl
  have hBridge19 : (q11EdgeS003G015082P02LogP4 * (q11EdgeS003G015082P02LogY ^ 2)) = q11EdgeS003G015082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P02LogY ^ 2) 4 q11EdgeS003G015082P02LogP4 q11EdgeS003G015082P02LogP5 q11EdgeS003G015082P02LogP4_exact hBridge19
theorem q11EdgeS003G015082P02LogP6_exact : (q11EdgeS003G015082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G015082P02LogP6 := by
  have hBridge1 : q11EdgeS003G015082P02LogP6 = N3.frac (7683873854596483641979916051665120323857391273608677433629359064870599219075459500950486476198051110243318167340784132480621337890625) (6576823846858816833974988269461406342198364978111131872658511004537964816339863765231402400394104348180132494261772344354475071721086380587915661121) := rfl
  have hBridge2 : q11EdgeS003G015082P02LogP5 = N3.frac (546995208491737612459094773160780606843223802663776129781525796444305601236090183853617949905815219879150390625) (1519428173551398935254782429849727286935732393921744290610297980409393024466980087226851557018773279009566050124749183159649) := rfl
  have hBridge3 : q11EdgeS003G015082P02LogY = N3.frac (-118521831025) (2080501424527) := rfl
  have hInt4 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118521831025 : Int) * (-118521831025 : Int) * (4328486177458876277173729 : Int) = (14047424429518652550625 : Int) * 2080501424527 * 2080501424527 := rfl
  have hBridge8 : (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogY) = N3.frac (14047424429518652550625) (4328486177458876277173729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P02LogY ^ 2) = (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogY) := pow_two q11EdgeS003G015082P02LogY
  have hBridge10 : (q11EdgeS003G015082P02LogY ^ 2) = N3.frac (14047424429518652550625) (4328486177458876277173729) := hBridge9.trans hBridge8
  have hInt11 : (1519428173551398935254782429849727286935732393921744290610297980409393024466980087226851557018773279009566050124749183159649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6576823846858816833974988269461406342198364978111131872658511004537964816339863765231402400394104348180132494261772344354475071721086380587915661121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (546995208491737612459094773160780606843223802663776129781525796444305601236090183853617949905815219879150390625 : Int) * (14047424429518652550625 : Int) * (6576823846858816833974988269461406342198364978111131872658511004537964816339863765231402400394104348180132494261772344354475071721086380587915661121 : Int) = (7683873854596483641979916051665120323857391273608677433629359064870599219075459500950486476198051110243318167340784132480621337890625 : Int) * 1519428173551398935254782429849727286935732393921744290610297980409393024466980087226851557018773279009566050124749183159649 * 4328486177458876277173729 := rfl
  have hBridge15 : (q11EdgeS003G015082P02LogP5 * (q11EdgeS003G015082P02LogY ^ 2)) = N3.frac (7683873854596483641979916051665120323857391273608677433629359064870599219075459500950486476198051110243318167340784132480621337890625) (6576823846858816833974988269461406342198364978111131872658511004537964816339863765231402400394104348180132494261772344354475071721086380587915661121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6576823846858816833974988269461406342198364978111131872658511004537964816339863765231402400394104348180132494261772344354475071721086380587915661121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6576823846858816833974988269461406342198364978111131872658511004537964816339863765231402400394104348180132494261772344354475071721086380587915661121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7683873854596483641979916051665120323857391273608677433629359064870599219075459500950486476198051110243318167340784132480621337890625 : Int) * 6576823846858816833974988269461406342198364978111131872658511004537964816339863765231402400394104348180132494261772344354475071721086380587915661121 = (7683873854596483641979916051665120323857391273608677433629359064870599219075459500950486476198051110243318167340784132480621337890625 : Int) * 6576823846858816833974988269461406342198364978111131872658511004537964816339863765231402400394104348180132494261772344354475071721086380587915661121 := rfl
  have hBridge19 : (q11EdgeS003G015082P02LogP5 * (q11EdgeS003G015082P02LogY ^ 2)) = q11EdgeS003G015082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P02LogY ^ 2) 5 q11EdgeS003G015082P02LogP5 q11EdgeS003G015082P02LogP6 q11EdgeS003G015082P02LogP5_exact hBridge19
def q11EdgeS003G015082P02LogPositive : QI := ⟨((349709303373 : Rat) / 274877906944), ((699418606747 : Rat) / 549755813888)⟩
theorem q11EdgeS003G015082P02LogPositive_exact : logPos q11EdgeS003G015082P02LogArgument q11EdgeS003G015082P02LogK = q11EdgeS003G015082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G015082P02LogArgument q11EdgeS003G015082P02LogK q11EdgeS003G015082P02LogDown q11EdgeS003G015082P02LogUp q11EdgeS003G015082P02LogY q11EdgeS003G015082P02LogH0 q11EdgeS003G015082P02LogP6 q11EdgeS003G015082P02LogPositive
    q11EdgeS003G015082P02LogDown_exact q11EdgeS003G015082P02LogUp_exact q11EdgeS003G015082P02LogY_exact q11EdgeS003G015082P02LogH0_exact q11EdgeS003G015082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P02LogDown = N3.frac (980989796751) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G015082P02LogUp = N3.frac (61311862297) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G015082P02LogY = N3.frac (-118521831025) (2080501424527) := rfl
  have hBridge7 : q11EdgeS003G015082P02LogH0 = N3.frac (1054105023764012519449963742124026992579516785989459840529766877327145530500465885483001632881577710118945016126813305887131132) (1052963724271119462131564223885861009846462548987768793392936500423709365955617200448208129014009882353629272736451183929636757) := rfl
  have hBridge8 : q11EdgeS003G015082P02LogP6 = N3.frac (7683873854596483641979916051665120323857391273608677433629359064870599219075459500950486476198051110243318167340784132480621337890625) (6576823846858816833974988269461406342198364978111131872658511004537964816339863765231402400394104348180132494261772344354475071721086380587915661121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (980989796751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 980989796750 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G015082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2080501424527 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2080501424526 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-118521831025 : Int) * 1 < (0 : Int) * 2080501424527 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118521831024 rfl
  have hBridge16 : q11EdgeS003G015082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G015082P02LogY) = N3.frac (118521831025) (2080501424527) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-118521831025) (2080501424527))
  have hInt18 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1052963724271119462131564223885861009846462548987768793392936500423709365955617200448208129014009882353629272736451183929636757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2190692528321319285729713399685322990439492106720808496553320334791181474956093542190000715298228960177181381496633691604204962672160538939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-118521831025 : Int) * (1054105023764012519449963742124026992579516785989459840529766877327145530500465885483001632881577710118945016126813305887131132 : Int) * (2190692528321319285729713399685322990439492106720808496553320334791181474956093542190000715298228960177181381496633691604204962672160538939 : Int) = (-124934457509161901306233128586400601807048417385193846650292476317209846211560201362993320042189437194124033852648066612076193748920970300 : Int) * 2080501424527 * 1052963724271119462131564223885861009846462548987768793392936500423709365955617200448208129014009882353629272736451183929636757 := rfl
  have hBridge22 : (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogH0) = N3.frac (-124934457509161901306233128586400601807048417385193846650292476317209846211560201362993320042189437194124033852648066612076193748920970300) (2190692528321319285729713399685322990439492106720808496553320334791181474956093542190000715298228960177181381496633691604204962672160538939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2190692528321319285729713399685322990439492106720808496553320334791181474956093542190000715298228960177181381496633691604204962672160538939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2190692528321319285729713399685322990439492106720808496553320334791181474956093542190000715298228960177181381496633691604204962672160538939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-124934457509161901306233128586400601807048417385193846650292476317209846211560201362993320042189437194124033852648066612076193748920970300 : Int) * (2190692528321319285729713399685322990439492106720808496553320334791181474956093542190000715298228960177181381496633691604204962672160538939 : Int) = (-249868915018323802612466257172801203614096834770387693300584952634419692423120402725986640084378874388248067705296133224152387497841940600 : Int) * 1 * 2190692528321319285729713399685322990439492106720808496553320334791181474956093542190000715298228960177181381496633691604204962672160538939 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogH0)) = N3.frac (-249868915018323802612466257172801203614096834770387693300584952634419692423120402725986640084378874388248067705296133224152387497841940600) (2190692528321319285729713399685322990439492106720808496553320334791181474956093542190000715298228960177181381496633691604204962672160538939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6576823846858816833974988269461406342198364978111131872658511004537964816339863765231402400394104348180132494261772344354475071721086380587915661121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13683091382252912517334731146502570425992490769770477034782385307551941561848492489741042587813901322601050454311219015669257772963030708437177012723973489714767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (118521831025 : Int) * (7683873854596483641979916051665120323857391273608677433629359064870599219075459500950486476198051110243318167340784132480621337890625 : Int) * (13683091382252912517334731146502570425992490769770477034782385307551941561848492489741042587813901322601050454311219015669257772963030708437177012723973489714767 : Int) = (910706798611899853773920206719138560910519004727957208762349547565645174133758567695884385023493098122572202464877090540869416296482086181640625 : Int) * 2080501424527 * 6576823846858816833974988269461406342198364978111131872658511004537964816339863765231402400394104348180132494261772344354475071721086380587915661121 := rfl
  have hBridge32 : ((-q11EdgeS003G015082P02LogY) * q11EdgeS003G015082P02LogP6) = N3.frac (910706798611899853773920206719138560910519004727957208762349547565645174133758567695884385023493098122572202464877090540869416296482086181640625) (13683091382252912517334731146502570425992490769770477034782385307551941561848492489741042587813901322601050454311219015669257772963030708437177012723973489714767) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2080501424527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-118521831025 : Int) * (-118521831025 : Int) * (4328486177458876277173729 : Int) = (14047424429518652550625 : Int) * 2080501424527 * 2080501424527 := rfl
  have hBridge37 : (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogY) = N3.frac (14047424429518652550625) (4328486177458876277173729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G015082P02LogY ^ 2) = (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogY) := pow_two q11EdgeS003G015082P02LogY
  have hBridge39 : (q11EdgeS003G015082P02LogY ^ 2) = N3.frac (14047424429518652550625) (4328486177458876277173729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4328486177458876277173729 - (14047424429518652550625 : Int) * 1) * (4328486177458876277173729 : Int) = (4314438753029357624623104 : Int) * 1 * 4328486177458876277173729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G015082P02LogY ^ 2)) = N3.frac (4314438753029357624623104) (4328486177458876277173729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13683091382252912517334731146502570425992490769770477034782385307551941561848492489741042587813901322601050454311219015669257772963030708437177012723973489714767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4328486177458876277173729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (13638685050737898255915802734671377112705691220408758484381239309855682323207767229530779693610220586042625913453295613972083384455432192384122592348748111675392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4314438753029357624623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (910706798611899853773920206719138560910519004727957208762349547565645174133758567695884385023493098122572202464877090540869416296482086181640625 : Int) * 4328486177458876277173729 * (13638685050737898255915802734671377112705691220408758484381239309855682323207767229530779693610220586042625913453295613972083384455432192384122592348748111675392 : Int) = (910706798611899853773920206719138560910519004727957208762349547565645174133758567695884385023493098122572202464877090540869416296482086181640625 : Int) * 13683091382252912517334731146502570425992490769770477034782385307551941561848492489741042587813901322601050454311219015669257772963030708437177012723973489714767 * (4314438753029357624623104 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G015082P02LogY) * q11EdgeS003G015082P02LogP6) / ((1 : Rat) - (q11EdgeS003G015082P02LogY ^ 2))) = N3.frac (910706798611899853773920206719138560910519004727957208762349547565645174133758567695884385023493098122572202464877090540869416296482086181640625) (13638685050737898255915802734671377112705691220408758484381239309855682323207767229530779693610220586042625913453295613972083384455432192384122592348748111675392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (13638685050737898255915802734671377112705691220408758484381239309855682323207767229530779693610220586042625913453295613972083384455432192384122592348748111675392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6819342525368949127957901367335688556352845610204379242190619654927841161603883614765389846805110293021312956726647806986041692227716096192061296174374055837696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (910706798611899853773920206719138560910519004727957208762349547565645174133758567695884385023493098122572202464877090540869416296482086181640625 : Int) * (6819342525368949127957901367335688556352845610204379242190619654927841161603883614765389846805110293021312956726647806986041692227716096192061296174374055837696 : Int) = (910706798611899853773920206719138560910519004727957208762349547565645174133758567695884385023493098122572202464877090540869416296482086181640625 : Int) * 1 * 13638685050737898255915802734671377112705691220408758484381239309855682323207767229530779693610220586042625913453295613972083384455432192384122592348748111675392 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G015082P02LogY) * q11EdgeS003G015082P02LogP6) / ((1 : Rat) - (q11EdgeS003G015082P02LogY ^ 2)))) = N3.frac (910706798611899853773920206719138560910519004727957208762349547565645174133758567695884385023493098122572202464877090540869416296482086181640625) (6819342525368949127957901367335688556352845610204379242190619654927841161603883614765389846805110293021312956726647806986041692227716096192061296174374055837696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G015082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G015082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G015082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G015082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((61311862297 : Int) * 1099511627776 - (980989796751 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G015082P02LogUp - q11EdgeS003G015082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (980989796751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (980989796751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (980989796751 : Int) = (1 : Int) * 1099511627776 * (980989796751 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G015082P02LogUp - q11EdgeS003G015082P02LogDown) / q11EdgeS003G015082P02LogDown) = N3.frac (1) (980989796751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2190692528321319285729713399685322990439492106720808496553320334791181474956093542190000715298228960177181381496633691604204962672160538939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6819342525368949127957901367335688556352845610204379242190619654927841161603883614765389846805110293021312956726647806986041692227716096192061296174374055837696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1575268123360227248558275215854544056517507335957211604946033140288331308330497115010805054611980477687923293003855643413775630904602418220366159416280406898507776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-249868915018323802612466257172801203614096834770387693300584952634419692423120402725986640084378874388248067705296133224152387497841940600 : Int) * 6819342525368949127957901367335688556352845610204379242190619654927841161603883614765389846805110293021312956726647806986041692227716096192061296174374055837696 - (910706798611899853773920206719138560910519004727957208762349547565645174133758567695884385023493098122572202464877090540869416296482086181640625 : Int) * 2190692528321319285729713399685322990439492106720808496553320334791181474956093542190000715298228960177181381496633691604204962672160538939) * (1575268123360227248558275215854544056517507335957211604946033140288331308330497115010805054611980477687923293003855643413775630904602418220366159416280406898507776 : Int) = (-179674021688742789857543360112553282980819021537649193323533352088369108756498475634141002541209389719954662716250274890940010530849812890956875414531981118254775 : Int) * 2190692528321319285729713399685322990439492106720808496553320334791181474956093542190000715298228960177181381496633691604204962672160538939 * 6819342525368949127957901367335688556352845610204379242190619654927841161603883614765389846805110293021312956726647806986041692227716096192061296174374055837696 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082P02LogY) * q11EdgeS003G015082P02LogP6) / ((1 : Rat) - (q11EdgeS003G015082P02LogY ^ 2))))) = N3.frac (-179674021688742789857543360112553282980819021537649193323533352088369108756498475634141002541209389719954662716250274890940010530849812890956875414531981118254775) (1575268123360227248558275215854544056517507335957211604946033140288331308330497115010805054611980477687923293003855643413775630904602418220366159416280406898507776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G015082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1575268123360227248558275215854544056517507335957211604946033140288331308330497115010805054611980477687923293003855643413775630904602418220366159416280406898507776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (751146375351060508994233711173316982516053836802106668923393793243566183247803266053583648019781340450250288488319226939094367458630761251624183376445964288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-179674021688742789857543360112553282980819021537649193323533352088369108756498475634141002541209389719954662716250274890940010530849812890956875414531981118254775 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1575268123360227248558275215854544056517507335957211604946033140288331308330497115010805054611980477687923293003855643413775630904602418220366159416280406898507776) * (751146375351060508994233711173316982516053836802106668923393793243566183247803266053583648019781340450250288488319226939094367458630761251624183376445964288000000000000000000000 : Int) = (955634734619833224600062583849515766494728522845633705787638158166185734960776508797200516343676222865517245004595569590644498895787546703568432750061595151148704710475233028317 : Int) * 1575268123360227248558275215854544056517507335957211604946033140288331308330497115010805054611980477687923293003855643413775630904602418220366159416280406898507776 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082P02LogY) * q11EdgeS003G015082P02LogP6) / ((1 : Rat) - (q11EdgeS003G015082P02LogY ^ 2))))) + ((q11EdgeS003G015082P02LogK : Rat) * L2.lo)) = N3.frac (955634734619833224600062583849515766494728522845633705787638158166185734960776508797200516343676222865517245004595569590644498895787546703568432750061595151148704710475233028317) (751146375351060508994233711173316982516053836802106668923393793243566183247803266053583648019781340450250288488319226939094367458630761251624183376445964288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2190692528321319285729713399685322990439492106720808496553320334791181474956093542190000715298228960177181381496633691604204962672160538939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6819342525368949127957901367335688556352845610204379242190619654927841161603883614765389846805110293021312956726647806986041692227716096192061296174374055837696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1575268123360227248558275215854544056517507335957211604946033140288331308330497115010805054611980477687923293003855643413775630904602418220366159416280406898507776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-249868915018323802612466257172801203614096834770387693300584952634419692423120402725986640084378874388248067705296133224152387497841940600 : Int) * 6819342525368949127957901367335688556352845610204379242190619654927841161603883614765389846805110293021312956726647806986041692227716096192061296174374055837696 + (910706798611899853773920206719138560910519004727957208762349547565645174133758567695884385023493098122572202464877090540869416296482086181640625 : Int) * 2190692528321319285729713399685322990439492106720808496553320334791181474956093542190000715298228960177181381496633691604204962672160538939) * (1575268123360227248558275215854544056517507335957211604946033140288331308330497115010805054611980477687923293003855643413775630904602418220366159416280406898507776 : Int) = (-179674021688742369111002401414820839429683517295634052663753167772138660551007500306070552744751114221368781862438942262582471757633983009286546439808165200286025 : Int) * 2190692528321319285729713399685322990439492106720808496553320334791181474956093542190000715298228960177181381496633691604204962672160538939 * 6819342525368949127957901367335688556352845610204379242190619654927841161603883614765389846805110293021312956726647806986041692227716096192061296174374055837696 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082P02LogY) * q11EdgeS003G015082P02LogP6) / ((1 : Rat) - (q11EdgeS003G015082P02LogY ^ 2))))) = N3.frac (-179674021688742369111002401414820839429683517295634052663753167772138660551007500306070552744751114221368781862438942262582471757633983009286546439808165200286025) (1575268123360227248558275215854544056517507335957211604946033140288331308330497115010805054611980477687923293003855643413775630904602418220366159416280406898507776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1575268123360227248558275215854544056517507335957211604946033140288331308330497115010805054611980477687923293003855643413775630904602418220366159416280406898507776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (980989796751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1575268123360227248558275215854544056517507335957211604946033140288331308330497115010805054611980477687923293003855643413775630904602418220366159416280406898507776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-179674021688742369111002401414820839429683517295634052663753167772138660551007500306070552744751114221368781862438942262582471757633983009286546439808165200286025 : Int) * 980989796751 + (1 : Int) * 1575268123360227248558275215854544056517507335957211604946033140288331308330497115010805054611980477687923293003855643413775630904602418220366159416280406898507776) * (1575268123360227248558275215854544056517507335957211604946033140288331308330497115010805054611980477687923293003855643413775630904602418220366159416280406898507776 : Int) = (-179674021687136574505821538249076506877644871717371091295822967999061252199751624820351092085615481275803341816242704541155162319420554087130543404603089652306249 : Int) * 1575268123360227248558275215854544056517507335957211604946033140288331308330497115010805054611980477687923293003855643413775630904602418220366159416280406898507776 * 980989796751 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082P02LogY) * q11EdgeS003G015082P02LogP6) / ((1 : Rat) - (q11EdgeS003G015082P02LogY ^ 2))))) + ((q11EdgeS003G015082P02LogUp - q11EdgeS003G015082P02LogDown) / q11EdgeS003G015082P02LogDown)) = N3.frac (-179674021687136574505821538249076506877644871717371091295822967999061252199751624820351092085615481275803341816242704541155162319420554087130543404603089652306249) (1575268123360227248558275215854544056517507335957211604946033140288331308330497115010805054611980477687923293003855643413775630904602418220366159416280406898507776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G015082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1575268123360227248558275215854544056517507335957211604946033140288331308330497115010805054611980477687923293003855643413775630904602418220366159416280406898507776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (751146375351060508994233711173316982516053836802106668923393793243566183247803266053583648019781340450250288488319226939094367458630761251624183376445964288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-179674021687136574505821538249076506877644871717371091295822967999061252199751624820351092085615481275803341816242704541155162319420554087130543404603089652306249 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1575268123360227248558275215854544056517507335957211604946033140288331308330497115010805054611980477687923293003855643413775630904602418220366159416280406898507776) * (751146375351060508994233711173316982516053836802106668923393793243566183247803266053583648019781340450250288488319226939094367458630761251624183376445964288000000000000000000000 : Int) = (955634734620599127765342143037498912494775586793305209875441712110402596574354788814274420892442789463538242533258981353435510132663543336456217360685000751882108068378027300643 : Int) * 1575268123360227248558275215854544056517507335957211604946033140288331308330497115010805054611980477687923293003855643413775630904602418220366159416280406898507776 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082P02LogY) * q11EdgeS003G015082P02LogP6) / ((1 : Rat) - (q11EdgeS003G015082P02LogY ^ 2))))) + ((q11EdgeS003G015082P02LogUp - q11EdgeS003G015082P02LogDown) / q11EdgeS003G015082P02LogDown)) + ((q11EdgeS003G015082P02LogK : Rat) * L2.hi)) = N3.frac (955634734620599127765342143037498912494775586793305209875441712110402596574354788814274420892442789463538242533258981353435510132663543336456217360685000751882108068378027300643) (751146375351060508994233711173316982516053836802106668923393793243566183247803266053583648019781340450250288488319226939094367458630761251624183376445964288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (751146375351060508994233711173316982516053836802106668923393793243566183247803266053583648019781340450250288488319226939094367458630761251624183376445964288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1398837213492 : Int) * 751146375351060508994233711173316982516053836802106668923393793243566183247803266053583648019781340450250288488319226939094367458630761251624183376445964288000000000000000000000 ≤ (955634734619833224600062583849515766494728522845633705787638158166185734960776508797200516343676222865517245004595569590644498895787546703568432750061595151148704710475233028317 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 445213645084730126360894962396847649104506432666738111155328336635319483940657840176081676207518992232286919117073587983824410573451507321711897967757298752582265497742571732992 rfl
  have hInt115 : (955634734619833224600062583849515766494728522845633705787638158166185734960776508797200516343676222865517245004595569590644498895787546703568432750061595151148704710475233028317 : Int) * 1099511627776 < ((1398837213492 : Int)+1) * 751146375351060508994233711173316982516053836802106668923393793243566183247803266053583648019781340450250288488319226939094367458630761251624183376445964288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305932730266330382633338748776469333411547404135368557768065456608246699307145425877501971812262348217963369371245638955269956885179253929912285408688665535417734502257428267007 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082P02LogY) * q11EdgeS003G015082P02LogP6) / ((1 : Rat) - (q11EdgeS003G015082P02LogY ^ 2))))) + ((q11EdgeS003G015082P02LogK : Rat) * L2.lo))) = N3.frac (1398837213492) 1099511627776 := root129_rdn_cert (1398837213492 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (751146375351060508994233711173316982516053836802106668923393793243566183247803266053583648019781340450250288488319226939094367458630761251624183376445964288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1398837213494 : Int)-1) * 751146375351060508994233711173316982516053836802106668923393793243566183247803266053583648019781340450250288488319226939094367458630761251624183376445964288000000000000000000000 < (955634734620599127765342143037498912494775586793305209875441712110402596574354788814274420892442789463538242533258981353435510132663543336456217360685000751882108068378027300643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 536186705708988506245746888188741320302312540375755067955641157683337866264116437028876441424515304750017715548844715003364218003563898843110748778370799928667909441752261459967 rfl
  have hInt119 : (955634734620599127765342143037498912494775586793305209875441712110402596574354788814274420892442789463538242533258981353435510132663543336456217360685000751882108068378027300643 : Int) * 1099511627776 ≤ (1398837213494 : Int) * 751146375351060508994233711173316982516053836802106668923393793243566183247803266053583648019781340450250288488319226939094367458630761251624183376445964288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214959669642072002748486822984575662213741296426351600967752635560228316983686829024707206595266035700232572939474511935730149455066862408513434598075164359332090558247738540032 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082P02LogY) * q11EdgeS003G015082P02LogP6) / ((1 : Rat) - (q11EdgeS003G015082P02LogY ^ 2))))) + ((q11EdgeS003G015082P02LogUp - q11EdgeS003G015082P02LogDown) / q11EdgeS003G015082P02LogDown)) + ((q11EdgeS003G015082P02LogK : Rat) * L2.hi))) = N3.frac (1398837213494) 1099511627776 := root129_rup_cert (1398837213494 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G015082P02LogPositive.lo = N3.frac (349709303373) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G015082P02LogPositive.hi = N3.frac (699418606747) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1398837213492 : Int) * 274877906944 = (349709303373 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082P02LogY) * q11EdgeS003G015082P02LogP6) / ((1 : Rat) - (q11EdgeS003G015082P02LogY ^ 2))))) + ((q11EdgeS003G015082P02LogK : Rat) * L2.lo))) = q11EdgeS003G015082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1398837213494 : Int) * 549755813888 = (699418606747 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G015082P02LogY * q11EdgeS003G015082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082P02LogY) * q11EdgeS003G015082P02LogP6) / ((1 : Rat) - (q11EdgeS003G015082P02LogY ^ 2))))) + ((q11EdgeS003G015082P02LogUp - q11EdgeS003G015082P02LogDown) / q11EdgeS003G015082P02LogDown)) + ((q11EdgeS003G015082P02LogK : Rat) * L2.hi))) = q11EdgeS003G015082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G015082P02LogValue : QI := ⟨((349709303373 : Rat) / 274877906944), ((699418606747 : Rat) / 549755813888)⟩
theorem q11EdgeS003G015082P02LogValue_exact : logI q11EdgeS003G015082P02LogArgument = q11EdgeS003G015082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G015082P02LogArgument q11EdgeS003G015082P02LogK q11EdgeS003G015082P02LogPositive q11EdgeS003G015082P02LogValue q11EdgeS003G015082P02LogK_exact q11EdgeS003G015082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P02LogArgument = N3.frac (91886524740959142058168570803525963244983161) (25747031906735761170500941393434354025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25747031906735761170500941393434354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25747031906735761170500941393434354024999999 rfl
  have hInt7 : (0 : Int) * 25747031906735761170500941393434354025000000 < (91886524740959142058168570803525963244983161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91886524740959142058168570803525963244983160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G015082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082P02LogPositive.lo = N3.frac (349709303373) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G015082P02LogPositive.hi = N3.frac (699418606747) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G015082P02LogValue.lo = N3.frac (349709303373) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G015082P02LogValue.hi = N3.frac (699418606747) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (349709303373 : Int) * 274877906944 = (349709303373 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G015082P02LogPositive.lo = q11EdgeS003G015082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (699418606747 : Int) * 549755813888 = (699418606747 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G015082P02LogPositive.hi = q11EdgeS003G015082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G015082P02AtanMagnitude : Rat := ((9483785511856968299381 : Rat) / 1394394888850000000000)
def q11EdgeS003G015082P02AtanReduced : Rat := ((1394394888850000000000 : Rat) / 9483785511856968299381)
def q11EdgeS003G015082P02AtanRatio : Rat := ((-3906205956456968299381 : Rat) / 39329536936277873197524)
def q11EdgeS003G015082P02AtanDown : Rat := ((-109203392773 : Rat) / 1099511627776)
def q11EdgeS003G015082P02AtanUp : Rat := ((-27300848193 : Rat) / 274877906944)
def q11EdgeS003G015082P02AtanIndex : Nat := 1
theorem q11EdgeS003G015082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G015082P02AtanArgument = q11EdgeS003G015082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G015082P02AtanArgument = N3.frac (9483785511856968299381) (1394394888850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt5 : (0 : Int) * 1394394888850000000000 ≤ (9483785511856968299381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9483785511856968299381 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G015082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G015082P02AtanMagnitude = N3.frac (9483785511856968299381) (1394394888850000000000) := rfl
  have hInt8 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9483785511856968299381 : Int) * 1394394888850000000000 = (9483785511856968299381 : Int) * 1394394888850000000000 := rfl
  have hBridge11 : q11EdgeS003G015082P02AtanArgument = q11EdgeS003G015082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G015082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G015082P02AtanMagnitude = q11EdgeS003G015082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G015082P02AtanMagnitude = N3.frac (9483785511856968299381) (1394394888850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt5 : (1 : Int) * 1394394888850000000000 < (9483785511856968299381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8089390623006968299380 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G015082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9483785511856968299381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9483785511856968299381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1394394888850000000000 * (9483785511856968299381 : Int) = (1394394888850000000000 : Int) * 1 * (9483785511856968299381 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G015082P02AtanMagnitude) = N3.frac (1394394888850000000000) (9483785511856968299381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G015082P02AtanReduced = N3.frac (1394394888850000000000) (9483785511856968299381) := rfl
  have hInt14 : (9483785511856968299381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9483785511856968299381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1394394888850000000000 : Int) * 9483785511856968299381 = (1394394888850000000000 : Int) * 9483785511856968299381 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G015082P02AtanMagnitude) = q11EdgeS003G015082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G015082P02AtanIndex_exact : atIdx q11EdgeS003G015082P02AtanReduced = q11EdgeS003G015082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G015082P02AtanReduced = N3.frac (1394394888850000000000) (9483785511856968299381) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (9483785511856968299381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9483785511856968299380 rfl
  have hInt12 : (1 : Int) * 9483785511856968299381 ≤ (1394394888850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1671373598943031700619 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G015082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (9483785511856968299381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9483785511856968299380 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1394394888850000000000 : Int) * 8 < (3 : Int) * 9483785511856968299381 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17296197424770904898142 rfl
  have hBridge25 : q11EdgeS003G015082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G015082P02AtanIndex]
theorem q11EdgeS003G015082P02AtanRatio_exact : (q11EdgeS003G015082P02AtanReduced - (q11EdgeS003G015082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G015082P02AtanReduced * ((q11EdgeS003G015082P02AtanIndex : Rat) / 4)) = q11EdgeS003G015082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G015082P02AtanReduced = N3.frac (1394394888850000000000) (9483785511856968299381) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G015082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G015082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G015082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G015082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9483785511856968299381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37935142047427873197524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1394394888850000000000 : Int) * 4 - (1 : Int) * 9483785511856968299381) * (37935142047427873197524 : Int) = (-3906205956456968299381 : Int) * 9483785511856968299381 * 4 := rfl
  have hBridge16 : (q11EdgeS003G015082P02AtanReduced - ((q11EdgeS003G015082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3906205956456968299381) (37935142047427873197524) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9483785511856968299381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9483785511856968299381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1394394888850000000000 : Int) * (1 : Int) * (9483785511856968299381 : Int) = (348598722212500000000 : Int) * 9483785511856968299381 * 4 := rfl
  have hBridge22 : (q11EdgeS003G015082P02AtanReduced * ((q11EdgeS003G015082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (348598722212500000000) (9483785511856968299381) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9483785511856968299381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9483785511856968299381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 9483785511856968299381 + (348598722212500000000 : Int) * 1) * (9483785511856968299381 : Int) = (9832384234069468299381 : Int) * 1 * 9483785511856968299381 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G015082P02AtanReduced * ((q11EdgeS003G015082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9832384234069468299381) (9483785511856968299381) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (37935142047427873197524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9483785511856968299381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39329536936277873197524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9832384234069468299381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3906205956456968299381 : Int) * 9483785511856968299381 * (39329536936277873197524 : Int) = (-3906205956456968299381 : Int) * 37935142047427873197524 * (9832384234069468299381 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G015082P02AtanReduced - ((q11EdgeS003G015082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082P02AtanReduced * ((q11EdgeS003G015082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3906205956456968299381) (39329536936277873197524) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G015082P02AtanRatio = N3.frac (-3906205956456968299381) (39329536936277873197524) := rfl
  have hInt35 : (39329536936277873197524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (39329536936277873197524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3906205956456968299381 : Int) * 39329536936277873197524 = (-3906205956456968299381 : Int) * 39329536936277873197524 := rfl
  have hBridge38 : ((q11EdgeS003G015082P02AtanReduced - ((q11EdgeS003G015082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082P02AtanReduced * ((q11EdgeS003G015082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G015082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G015082P02AtanDown_exact : rdn q11EdgeS003G015082P02AtanRatio = q11EdgeS003G015082P02AtanDown := by
  have hBridge1 : q11EdgeS003G015082P02AtanRatio = N3.frac (-3906205956456968299381) (39329536936277873197524) := rfl
  have hInt2 : 0 < (39329536936277873197524 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-109203392773 : Int) * 39329536936277873197524 ≤ (-3906205956456968299381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20255466907868979887396 rfl
  have hInt4 : (-3906205956456968299381 : Int) * 1099511627776 < ((-109203392773 : Int)+1) * 39329536936277873197524 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19074070028408893310127 rfl
  have hBridge5 : (rdn q11EdgeS003G015082P02AtanRatio) = N3.frac (-109203392773) 1099511627776 := root129_rdn_cert (-109203392773 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082P02AtanDown = N3.frac (-109203392773) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-109203392773 : Int) * 1099511627776 = (-109203392773 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G015082P02AtanRatio) = q11EdgeS003G015082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G015082P02AtanUp_exact : rup q11EdgeS003G015082P02AtanRatio = q11EdgeS003G015082P02AtanUp := by
  have hBridge1 : q11EdgeS003G015082P02AtanRatio = N3.frac (-3906205956456968299381) (39329536936277873197524) := rfl
  have hInt2 : 0 < (39329536936277873197524 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-109203392772 : Int)-1) * 39329536936277873197524 < (-3906205956456968299381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20255466907868979887395 rfl
  have hInt4 : (-3906205956456968299381 : Int) * 1099511627776 ≤ (-109203392772 : Int) * 39329536936277873197524 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19074070028408893310128 rfl
  have hBridge5 : (rup q11EdgeS003G015082P02AtanRatio) = N3.frac (-109203392772) 1099511627776 := root129_rup_cert (-109203392772 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082P02AtanUp = N3.frac (-27300848193) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-109203392772 : Int) * 274877906944 = (-27300848193 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G015082P02AtanRatio) = q11EdgeS003G015082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G015082P02AtanH0 : Rat := ((8918248050849446693193552212628731333252294679453026836174610966412510144117615877788877294319652208478074484609904245105053 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G015082P02AtanH1 : Rat := ((2452565392965693719243577364514335751356366703540879060124722446966320252604838937924144756392739803 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G015082P02AtanH2 : Rat := ((1215863336467439615740291877188702921075788899534431508829156649531820690413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G015082P02AtanH3 : Rat := ((143587520246271481670301647212877576933926134875599 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G015082P02AtanH4 : Rat := ((13190855586822713944102175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G015082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082P02AtanP1 : Rat := ((11925380993134108629529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G015082P02AtanP2 : Rat := ((142214711831404259052182815409108146570761841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G015082P02AtanP3 : Rat := ((1695964621418272791502720428926067740066901665191842244517959002889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G015082P02AtanP4 : Rat := ((20225024261289354541783667995254434622822799660362235586521012706488783483882651141709281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G015082P02AtanP5 : Rat := ((241191119911256284611697469572545248332010450179657153446351998003287792845414895646423521573569871845449958649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G015082P02AtanP6 : Rat := ((2876295997102425353805998673536590058657753596748003747620510714859753721984384054075611355608120007891716191466738014505767110346321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G015082P02AtanH6_exact : hsum (-q11EdgeS003G015082P02AtanDown ^ 2) 6 0 = q11EdgeS003G015082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G015082P02AtanDown = N3.frac (-109203392773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-109203392773 : Int) * (-109203392773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11925380993134108629529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanDown) = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P02AtanDown ^ 2) = (q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanDown) := pow_two q11EdgeS003G015082P02AtanDown
  have hBridge8 : (q11EdgeS003G015082P02AtanDown ^ 2) = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P02AtanDown ^ 2)) = N3.frac (-11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G015082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G015082P02AtanH5_exact : hsum (-q11EdgeS003G015082P02AtanDown ^ 2) 5 1 = q11EdgeS003G015082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G015082P02AtanDown = N3.frac (-109203392773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-109203392773 : Int) * (-109203392773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11925380993134108629529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanDown) = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P02AtanDown ^ 2) = (q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanDown) := pow_two q11EdgeS003G015082P02AtanDown
  have hBridge8 : (q11EdgeS003G015082P02AtanDown ^ 2) = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P02AtanDown ^ 2)) = N3.frac (-11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11925380993134108629529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P02AtanDown ^ 2)) * q11EdgeS003G015082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082P02AtanDown ^ 2)) * q11EdgeS003G015082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082P02AtanDown ^ 2)) * q11EdgeS003G015082P02AtanH6)) = q11EdgeS003G015082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P02AtanDown ^ 2) 5 0 q11EdgeS003G015082P02AtanH6 q11EdgeS003G015082P02AtanH5 q11EdgeS003G015082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_02c045230dcb98fd : q11EdgeS003G015082P02AtanH4 = N3.frac (13190855586822713944102175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G015082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P02AtanH4_exact : hsum (-q11EdgeS003G015082P02AtanDown ^ 2) 4 2 = q11EdgeS003G015082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G015082P02AtanDown = N3.frac (-109203392773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-109203392773 : Int) * (-109203392773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11925380993134108629529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanDown) = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P02AtanDown ^ 2) = (q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanDown) := pow_two q11EdgeS003G015082P02AtanDown
  have hBridge8 : (q11EdgeS003G015082P02AtanDown ^ 2) = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P02AtanDown ^ 2)) = N3.frac (-11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P02AtanH4 = N3.frac (13190855586822713944102175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_02c045230dcb98fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11925380993134108629529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11925380993134108629529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P02AtanDown ^ 2)) * q11EdgeS003G015082P02AtanH5) = N3.frac (-11925380993134108629529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11925380993134108629529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13190855586822713944102175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082P02AtanDown ^ 2)) * q11EdgeS003G015082P02AtanH5)) = N3.frac (13190855586822713944102175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13190855586822713944102175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13190855586822713944102175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082P02AtanDown ^ 2)) * q11EdgeS003G015082P02AtanH5)) = q11EdgeS003G015082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P02AtanDown ^ 2) 4 1 q11EdgeS003G015082P02AtanH5 q11EdgeS003G015082P02AtanH4 q11EdgeS003G015082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_910d3bb3cc199f38 : q11EdgeS003G015082P02AtanH3 = N3.frac (143587520246271481670301647212877576933926134875599) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G015082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P02AtanH3_exact : hsum (-q11EdgeS003G015082P02AtanDown ^ 2) 3 3 = q11EdgeS003G015082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G015082P02AtanDown = N3.frac (-109203392773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-109203392773 : Int) * (-109203392773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11925380993134108629529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanDown) = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P02AtanDown ^ 2) = (q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanDown) := pow_two q11EdgeS003G015082P02AtanDown
  have hBridge8 : (q11EdgeS003G015082P02AtanDown ^ 2) = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P02AtanDown ^ 2)) = N3.frac (-11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P02AtanH3 = N3.frac (143587520246271481670301647212877576933926134875599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_910d3bb3cc199f38
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P02AtanH4 = N3.frac (13190855586822713944102175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_02c045230dcb98fd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11925380993134108629529 : Int) * (13190855586822713944102175 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-157305978498272461694735889433491716001598125575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P02AtanDown ^ 2)) * q11EdgeS003G015082P02AtanH4) = N3.frac (-157305978498272461694735889433491716001598125575) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-157305978498272461694735889433491716001598125575 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143587520246271481670301647212877576933926134875599 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082P02AtanDown ^ 2)) * q11EdgeS003G015082P02AtanH4)) = N3.frac (143587520246271481670301647212877576933926134875599) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143587520246271481670301647212877576933926134875599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143587520246271481670301647212877576933926134875599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082P02AtanDown ^ 2)) * q11EdgeS003G015082P02AtanH4)) = q11EdgeS003G015082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P02AtanDown ^ 2) 3 2 q11EdgeS003G015082P02AtanH4 q11EdgeS003G015082P02AtanH3 q11EdgeS003G015082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7a29ff28aee01cca : q11EdgeS003G015082P02AtanH2 = N3.frac (1215863336467439615740291877188702921075788899534431508829156649531820690413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G015082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P02AtanH2_exact : hsum (-q11EdgeS003G015082P02AtanDown ^ 2) 2 4 = q11EdgeS003G015082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G015082P02AtanDown = N3.frac (-109203392773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-109203392773 : Int) * (-109203392773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11925380993134108629529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanDown) = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P02AtanDown ^ 2) = (q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanDown) := pow_two q11EdgeS003G015082P02AtanDown
  have hBridge8 : (q11EdgeS003G015082P02AtanDown ^ 2) = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P02AtanDown ^ 2)) = N3.frac (-11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P02AtanH2 = N3.frac (1215863336467439615740291877188702921075788899534431508829156649531820690413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7a29ff28aee01cca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P02AtanH3 = N3.frac (143587520246271481670301647212877576933926134875599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_910d3bb3cc199f38
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11925380993134108629529 : Int) * (143587520246271481670301647212877576933926134875599 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1712335884796144932186658165227922078531488200074485829823289592792962871 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P02AtanDown ^ 2)) * q11EdgeS003G015082P02AtanH3) = N3.frac (-1712335884796144932186658165227922078531488200074485829823289592792962871) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1712335884796144932186658165227922078531488200074485829823289592792962871 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215863336467439615740291877188702921075788899534431508829156649531820690413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082P02AtanDown ^ 2)) * q11EdgeS003G015082P02AtanH3)) = N3.frac (1215863336467439615740291877188702921075788899534431508829156649531820690413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215863336467439615740291877188702921075788899534431508829156649531820690413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215863336467439615740291877188702921075788899534431508829156649531820690413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082P02AtanDown ^ 2)) * q11EdgeS003G015082P02AtanH3)) = q11EdgeS003G015082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P02AtanDown ^ 2) 2 3 q11EdgeS003G015082P02AtanH3 q11EdgeS003G015082P02AtanH2 q11EdgeS003G015082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2f9a063ad4b4fe00 : q11EdgeS003G015082P02AtanH1 = N3.frac (2452565392965693719243577364514335751356366703540879060124722446966320252604838937924144756392739803) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G015082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P02AtanH1_exact : hsum (-q11EdgeS003G015082P02AtanDown ^ 2) 1 5 = q11EdgeS003G015082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G015082P02AtanDown = N3.frac (-109203392773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-109203392773 : Int) * (-109203392773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11925380993134108629529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanDown) = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P02AtanDown ^ 2) = (q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanDown) := pow_two q11EdgeS003G015082P02AtanDown
  have hBridge8 : (q11EdgeS003G015082P02AtanDown ^ 2) = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P02AtanDown ^ 2)) = N3.frac (-11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P02AtanH1 = N3.frac (2452565392965693719243577364514335751356366703540879060124722446966320252604838937924144756392739803) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f9a063ad4b4fe00
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P02AtanH2 = N3.frac (1215863336467439615740291877188702921075788899534431508829156649531820690413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7a29ff28aee01cca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11925380993134108629529 : Int) * (1215863336467439615740291877188702921075788899534431508829156649531820690413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-14499633522957425922672706111496941009757019781054889164110610068343530671800897352376454019005477 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P02AtanDown ^ 2)) * q11EdgeS003G015082P02AtanH2) = N3.frac (-14499633522957425922672706111496941009757019781054889164110610068343530671800897352376454019005477) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-14499633522957425922672706111496941009757019781054889164110610068343530671800897352376454019005477 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2452565392965693719243577364514335751356366703540879060124722446966320252604838937924144756392739803 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082P02AtanDown ^ 2)) * q11EdgeS003G015082P02AtanH2)) = N3.frac (2452565392965693719243577364514335751356366703540879060124722446966320252604838937924144756392739803) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2452565392965693719243577364514335751356366703540879060124722446966320252604838937924144756392739803 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2452565392965693719243577364514335751356366703540879060124722446966320252604838937924144756392739803 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082P02AtanDown ^ 2)) * q11EdgeS003G015082P02AtanH2)) = q11EdgeS003G015082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P02AtanDown ^ 2) 1 4 q11EdgeS003G015082P02AtanH2 q11EdgeS003G015082P02AtanH1 q11EdgeS003G015082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3caf03bb0bdee312 : q11EdgeS003G015082P02AtanH0 = N3.frac (8918248050849446693193552212628731333252294679453026836174610966412510144117615877788877294319652208478074484609904245105053) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G015082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P02AtanH0_exact : hsum (-q11EdgeS003G015082P02AtanDown ^ 2) 0 6 = q11EdgeS003G015082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G015082P02AtanDown = N3.frac (-109203392773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-109203392773 : Int) * (-109203392773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11925380993134108629529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanDown) = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P02AtanDown ^ 2) = (q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanDown) := pow_two q11EdgeS003G015082P02AtanDown
  have hBridge8 : (q11EdgeS003G015082P02AtanDown ^ 2) = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P02AtanDown ^ 2)) = N3.frac (-11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P02AtanH0 = N3.frac (8918248050849446693193552212628731333252294679453026836174610966412510144117615877788877294319652208478074484609904245105053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3caf03bb0bdee312
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P02AtanH1 = N3.frac (2452565392965693719243577364514335751356366703540879060124722446966320252604838937924144756392739803) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f9a063ad4b4fe00
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11925380993134108629529 : Int) * (2452565392965693719243577364514335751356366703540879060124722446966320252604838937924144756392739803 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-29247776721691569964207718361704811300135892700232635783623704000833866170738861602843854796025377447330006275665819442787 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P02AtanDown ^ 2)) * q11EdgeS003G015082P02AtanH1) = N3.frac (-29247776721691569964207718361704811300135892700232635783623704000833866170738861602843854796025377447330006275665819442787) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-29247776721691569964207718361704811300135892700232635783623704000833866170738861602843854796025377447330006275665819442787 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8918248050849446693193552212628731333252294679453026836174610966412510144117615877788877294319652208478074484609904245105053 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082P02AtanDown ^ 2)) * q11EdgeS003G015082P02AtanH1)) = N3.frac (8918248050849446693193552212628731333252294679453026836174610966412510144117615877788877294319652208478074484609904245105053) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8918248050849446693193552212628731333252294679453026836174610966412510144117615877788877294319652208478074484609904245105053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8918248050849446693193552212628731333252294679453026836174610966412510144117615877788877294319652208478074484609904245105053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082P02AtanDown ^ 2)) * q11EdgeS003G015082P02AtanH1)) = q11EdgeS003G015082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P02AtanDown ^ 2) 0 5 q11EdgeS003G015082P02AtanH1 q11EdgeS003G015082P02AtanH0 q11EdgeS003G015082P02AtanH1_exact hBridge33
theorem q11EdgeS003G015082P02AtanP0_exact : (q11EdgeS003G015082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G015082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G015082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ed6ca01e77593118 : q11EdgeS003G015082P02AtanP1 = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G015082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P02AtanP1_exact : (q11EdgeS003G015082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G015082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G015082P02AtanP1 = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ed6ca01e77593118
  have hBridge2 : q11EdgeS003G015082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082P02AtanDown = N3.frac (-109203392773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-109203392773 : Int) * (-109203392773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11925380993134108629529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanDown) = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P02AtanDown ^ 2) = (q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanDown) := pow_two q11EdgeS003G015082P02AtanDown
  have hBridge10 : (q11EdgeS003G015082P02AtanDown ^ 2) = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11925380993134108629529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11925380993134108629529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P02AtanP0 * (q11EdgeS003G015082P02AtanDown ^ 2)) = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11925380993134108629529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11925380993134108629529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P02AtanP0 * (q11EdgeS003G015082P02AtanDown ^ 2)) = q11EdgeS003G015082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P02AtanDown ^ 2) 0 q11EdgeS003G015082P02AtanP0 q11EdgeS003G015082P02AtanP1 q11EdgeS003G015082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6aafd2f968b719d7 : q11EdgeS003G015082P02AtanP2 = N3.frac (142214711831404259052182815409108146570761841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G015082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P02AtanP2_exact : (q11EdgeS003G015082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G015082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G015082P02AtanP2 = N3.frac (142214711831404259052182815409108146570761841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6aafd2f968b719d7
  have hBridge2 : q11EdgeS003G015082P02AtanP1 = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ed6ca01e77593118
  have hBridge3 : q11EdgeS003G015082P02AtanDown = N3.frac (-109203392773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-109203392773 : Int) * (-109203392773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11925380993134108629529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanDown) = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P02AtanDown ^ 2) = (q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanDown) := pow_two q11EdgeS003G015082P02AtanDown
  have hBridge10 : (q11EdgeS003G015082P02AtanDown ^ 2) = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11925380993134108629529 : Int) * (11925380993134108629529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (142214711831404259052182815409108146570761841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P02AtanP1 * (q11EdgeS003G015082P02AtanDown ^ 2)) = N3.frac (142214711831404259052182815409108146570761841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142214711831404259052182815409108146570761841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (142214711831404259052182815409108146570761841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P02AtanP1 * (q11EdgeS003G015082P02AtanDown ^ 2)) = q11EdgeS003G015082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P02AtanDown ^ 2) 1 q11EdgeS003G015082P02AtanP1 q11EdgeS003G015082P02AtanP2 q11EdgeS003G015082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_06479fde6565d04a : q11EdgeS003G015082P02AtanP3 = N3.frac (1695964621418272791502720428926067740066901665191842244517959002889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G015082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P02AtanP3_exact : (q11EdgeS003G015082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G015082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G015082P02AtanP3 = N3.frac (1695964621418272791502720428926067740066901665191842244517959002889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_06479fde6565d04a
  have hBridge2 : q11EdgeS003G015082P02AtanP2 = N3.frac (142214711831404259052182815409108146570761841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6aafd2f968b719d7
  have hBridge3 : q11EdgeS003G015082P02AtanDown = N3.frac (-109203392773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-109203392773 : Int) * (-109203392773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11925380993134108629529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanDown) = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P02AtanDown ^ 2) = (q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanDown) := pow_two q11EdgeS003G015082P02AtanDown
  have hBridge10 : (q11EdgeS003G015082P02AtanDown ^ 2) = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142214711831404259052182815409108146570761841 : Int) * (11925380993134108629529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1695964621418272791502720428926067740066901665191842244517959002889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P02AtanP2 * (q11EdgeS003G015082P02AtanDown ^ 2)) = N3.frac (1695964621418272791502720428926067740066901665191842244517959002889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1695964621418272791502720428926067740066901665191842244517959002889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1695964621418272791502720428926067740066901665191842244517959002889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P02AtanP2 * (q11EdgeS003G015082P02AtanDown ^ 2)) = q11EdgeS003G015082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P02AtanDown ^ 2) 2 q11EdgeS003G015082P02AtanP2 q11EdgeS003G015082P02AtanP3 q11EdgeS003G015082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_504ed690382b3a31 : q11EdgeS003G015082P02AtanP4 = N3.frac (20225024261289354541783667995254434622822799660362235586521012706488783483882651141709281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G015082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P02AtanP4_exact : (q11EdgeS003G015082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G015082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G015082P02AtanP4 = N3.frac (20225024261289354541783667995254434622822799660362235586521012706488783483882651141709281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_504ed690382b3a31
  have hBridge2 : q11EdgeS003G015082P02AtanP3 = N3.frac (1695964621418272791502720428926067740066901665191842244517959002889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_06479fde6565d04a
  have hBridge3 : q11EdgeS003G015082P02AtanDown = N3.frac (-109203392773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-109203392773 : Int) * (-109203392773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11925380993134108629529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanDown) = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P02AtanDown ^ 2) = (q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanDown) := pow_two q11EdgeS003G015082P02AtanDown
  have hBridge10 : (q11EdgeS003G015082P02AtanDown ^ 2) = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1695964621418272791502720428926067740066901665191842244517959002889 : Int) * (11925380993134108629529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (20225024261289354541783667995254434622822799660362235586521012706488783483882651141709281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P02AtanP3 * (q11EdgeS003G015082P02AtanDown ^ 2)) = N3.frac (20225024261289354541783667995254434622822799660362235586521012706488783483882651141709281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20225024261289354541783667995254434622822799660362235586521012706488783483882651141709281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (20225024261289354541783667995254434622822799660362235586521012706488783483882651141709281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P02AtanP3 * (q11EdgeS003G015082P02AtanDown ^ 2)) = q11EdgeS003G015082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P02AtanDown ^ 2) 3 q11EdgeS003G015082P02AtanP3 q11EdgeS003G015082P02AtanP4 q11EdgeS003G015082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c4746395290923c3 : q11EdgeS003G015082P02AtanP5 = N3.frac (241191119911256284611697469572545248332010450179657153446351998003287792845414895646423521573569871845449958649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G015082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P02AtanP5_exact : (q11EdgeS003G015082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G015082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G015082P02AtanP5 = N3.frac (241191119911256284611697469572545248332010450179657153446351998003287792845414895646423521573569871845449958649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c4746395290923c3
  have hBridge2 : q11EdgeS003G015082P02AtanP4 = N3.frac (20225024261289354541783667995254434622822799660362235586521012706488783483882651141709281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_504ed690382b3a31
  have hBridge3 : q11EdgeS003G015082P02AtanDown = N3.frac (-109203392773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-109203392773 : Int) * (-109203392773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11925380993134108629529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanDown) = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P02AtanDown ^ 2) = (q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanDown) := pow_two q11EdgeS003G015082P02AtanDown
  have hBridge10 : (q11EdgeS003G015082P02AtanDown ^ 2) = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20225024261289354541783667995254434622822799660362235586521012706488783483882651141709281 : Int) * (11925380993134108629529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (241191119911256284611697469572545248332010450179657153446351998003287792845414895646423521573569871845449958649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P02AtanP4 * (q11EdgeS003G015082P02AtanDown ^ 2)) = N3.frac (241191119911256284611697469572545248332010450179657153446351998003287792845414895646423521573569871845449958649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (241191119911256284611697469572545248332010450179657153446351998003287792845414895646423521573569871845449958649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (241191119911256284611697469572545248332010450179657153446351998003287792845414895646423521573569871845449958649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P02AtanP4 * (q11EdgeS003G015082P02AtanDown ^ 2)) = q11EdgeS003G015082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P02AtanDown ^ 2) 4 q11EdgeS003G015082P02AtanP4 q11EdgeS003G015082P02AtanP5 q11EdgeS003G015082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d8b4be2138a372f0 : q11EdgeS003G015082P02AtanP6 = N3.frac (2876295997102425353805998673536590058657753596748003747620510714859753721984384054075611355608120007891716191466738014505767110346321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G015082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P02AtanP6_exact : (q11EdgeS003G015082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G015082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G015082P02AtanP6 = N3.frac (2876295997102425353805998673536590058657753596748003747620510714859753721984384054075611355608120007891716191466738014505767110346321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d8b4be2138a372f0
  have hBridge2 : q11EdgeS003G015082P02AtanP5 = N3.frac (241191119911256284611697469572545248332010450179657153446351998003287792845414895646423521573569871845449958649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c4746395290923c3
  have hBridge3 : q11EdgeS003G015082P02AtanDown = N3.frac (-109203392773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-109203392773 : Int) * (-109203392773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11925380993134108629529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanDown) = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P02AtanDown ^ 2) = (q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanDown) := pow_two q11EdgeS003G015082P02AtanDown
  have hBridge10 : (q11EdgeS003G015082P02AtanDown ^ 2) = N3.frac (11925380993134108629529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (241191119911256284611697469572545248332010450179657153446351998003287792845414895646423521573569871845449958649 : Int) * (11925380993134108629529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2876295997102425353805998673536590058657753596748003747620510714859753721984384054075611355608120007891716191466738014505767110346321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P02AtanP5 * (q11EdgeS003G015082P02AtanDown ^ 2)) = N3.frac (2876295997102425353805998673536590058657753596748003747620510714859753721984384054075611355608120007891716191466738014505767110346321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2876295997102425353805998673536590058657753596748003747620510714859753721984384054075611355608120007891716191466738014505767110346321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2876295997102425353805998673536590058657753596748003747620510714859753721984384054075611355608120007891716191466738014505767110346321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P02AtanP5 * (q11EdgeS003G015082P02AtanDown ^ 2)) = q11EdgeS003G015082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P02AtanDown ^ 2) 5 q11EdgeS003G015082P02AtanP5 q11EdgeS003G015082P02AtanP6 q11EdgeS003G015082P02AtanP5_exact hBridge19
def q11EdgeS003G015082P02AtanSeries : QI := ⟨((-15305893404096996746119349586723198904798630738594730269986644160424335831780173882277603911159074545244399224304422981493237360421268688127026911826695510857917 : Rat) / (45045 * 2 ^ 520)), ((-15305893403954200860789550038747664309134920710963307226508112381772212411865331417377816037096525556217839681000483439106508783066766511303985406362239200618307 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G015082P02AtanShifted : QI := ⟨((2152523703498586558685325219552260589855141946187091711517014618132996627415815107940734640895922656291325468508134444756128889986158873006163061262970206890274309320844690899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2152523703512204635547567380213587752623989387777023619261463612936146672055499410406059106338455806572699469278468189073725410381545705441134266536970712953749669915057535533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G015082P02AtanPositive : QI := ⟨((21008849274948292294425401247651810704305443426154902938626318713736470482129202242202546841361431544913977356719384905336503805078186389965969505441644231189735249817088476627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21008849274961910371361368348279478722341662932691634448276567029021625453490023974505816480233488977857709808144128826033531170816836194100245806376199441018254202173933042221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G015082P02AtanValue : QI := ⟨((1566598363765 : Rat) / 1099511627776), ((1566598363767 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5a668ba5c14eaf39 : q11EdgeS003G015082P02AtanSeries.lo = N3.frac (-15305893404096996746119349586723198904798630738594730269986644160424335831780173882277603911159074545244399224304422981493237360421268688127026911826695510857917) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b2fca98278769dd8 : q11EdgeS003G015082P02AtanSeries.hi = N3.frac (-15305893403954200860789550038747664309134920710963307226508112381772212411865331417377816037096525556217839681000483439106508783066766511303985406362239200618307) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P02AtanSeries_exact : atser q11EdgeS003G015082P02AtanRatio = q11EdgeS003G015082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G015082P02AtanRatio q11EdgeS003G015082P02AtanDown q11EdgeS003G015082P02AtanUp q11EdgeS003G015082P02AtanH0 q11EdgeS003G015082P02AtanP6 q11EdgeS003G015082P02AtanSeries
    q11EdgeS003G015082P02AtanDown_exact q11EdgeS003G015082P02AtanUp_exact q11EdgeS003G015082P02AtanH0_exact q11EdgeS003G015082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P02AtanDown = N3.frac (-109203392773) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G015082P02AtanUp = N3.frac (-27300848193) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G015082P02AtanH0 = N3.frac (8918248050849446693193552212628731333252294679453026836174610966412510144117615877788877294319652208478074484609904245105053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3caf03bb0bdee312
  have hBridge7 : q11EdgeS003G015082P02AtanP6 = N3.frac (2876295997102425353805998673536590058657753596748003747620510714859753721984384054075611355608120007891716191466738014505767110346321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d8b4be2138a372f0
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-109203392773 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109203392772 rfl
  have hBridge11 : q11EdgeS003G015082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-109203392773 : Int) * (8918248050849446693193552212628731333252294679453026836174610966412510144117615877788877294319652208478074484609904245105053 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-973902944743953803526541507986778558609842291383847022394485566175618456008922842210519933942290501935188048501604916964127165405981969 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanH0) = N3.frac (-973902944743953803526541507986778558609842291383847022394485566175618456008922842210519933942290501935188048501604916964127165405981969) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G015082P02AtanDown) = N3.frac (109203392773) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-109203392773) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (109203392773 : Int) * (2876295997102425353805998673536590058657753596748003747620510714859753721984384054075611355608120007891716191466738014505767110346321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (314101281502983825822589963589733245162689775207525708755078595745684693311909336829697058306572505489918942909785862363163457224814524218538133 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G015082P02AtanDown) * q11EdgeS003G015082P02AtanP6) = N3.frac (314101281502983825822589963589733245162689775207525708755078595745684693311909336829697058306572505489918942909785862363163457224814524218538133) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (314101281502983825822589963589733245162689775207525708755078595745684693311909336829697058306572505489918942909785862363163457224814524218538133 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (314101281502983825822589963589733245162689775207525708755078595745684693311909336829697058306572505489918942909785862363163457224814524218538133 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G015082P02AtanDown) * q11EdgeS003G015082P02AtanP6) / (13 : Rat)) = N3.frac (314101281502983825822589963589733245162689775207525708755078595745684693311909336829697058306572505489918942909785862363163457224814524218538133) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-973902944743953803526541507986778558609842291383847022394485566175618456008922842210519933942290501935188048501604916964127165405981969 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (314101281502983825822589963589733245162689775207525708755078595745684693311909336829697058306572505489918942909785862363163457224814524218538133 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-15305893404096996746119349586723198904798630738594730269986644160424335831780173882277603911159074545244399224304422981493237360421268688127026911826695510857917 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanH0) - (((-q11EdgeS003G015082P02AtanDown) * q11EdgeS003G015082P02AtanP6) / (13 : Rat))) = N3.frac (-15305893404096996746119349586723198904798630738594730269986644160424335831780173882277603911159074545244399224304422981493237360421268688127026911826695510857917) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-973902944743953803526541507986778558609842291383847022394485566175618456008922842210519933942290501935188048501604916964127165405981969 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (314101281502983825822589963589733245162689775207525708755078595745684693311909336829697058306572505489918942909785862363163457224814524218538133 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-15305893404094820024238533908810248356350953887205752829844456007262663137111656287352952379454844744630334676841377843218872544395091965368458947173861041596227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanH0) + (((-q11EdgeS003G015082P02AtanDown) * q11EdgeS003G015082P02AtanP6) / (13 : Rat))) = N3.frac (-15305893404094820024238533908810248356350953887205752829844456007262663137111656287352952379454844744630334676841377843218872544395091965368458947173861041596227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-27300848193 : Int) * 1099511627776 - (-109203392773 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G015082P02AtanUp - q11EdgeS003G015082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-15305893404094820024238533908810248356350953887205752829844456007262663137111656287352952379454844744630334676841377843218872544395091965368458947173861041596227 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-15305893403954200860789550038747664309134920710963307226508112381772212411865331417377816037096525556217839681000483439106508783066766511303985406362239200618307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanH0) + (((-q11EdgeS003G015082P02AtanDown) * q11EdgeS003G015082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G015082P02AtanUp - q11EdgeS003G015082P02AtanDown)) = N3.frac (-15305893403954200860789550038747664309134920710963307226508112381772212411865331417377816037096525556217839681000483439106508783066766511303985406362239200618307) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G015082P02AtanSeries.lo = N3.frac (-15305893404096996746119349586723198904798630738594730269986644160424335831780173882277603911159074545244399224304422981493237360421268688127026911826695510857917) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a668ba5c14eaf39
  have hBridge53 : q11EdgeS003G015082P02AtanSeries.hi = N3.frac (-15305893403954200860789550038747664309134920710963307226508112381772212411865331417377816037096525556217839681000483439106508783066766511303985406362239200618307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2fca98278769dd8
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-15305893404096996746119349586723198904798630738594730269986644160424335831780173882277603911159074545244399224304422981493237360421268688127026911826695510857917 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-15305893404096996746119349586723198904798630738594730269986644160424335831780173882277603911159074545244399224304422981493237360421268688127026911826695510857917 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanH0) - (((-q11EdgeS003G015082P02AtanDown) * q11EdgeS003G015082P02AtanP6) / (13 : Rat))) = q11EdgeS003G015082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-15305893403954200860789550038747664309134920710963307226508112381772212411865331417377816037096525556217839681000483439106508783066766511303985406362239200618307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-15305893403954200860789550038747664309134920710963307226508112381772212411865331417377816037096525556217839681000483439106508783066766511303985406362239200618307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G015082P02AtanDown * q11EdgeS003G015082P02AtanH0) + (((-q11EdgeS003G015082P02AtanDown) * q11EdgeS003G015082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G015082P02AtanUp - q11EdgeS003G015082P02AtanDown)) = q11EdgeS003G015082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2a916b641350561f : q11EdgeS003G015082P02AtanShifted.lo = N3.frac (2152523703498586558685325219552260589855141946187091711517014618132996627415815107940734640895922656291325468508134444756128889986158873006163061262970206890274309320844690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_361736561ec09d38 : q11EdgeS003G015082P02AtanShifted.hi = N3.frac (2152523703512204635547567380213587752623989387777023619261463612936146672055499410406059106338455806572699469278468189073725410381545705441134266536970712953749669915057535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P02AtanShifted_exact : atanS q11EdgeS003G015082P02AtanReduced = q11EdgeS003G015082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G015082P02AtanReduced q11EdgeS003G015082P02AtanRatio q11EdgeS003G015082P02AtanIndex q11EdgeS003G015082P02AtanSeries q11EdgeS003G015082P02AtanShifted
    q11EdgeS003G015082P02AtanIndex_exact q11EdgeS003G015082P02AtanRatio_exact q11EdgeS003G015082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G015082P02AtanSeries.lo = N3.frac (-15305893404096996746119349586723198904798630738594730269986644160424335831780173882277603911159074545244399224304422981493237360421268688127026911826695510857917) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a668ba5c14eaf39
  have hBridge9 : q11EdgeS003G015082P02AtanSeries.hi = N3.frac (-15305893403954200860789550038747664309134920710963307226508112381772212411865331417377816037096525556217839681000483439106508783066766511303985406362239200618307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2fca98278769dd8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-15305893404096996746119349586723198904798630738594730269986644160424335831780173882277603911159074545244399224304422981493237360421268688127026911826695510857917 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2152523703498586558685325219552260589855141946187091711517014618132996627415815107940734640895922656291325468508134444756128889986158873006163061262970206890274309320844690899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G015082P02AtanSeries.lo) = N3.frac (2152523703498586558685325219552260589855141946187091711517014618132996627415815107940734640895922656291325468508134444756128889986158873006163061262970206890274309320844690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-15305893403954200860789550038747664309134920710963307226508112381772212411865331417377816037096525556217839681000483439106508783066766511303985406362239200618307 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2152523703512204635547567380213587752623989387777023619261463612936146672055499410406059106338455806572699469278468189073725410381545705441134266536970712953749669915057535533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G015082P02AtanSeries.hi) = N3.frac (2152523703512204635547567380213587752623989387777023619261463612936146672055499410406059106338455806572699469278468189073725410381545705441134266536970712953749669915057535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G015082P02AtanShifted.lo = N3.frac (2152523703498586558685325219552260589855141946187091711517014618132996627415815107940734640895922656291325468508134444756128889986158873006163061262970206890274309320844690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a916b641350561f
  have hBridge21 : q11EdgeS003G015082P02AtanShifted.hi = N3.frac (2152523703512204635547567380213587752623989387777023619261463612936146672055499410406059106338455806572699469278468189073725410381545705441134266536970712953749669915057535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_361736561ec09d38
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2152523703498586558685325219552260589855141946187091711517014618132996627415815107940734640895922656291325468508134444756128889986158873006163061262970206890274309320844690899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2152523703498586558685325219552260589855141946187091711517014618132996627415815107940734640895922656291325468508134444756128889986158873006163061262970206890274309320844690899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G015082P02AtanSeries.lo) = q11EdgeS003G015082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2152523703512204635547567380213587752623989387777023619261463612936146672055499410406059106338455806572699469278468189073725410381545705441134266536970712953749669915057535533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2152523703512204635547567380213587752623989387777023619261463612936146672055499410406059106338455806572699469278468189073725410381545705441134266536970712953749669915057535533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G015082P02AtanSeries.hi) = q11EdgeS003G015082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G015082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_af3c0e83cbf6ed54 : q11EdgeS003G015082P02AtanPositive.lo = N3.frac (21008849274948292294425401247651810704305443426154902938626318713736470482129202242202546841361431544913977356719384905336503805078186389965969505441644231189735249817088476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9bf2dafe7017b03e : q11EdgeS003G015082P02AtanPositive.hi = N3.frac (21008849274961910371361368348279478722341662932691634448276567029021625453490023974505816480233488977857709808144128826033531170816836194100245806376199441018254202173933042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P02AtanPositive_exact : atanP q11EdgeS003G015082P02AtanMagnitude = q11EdgeS003G015082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G015082P02AtanMagnitude q11EdgeS003G015082P02AtanReduced q11EdgeS003G015082P02AtanShifted q11EdgeS003G015082P02AtanPositive
    q11EdgeS003G015082P02AtanReduced_exact q11EdgeS003G015082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P02AtanMagnitude = N3.frac (9483785511856968299381) (1394394888850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt7 : (1 : Int) * 1394394888850000000000 < (9483785511856968299381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8089390623006968299380 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G015082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G015082P02AtanShifted.lo = N3.frac (2152523703498586558685325219552260589855141946187091711517014618132996627415815107940734640895922656291325468508134444756128889986158873006163061262970206890274309320844690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a916b641350561f
  have hBridge24 : q11EdgeS003G015082P02AtanShifted.hi = N3.frac (2152523703512204635547567380213587752623989387777023619261463612936146672055499410406059106338455806572699469278468189073725410381545705441134266536970712953749669915057535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_361736561ec09d38
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2152523703512204635547567380213587752623989387777023619261463612936146672055499410406059106338455806572699469278468189073725410381545705441134266536970712953749669915057535533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21008849274948292294425401247651810704305443426154902938626318713736470482129202242202546841361431544913977356719384905336503805078186389965969505441644231189735249817088476627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082P02AtanShifted.hi) = N3.frac (21008849274948292294425401247651810704305443426154902938626318713736470482129202242202546841361431544913977356719384905336503805078186389965969505441644231189735249817088476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2152523703498586558685325219552260589855141946187091711517014618132996627415815107940734640895922656291325468508134444756128889986158873006163061262970206890274309320844690899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21008849274961910371361368348279478722341662932691634448276567029021625453490023974505816480233488977857709808144128826033531170816836194100245806376199441018254202173933042221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082P02AtanShifted.lo) = N3.frac (21008849274961910371361368348279478722341662932691634448276567029021625453490023974505816480233488977857709808144128826033531170816836194100245806376199441018254202173933042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G015082P02AtanPositive.lo = N3.frac (21008849274948292294425401247651810704305443426154902938626318713736470482129202242202546841361431544913977356719384905336503805078186389965969505441644231189735249817088476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af3c0e83cbf6ed54
  have hBridge46 : q11EdgeS003G015082P02AtanPositive.hi = N3.frac (21008849274961910371361368348279478722341662932691634448276567029021625453490023974505816480233488977857709808144128826033531170816836194100245806376199441018254202173933042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9bf2dafe7017b03e
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21008849274948292294425401247651810704305443426154902938626318713736470482129202242202546841361431544913977356719384905336503805078186389965969505441644231189735249817088476627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21008849274948292294425401247651810704305443426154902938626318713736470482129202242202546841361431544913977356719384905336503805078186389965969505441644231189735249817088476627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082P02AtanShifted.hi) = q11EdgeS003G015082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21008849274961910371361368348279478722341662932691634448276567029021625453490023974505816480233488977857709808144128826033531170816836194100245806376199441018254202173933042221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21008849274961910371361368348279478722341662932691634448276567029021625453490023974505816480233488977857709808144128826033531170816836194100245806376199441018254202173933042221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082P02AtanShifted.lo) = q11EdgeS003G015082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G015082P02AtanValue_exact : atanI q11EdgeS003G015082P02AtanArgument = q11EdgeS003G015082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G015082P02AtanArgument q11EdgeS003G015082P02AtanMagnitude q11EdgeS003G015082P02AtanPositive q11EdgeS003G015082P02AtanValue
    q11EdgeS003G015082P02AtanMagnitude_exact q11EdgeS003G015082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P02AtanArgument = N3.frac (9483785511856968299381) (1394394888850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt7 : (0 : Int) * 1394394888850000000000 ≤ (9483785511856968299381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9483785511856968299381 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G015082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082P02AtanPositive.lo = N3.frac (21008849274948292294425401247651810704305443426154902938626318713736470482129202242202546841361431544913977356719384905336503805078186389965969505441644231189735249817088476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af3c0e83cbf6ed54
  have hBridge10 : q11EdgeS003G015082P02AtanPositive.hi = N3.frac (21008849274961910371361368348279478722341662932691634448276567029021625453490023974505816480233488977857709808144128826033531170816836194100245806376199441018254202173933042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9bf2dafe7017b03e
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1566598363765 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21008849274948292294425401247651810704305443426154902938626318713736470482129202242202546841361431544913977356719384905336503805078186389965969505441644231189735249817088476627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10546631647959068982470061368980886677501917171784709570477670008475723431209930814299682457678874035628462471450077883974378463097072326622673168894870748872957197164899991552 rfl
  have hInt13 : (21008849274948292294425401247651810704305443426154902938626318713736470482129202242202546841361431544913977356719384905336503805078186389965969505441644231189735249817088476627 : Int) * 1099511627776 < ((1566598363765 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4198356345309102071004351620379033703657946924616275773749815959113311254694925718172007673203161240257706597202516455886640669013868426386045183631473443127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G015082P02AtanPositive.lo) = N3.frac (1566598363765) 1099511627776 := root129_rdn_cert (1566598363765 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1566598363767 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21008849274961910371361368348279478722341662932691634448276567029021625453490023974505816480233488977857709808144128826033531170816836194100245806376199441018254202173933042221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10774877593734887260906102193560402853787187585598101808032588210242453463029196605083545024920073842797332012346298971833498071087841689906783621464633690013317128443444330495 rfl
  have hInt17 : (21008849274961910371361368348279478722341662932691634448276567029021625453490023974505816480233488977857709808144128826033531170816836194100245806376199441018254202173933042221 : Int) * 1099511627776 ≤ (1566598363767 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3970110399533283792568310795799517527372676510802883536194897757346581222875659927388145105961961433088837056306295368027521061023099063101934731061710501986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G015082P02AtanPositive.hi) = N3.frac (1566598363767) 1099511627776 := root129_rup_cert (1566598363767 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G015082P02AtanValue.lo = N3.frac (1566598363765) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G015082P02AtanValue.hi = N3.frac (1566598363767) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1566598363765 : Int) * 1099511627776 = (1566598363765 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G015082P02AtanPositive.lo) = q11EdgeS003G015082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1566598363767 : Int) * 1099511627776 = (1566598363767 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G015082P02AtanPositive.hi) = q11EdgeS003G015082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G015082P02 : EV := ⟨⟨((-317282420071 : Rat) / 1099511627776), ((-79320605017 : Rat) / 274877906944)⟩, ⟨((349709303373 : Rat) / 549755813888), ((699418606747 : Rat) / 1099511627776)⟩, ⟨((1566598363765 : Rat) / 1099511627776), ((1566598363767 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G015082P02AtU_exact : edge q11EdgeS003G015082P02U q11EdgeS003G015082Y = q11EdgeS003G015082P02 := by
  refine q11Edge082_exact q11EdgeS003G015082P02U q11EdgeS003G015082Y q11EdgeS003G015082P02LogArgument q11EdgeS003G015082P02AtanArgument q11EdgeS003G015082P02LogValue q11EdgeS003G015082P02AtanValue q11EdgeS003G015082P02
    q11EdgeS003G015082P02LogArgument_exact q11EdgeS003G015082P02AtanArgument_exact q11EdgeS003G015082P02LogValue_exact q11EdgeS003G015082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P02U = N3.frac (9483785511856968299381) (5074153319198756845000) := rfl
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
  have hInt18 : (0 : Int) * 5074153319198756845000 ≤ (9483785511856968299381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9483785511856968299381 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G015082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1014830663839751369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1014830663839751368 rfl
  have hInt22 : (0 : Int) * 1014830663839751369 ≤ (278878977770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 278878977770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G015082P02LogValue.lo = N3.frac (349709303373) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G015082P02LogValue.hi = N3.frac (699418606747) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (349709303373 : Int) * (549755813888 : Int) = (349709303373 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P02LogValue.lo) = N3.frac (349709303373) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (699418606747 : Int) * (1099511627776 : Int) = (699418606747 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P02LogValue.hi) = N3.frac (699418606747) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G015082P02AtanValue.lo = N3.frac (1566598363765) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G015082P02AtanValue.hi = N3.frac (1566598363767) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((349709303373 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-200046510515 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P02LogValue.lo) - (1 : Rat)) = N3.frac (-200046510515) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (557909057557721845072157212672000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9483785511856968299381 : Int) * (-200046510515 : Int) * (557909057557721845072157212672000 : Int) = (-379439639623939933215628576898243 : Int) * 5074153319198756845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P02LogValue.lo) - (1 : Rat))) = N3.frac (-379439639623939933215628576898243) (557909057557721845072157212672000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (278878977770000000 : Int) * (1566598363765 : Int) * (8717329024339403829252456448 : Int) = (3413213673929201628937890625 : Int) * 1014830663839751369 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G015082Y * q11EdgeS003G015082P02AtanValue.lo) = N3.frac (3413213673929201628937890625) (8717329024339403829252456448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (557909057557721845072157212672000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (557909057557721845072157212672000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-379439639623939933215628576898243 : Int) * 8717329024339403829252456448 + (3413213673929201628937890625 : Int) * 557909057557721845072157212672000) * (557909057557721845072157212672000 : Int) = (-160993964492471028963603576898243 : Int) * 557909057557721845072157212672000 * 8717329024339403829252456448 := rfl
  have hBridge57 : ((q11EdgeS003G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P02AtanValue.lo)) = N3.frac (-160993964492471028963603576898243) (557909057557721845072157212672000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((699418606747 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-400093021029 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P02LogValue.hi) - (1 : Rat)) = N3.frac (-400093021029) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (429160813505939880824736317440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9483785511856968299381 : Int) * (-400093021029 : Int) * (429160813505939880824736317440000 : Int) = (-291876645863839657434186830821773 : Int) * 5074153319198756845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P02LogValue.hi) - (1 : Rat))) = N3.frac (-291876645863839657434186830821773) (429160813505939880824736317440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (278878977770000000 : Int) * (1566598363767 : Int) * (8717329024339403829252456448 : Int) = (3413213673933559112965546875 : Int) * 1014830663839751369 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G015082Y * q11EdgeS003G015082P02AtanValue.hi) = N3.frac (3413213673933559112965546875) (8717329024339403829252456448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (429160813505939880824736317440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5579090575577218450721572126720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-291876645863839657434186830821773 : Int) * 8717329024339403829252456448 + (3413213673933559112965546875 : Int) * 429160813505939880824736317440000) * (5579090575577218450721572126720000 : Int) = (-1609939644912437714346478800683049 : Int) * 429160813505939880824736317440000 * 8717329024339403829252456448 := rfl
  have hBridge77 : ((q11EdgeS003G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P02AtanValue.hi)) = N3.frac (-1609939644912437714346478800683049) (5579090575577218450721572126720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (557909057557721845072157212672000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-317282420071 : Int) * 557909057557721845072157212672000 ≤ (-160993964492471028963603576898243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 216453025663954962986838295314432 rfl
  have hInt80 : (-160993964492471028963603576898243 : Int) * 1099511627776 < ((-317282420071 : Int)+1) * 557909057557721845072157212672000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341456031893766882085318917357567 rfl
  have hBridge81 : (rdn ((q11EdgeS003G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P02AtanValue.lo))) = N3.frac (-317282420071) 1099511627776 := root129_rdn_cert (-317282420071 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5579090575577218450721572126720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-317282420068 : Int)-1) * 5579090575577218450721572126720000 < (-1609939644912437714346478800683049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4500188339109409477161272502910975 rfl
  have hInt84 : (-1609939644912437714346478800683049 : Int) * 1099511627776 ≤ (-317282420068 : Int) * 5579090575577218450721572126720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1078902236467808973560299623809024 rfl
  have hBridge85 : (rup ((q11EdgeS003G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P02AtanValue.hi))) = N3.frac (-317282420068) 1099511627776 := root129_rup_cert (-317282420068 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G015082P02.g.lo = N3.frac (-317282420071) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-317282420071 : Int) * 1099511627776 = (-317282420071 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P02AtanValue.lo))) = q11EdgeS003G015082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G015082P02.g.hi = N3.frac (-79320605017) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-317282420068 : Int) * 274877906944 = (-79320605017 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P02AtanValue.hi))) = q11EdgeS003G015082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G015082P02.l.lo = N3.frac (349709303373) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (349709303373 : Int) * 549755813888 = (349709303373 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P02LogValue.lo) = q11EdgeS003G015082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G015082P02.l.hi = N3.frac (699418606747) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (699418606747 : Int) * 1099511627776 = (699418606747 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P02LogValue.hi) = q11EdgeS003G015082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G015082P02.a.lo = N3.frac (1566598363765) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1566598363765 : Int) * 1099511627776 = (1566598363765 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G015082P02AtanValue.lo = q11EdgeS003G015082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G015082P02.a.hi = N3.frac (1566598363767) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1566598363767 : Int) * 1099511627776 = (1566598363767 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G015082P02AtanValue.hi = q11EdgeS003G015082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G015082P02_exact : edge (q11EdgeS003G015082X - pinnedEdge 2) q11EdgeS003G015082Y = q11EdgeS003G015082P02 := by
  rw [q11EdgeS003G015082P02U_exact]
  exact q11EdgeS003G015082P02AtU_exact

end Li2Lean.P0.Q11Data
end
