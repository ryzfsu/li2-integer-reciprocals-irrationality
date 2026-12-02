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
def q11EdgeS003G015082P04U : Rat := ((8215247182057279088131 : Rat) / 5074153319198756845000)
def q11EdgeS003G015082P04LogArgument : Rat := ((69434623368351068713037235687621118865073161 : Rat) / 25747031906735761170500941393434354025000000)
def q11EdgeS003G015082P04AtanArgument : Rat := ((8215247182057279088131 : Rat) / 1394394888850000000000)
theorem q11EdgeS003G015082P04U_exact : q11EdgeS003G015082X - pinnedEdge 4 = q11EdgeS003G015082P04U := by
  have hBridge1 : q11EdgeS003G015082X = N3.frac (12020862171456346721881) (5074153319198756845000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12020862171456346721881 : Int) * 32 - (24 : Int) * 5074153319198756845000) * (5074153319198756845000 : Int) = (8215247182057279088131 : Int) * 5074153319198756845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G015082X - pinnedEdge 4) = N3.frac (8215247182057279088131) (5074153319198756845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G015082P04U = N3.frac (8215247182057279088131) (5074153319198756845000) := rfl
  have hInt9 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8215247182057279088131 : Int) * 5074153319198756845000 = (8215247182057279088131 : Int) * 5074153319198756845000 := rfl
  have hBridge12 : (q11EdgeS003G015082X - pinnedEdge 4) = q11EdgeS003G015082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G015082P04LogArgument_exact : q11EdgeS003G015082P04U ^ 2 + q11EdgeS003G015082Y ^ 2 = q11EdgeS003G015082P04LogArgument := by
  have hBridge1 : q11EdgeS003G015082P04U = N3.frac (8215247182057279088131) (5074153319198756845000) := rfl
  have hInt2 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8215247182057279088131 : Int) * (8215247182057279088131 : Int) * (25747031906735761170500941393434354025000000 : Int) = (67490286262300064858714735687621118865073161 : Int) * 5074153319198756845000 * 5074153319198756845000 := rfl
  have hBridge6 : (q11EdgeS003G015082P04U * q11EdgeS003G015082P04U) = N3.frac (67490286262300064858714735687621118865073161) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P04U ^ 2) = (q11EdgeS003G015082P04U * q11EdgeS003G015082P04U) := pow_two q11EdgeS003G015082P04U
  have hBridge8 : (q11EdgeS003G015082P04U ^ 2) = N3.frac (67490286262300064858714735687621118865073161) (25747031906735761170500941393434354025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((67490286262300064858714735687621118865073161 : Int) * 1029881276269430446820037655737374161 + (77773484242040154172900000000000000 : Int) * 25747031906735761170500941393434354025000000) * (25747031906735761170500941393434354025000000 : Int) = (69434623368351068713037235687621118865073161 : Int) * 25747031906735761170500941393434354025000000 * 1029881276269430446820037655737374161 := rfl
  have hBridge21 : ((q11EdgeS003G015082P04U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = N3.frac (69434623368351068713037235687621118865073161) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G015082P04LogArgument = N3.frac (69434623368351068713037235687621118865073161) (25747031906735761170500941393434354025000000) := rfl
  have hInt23 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69434623368351068713037235687621118865073161 : Int) * 25747031906735761170500941393434354025000000 = (69434623368351068713037235687621118865073161 : Int) * 25747031906735761170500941393434354025000000 := rfl
  have hBridge26 : ((q11EdgeS003G015082P04U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = q11EdgeS003G015082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G015082P04AtanArgument_exact : q11EdgeS003G015082P04U / q11EdgeS003G015082Y = q11EdgeS003G015082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G015082P04U = N3.frac (8215247182057279088131) (5074153319198756845000) := rfl
  have hBridge2 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (278878977770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8215247182057279088131 : Int) * 1014830663839751369 * (1394394888850000000000 : Int) = (8215247182057279088131 : Int) * 5074153319198756845000 * (278878977770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G015082P04U / q11EdgeS003G015082Y) = N3.frac (8215247182057279088131) (1394394888850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G015082P04AtanArgument = N3.frac (8215247182057279088131) (1394394888850000000000) := rfl
  have hInt10 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8215247182057279088131 : Int) * 1394394888850000000000 = (8215247182057279088131 : Int) * 1394394888850000000000 := rfl
  have hBridge13 : (q11EdgeS003G015082P04U / q11EdgeS003G015082Y) = q11EdgeS003G015082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G015082P04LogK : Int := 2
def q11EdgeS003G015082P04LogDown : Rat := ((185322758853 : Rat) / 274877906944)
def q11EdgeS003G015082P04LogUp : Rat := ((741291035413 : Rat) / 1099511627776)
def q11EdgeS003G015082P04LogY : Rat := ((-89555148091 : Rat) / 460200665797)
theorem q11EdgeS003G015082P04LogK_exact : logRed q11EdgeS003G015082P04LogArgument = q11EdgeS003G015082P04LogK := by
  have hBridge1 : q11EdgeS003G015082P04LogArgument = N3.frac (69434623368351068713037235687621118865073161) (25747031906735761170500941393434354025000000) := rfl
  have hInt2 : (25747031906735761170500941393434354025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9626223345489025363274911382525092282423559 : Int) * 69434623368351068713037235687621118865073161 + (25960009482832794402891982083538201478230277 : Int) * 25747031906735761170500941393434354025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G015082P04LogArgument.num = (69434623368351068713037235687621118865073161 : Int) ∧ q11EdgeS003G015082P04LogArgument.den = (25747031906735761170500941393434354025000000 : Nat) := N3.canonical hInt2 (-9626223345489025363274911382525092282423559) (25960009482832794402891982083538201478230277) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 69434623368351068713037235687621118865073161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (69434623368351068713037235687621118865073161 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 69434623368351068713037235687621118865073161 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (69434623368351068713037235687621118865073161 : Int) * 1 * (51494063813471522341001882786868708050000000 : Int) = (69434623368351068713037235687621118865073161 : Int) * 25747031906735761170500941393434354025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G015082P04LogArgument / pow2z (1 : Int)) = N3.frac (69434623368351068713037235687621118865073161) (51494063813471522341001882786868708050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (51494063813471522341001882786868708050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51494063813471522341001882786868708049999999 rfl
  have hInt41 : (4 : Int) * 51494063813471522341001882786868708050000000 < (69434623368351068713037235687621118865073161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2327614851167116775104175915388524395219482 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G015082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G015082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G015082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 69434623368351068713037235687621118865073161 : Int) - (Nat.log2 25747031906735761170500941393434354025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G015082P04LogArgument (1) he hBridge42
theorem q11EdgeS003G015082P04LogDown_exact : rdn (q11EdgeS003G015082P04LogArgument / pow2z q11EdgeS003G015082P04LogK) = q11EdgeS003G015082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G015082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G015082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P04LogArgument = N3.frac (69434623368351068713037235687621118865073161) (25747031906735761170500941393434354025000000) := rfl
  have hInt10 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102988127626943044682003765573737416100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69434623368351068713037235687621118865073161 : Int) * 1 * (102988127626943044682003765573737416100000000 : Int) = (69434623368351068713037235687621118865073161 : Int) * 25747031906735761170500941393434354025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P04LogArgument / pow2z q11EdgeS003G015082P04LogK) = N3.frac (69434623368351068713037235687621118865073161) (102988127626943044682003765573737416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102988127626943044682003765573737416100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (741291035412 : Int) * 102988127626943044682003765573737416100000000 ≤ (69434623368351068713037235687621118865073161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29359541026444778756925641116494031239719936 rfl
  have hInt18 : (69434623368351068713037235687621118865073161 : Int) * 1099511627776 < ((741291035412 : Int)+1) * 102988127626943044682003765573737416100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73628586600498265925078124457243384860280063 rfl
  have hBridge19 : (rdn (q11EdgeS003G015082P04LogArgument / pow2z q11EdgeS003G015082P04LogK)) = N3.frac (741291035412) 1099511627776 := root129_rdn_cert (741291035412 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082P04LogDown = N3.frac (185322758853) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (741291035412 : Int) * 274877906944 = (185322758853 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G015082P04LogArgument / pow2z q11EdgeS003G015082P04LogK)) = q11EdgeS003G015082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082P04LogUp_exact : rup (q11EdgeS003G015082P04LogArgument / pow2z q11EdgeS003G015082P04LogK) = q11EdgeS003G015082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G015082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G015082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P04LogArgument = N3.frac (69434623368351068713037235687621118865073161) (25747031906735761170500941393434354025000000) := rfl
  have hInt10 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102988127626943044682003765573737416100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69434623368351068713037235687621118865073161 : Int) * 1 * (102988127626943044682003765573737416100000000 : Int) = (69434623368351068713037235687621118865073161 : Int) * 25747031906735761170500941393434354025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P04LogArgument / pow2z q11EdgeS003G015082P04LogK) = N3.frac (69434623368351068713037235687621118865073161) (102988127626943044682003765573737416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102988127626943044682003765573737416100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((741291035413 : Int)-1) * 102988127626943044682003765573737416100000000 < (69434623368351068713037235687621118865073161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29359541026444778756925641116494031239719935 rfl
  have hInt18 : (69434623368351068713037235687621118865073161 : Int) * 1099511627776 ≤ (741291035413 : Int) * 102988127626943044682003765573737416100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73628586600498265925078124457243384860280064 rfl
  have hBridge19 : (rup (q11EdgeS003G015082P04LogArgument / pow2z q11EdgeS003G015082P04LogK)) = N3.frac (741291035413) 1099511627776 := root129_rup_cert (741291035413 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082P04LogUp = N3.frac (741291035413) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (741291035413 : Int) * 1099511627776 = (741291035413 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G015082P04LogArgument / pow2z q11EdgeS003G015082P04LogK)) = q11EdgeS003G015082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082P04LogY_exact : logCoordinate q11EdgeS003G015082P04LogDown = q11EdgeS003G015082P04LogY := by
  have hBridge1 : q11EdgeS003G015082P04LogDown = N3.frac (185322758853) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((185322758853 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-89555148091 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G015082P04LogDown - (1 : Rat)) = N3.frac (-89555148091) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((185322758853 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (460200665797 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G015082P04LogDown + (1 : Rat)) = N3.frac (460200665797) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-89555148091 : Int) * 274877906944 * (460200665797 : Int) = (-89555148091 : Int) * 274877906944 * (460200665797 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G015082P04LogDown - (1 : Rat)) / (q11EdgeS003G015082P04LogDown + (1 : Rat))) = N3.frac (-89555148091) (460200665797) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G015082P04LogDown = ((q11EdgeS003G015082P04LogDown - (1 : Rat)) / (q11EdgeS003G015082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G015082P04LogDown = N3.frac (-89555148091) (460200665797) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G015082P04LogY = N3.frac (-89555148091) (460200665797) := rfl
  have hInt23 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-89555148091 : Int) * 460200665797 = (-89555148091 : Int) * 460200665797 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G015082P04LogDown = q11EdgeS003G015082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G015082P04LogH0 : Rat := ((1495374282799486736664038434347023489719106495660490945914560395646835783082110323123796837996510688433397763448146334732 : Rat) / 1476303554646064439431374580402052957808608835885979029311794250960743490981714254899341413644059674483674571873422094785)
def q11EdgeS003G015082P04LogH1 : Rat := ((2377859350622080244346790826647574574854657625828896778990603912676119616591508825499913737587587 : Rat) / 6970776848689811676779050830157236829413417018724923796122722771062565009111891383740488434421865)
def q11EdgeS003G015082P04LogH2 : Rat := ((6766362216678608838306345493186062325088856751916322096837258459815973472 : Rat) / 32914457003986187940146594181684053024499914670418372949808332401359899985)
def q11EdgeS003G015082P04LogH3 : Rat := ((4575261013633516376647028156220420471794754132095 : Rat) / 31082948239000879859917982542145678944912485000933)
def q11EdgeS003G015082P04LogH4 : Rat := ((2401812301746431410595828 : Rat) / 20966680627200206478875691)
def q11EdgeS003G015082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082P04LogP1 : Rat := ((8020124549600940944281 : Rat) / 211784652800002085645209)
def q11EdgeS003G015082P04LogP2 : Rat := ((64322397791111695840815708527051339946606961 : Rat) / 44852739161617431255292904101220315937824653681)
def q11EdgeS003G015082P04LogP3 : Rat := ((515873641613692248280956031229956134232671133030465912265307740041 : Rat) / 9499121790472204311730618811452829155699831073713816147130831861864329)
def q11EdgeS003G015082P04LogP4 : Rat := ((4137370857598010768290108911557869472749356997021274207910933161400630499606296613655521 : Rat) / 2011768210300089950008384077967456516425228576832589840150857942586598848228540081887586849761)
def q11EdgeS003G015082P04LogP5 : Rat := ((33182229585825304886335492610072403133598723771505783341152544079995202388326565779136389287228550428989025401 : Rat) / 426061631932486129706024409928442412065976576013269561128944949772220343717666451630401562379238001293989775432445049)
def q11EdgeS003G015082P04LogP6 : Rat := ((266125614111772190524963733183148939342061858505807120130837927852058951483139114559305740632434391736175301498404161709662834681681 : Rat) / 90233314790223856634007524436127929406576384151852660004339650517803718696008367861753755897347965009870897689088814103119612864919602620241)
theorem q11EdgeS003G015082P04LogH6_exact : hsum (q11EdgeS003G015082P04LogY ^ 2) 6 0 = q11EdgeS003G015082P04LogH6 := by
  have hBridge1 : q11EdgeS003G015082P04LogY = N3.frac (-89555148091) (460200665797) := rfl
  have hInt2 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89555148091 : Int) * (-89555148091 : Int) * (211784652800002085645209 : Int) = (8020124549600940944281 : Int) * 460200665797 * 460200665797 := rfl
  have hBridge6 : (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogY) = N3.frac (8020124549600940944281) (211784652800002085645209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P04LogY ^ 2) = (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogY) := pow_two q11EdgeS003G015082P04LogY
  have hBridge8 : (q11EdgeS003G015082P04LogY ^ 2) = N3.frac (8020124549600940944281) (211784652800002085645209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G015082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G015082P04LogH5_exact : hsum (q11EdgeS003G015082P04LogY ^ 2) 5 1 = q11EdgeS003G015082P04LogH5 := by
  have hBridge1 : q11EdgeS003G015082P04LogY = N3.frac (-89555148091) (460200665797) := rfl
  have hInt2 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89555148091 : Int) * (-89555148091 : Int) * (211784652800002085645209 : Int) = (8020124549600940944281 : Int) * 460200665797 * 460200665797 := rfl
  have hBridge6 : (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogY) = N3.frac (8020124549600940944281) (211784652800002085645209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P04LogY ^ 2) = (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogY) := pow_two q11EdgeS003G015082P04LogY
  have hBridge8 : (q11EdgeS003G015082P04LogY ^ 2) = N3.frac (8020124549600940944281) (211784652800002085645209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8020124549600940944281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 211784652800002085645209 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G015082P04LogY ^ 2) * q11EdgeS003G015082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082P04LogY ^ 2) * q11EdgeS003G015082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082P04LogY ^ 2) * q11EdgeS003G015082P04LogH6)) = q11EdgeS003G015082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P04LogY ^ 2) 5 0 q11EdgeS003G015082P04LogH6 q11EdgeS003G015082P04LogH5 q11EdgeS003G015082P04LogH6_exact hBridge32
theorem q11EdgeS003G015082P04LogH4_exact : hsum (q11EdgeS003G015082P04LogY ^ 2) 4 2 = q11EdgeS003G015082P04LogH4 := by
  have hBridge1 : q11EdgeS003G015082P04LogY = N3.frac (-89555148091) (460200665797) := rfl
  have hInt2 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89555148091 : Int) * (-89555148091 : Int) * (211784652800002085645209 : Int) = (8020124549600940944281 : Int) * 460200665797 * 460200665797 := rfl
  have hBridge6 : (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogY) = N3.frac (8020124549600940944281) (211784652800002085645209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P04LogY ^ 2) = (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogY) := pow_two q11EdgeS003G015082P04LogY
  have hBridge8 : (q11EdgeS003G015082P04LogY ^ 2) = N3.frac (8020124549600940944281) (211784652800002085645209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P04LogH4 = N3.frac (2401812301746431410595828) (20966680627200206478875691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2329631180800022942097299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8020124549600940944281 : Int) * (1 : Int) * (2329631180800022942097299 : Int) = (8020124549600940944281 : Int) * 211784652800002085645209 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G015082P04LogY ^ 2) * q11EdgeS003G015082P04LogH5) = N3.frac (8020124549600940944281) (2329631180800022942097299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2329631180800022942097299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20966680627200206478875691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2329631180800022942097299 + (8020124549600940944281 : Int) * 9) * (20966680627200206478875691 : Int) = (2401812301746431410595828 : Int) * 9 * 2329631180800022942097299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082P04LogY ^ 2) * q11EdgeS003G015082P04LogH5)) = N3.frac (2401812301746431410595828) (20966680627200206478875691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20966680627200206478875691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20966680627200206478875691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2401812301746431410595828 : Int) * 20966680627200206478875691 = (2401812301746431410595828 : Int) * 20966680627200206478875691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082P04LogY ^ 2) * q11EdgeS003G015082P04LogH5)) = q11EdgeS003G015082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P04LogY ^ 2) 4 1 q11EdgeS003G015082P04LogH5 q11EdgeS003G015082P04LogH4 q11EdgeS003G015082P04LogH5_exact hBridge32
theorem q11EdgeS003G015082P04LogH3_exact : hsum (q11EdgeS003G015082P04LogY ^ 2) 3 3 = q11EdgeS003G015082P04LogH3 := by
  have hBridge1 : q11EdgeS003G015082P04LogY = N3.frac (-89555148091) (460200665797) := rfl
  have hInt2 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89555148091 : Int) * (-89555148091 : Int) * (211784652800002085645209 : Int) = (8020124549600940944281 : Int) * 460200665797 * 460200665797 := rfl
  have hBridge6 : (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogY) = N3.frac (8020124549600940944281) (211784652800002085645209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P04LogY ^ 2) = (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogY) := pow_two q11EdgeS003G015082P04LogY
  have hBridge8 : (q11EdgeS003G015082P04LogY ^ 2) = N3.frac (8020124549600940944281) (211784652800002085645209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P04LogH3 = N3.frac (4575261013633516376647028156220420471794754132095) (31082948239000879859917982542145678944912485000933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P04LogH4 = N3.frac (2401812301746431410595828) (20966680627200206478875691) := rfl
  have hInt19 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20966680627200206478875691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4440421177000125694273997506020811277844640714419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8020124549600940944281 : Int) * (2401812301746431410595828 : Int) * (4440421177000125694273997506020811277844640714419 : Int) = (19262833804770097481861521457087027707159059668 : Int) * 211784652800002085645209 * 20966680627200206478875691 := rfl
  have hBridge23 : ((q11EdgeS003G015082P04LogY ^ 2) * q11EdgeS003G015082P04LogH4) = N3.frac (19262833804770097481861521457087027707159059668) (4440421177000125694273997506020811277844640714419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4440421177000125694273997506020811277844640714419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31082948239000879859917982542145678944912485000933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4440421177000125694273997506020811277844640714419 + (19262833804770097481861521457087027707159059668 : Int) * 7) * (31082948239000879859917982542145678944912485000933 : Int) = (4575261013633516376647028156220420471794754132095 : Int) * 7 * 4440421177000125694273997506020811277844640714419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082P04LogY ^ 2) * q11EdgeS003G015082P04LogH4)) = N3.frac (4575261013633516376647028156220420471794754132095) (31082948239000879859917982542145678944912485000933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31082948239000879859917982542145678944912485000933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31082948239000879859917982542145678944912485000933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4575261013633516376647028156220420471794754132095 : Int) * 31082948239000879859917982542145678944912485000933 = (4575261013633516376647028156220420471794754132095 : Int) * 31082948239000879859917982542145678944912485000933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082P04LogY ^ 2) * q11EdgeS003G015082P04LogH4)) = q11EdgeS003G015082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P04LogY ^ 2) 3 2 q11EdgeS003G015082P04LogH4 q11EdgeS003G015082P04LogH3 q11EdgeS003G015082P04LogH4_exact hBridge32
theorem q11EdgeS003G015082P04LogH2_exact : hsum (q11EdgeS003G015082P04LogY ^ 2) 2 4 = q11EdgeS003G015082P04LogH2 := by
  have hBridge1 : q11EdgeS003G015082P04LogY = N3.frac (-89555148091) (460200665797) := rfl
  have hInt2 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89555148091 : Int) * (-89555148091 : Int) * (211784652800002085645209 : Int) = (8020124549600940944281 : Int) * 460200665797 * 460200665797 := rfl
  have hBridge6 : (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogY) = N3.frac (8020124549600940944281) (211784652800002085645209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P04LogY ^ 2) = (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogY) := pow_two q11EdgeS003G015082P04LogY
  have hBridge8 : (q11EdgeS003G015082P04LogY ^ 2) = N3.frac (8020124549600940944281) (211784652800002085645209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P04LogH2 = N3.frac (6766362216678608838306345493186062325088856751916322096837258459815973472) (32914457003986187940146594181684053024499914670418372949808332401359899985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P04LogH3 = N3.frac (4575261013633516376647028156220420471794754132095) (31082948239000879859917982542145678944912485000933) := rfl
  have hInt19 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31082948239000879859917982542145678944912485000933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6582891400797237588029318836336810604899982934083674589961666480271979997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8020124549600940944281 : Int) * (4575261013633516376647028156220420471794754132095 : Int) * (6582891400797237588029318836336810604899982934083674589961666480271979997 : Int) = (36694163176274250055405331369850344037774763566529501375118395908798695 : Int) * 211784652800002085645209 * 31082948239000879859917982542145678944912485000933 := rfl
  have hBridge23 : ((q11EdgeS003G015082P04LogY ^ 2) * q11EdgeS003G015082P04LogH3) = N3.frac (36694163176274250055405331369850344037774763566529501375118395908798695) (6582891400797237588029318836336810604899982934083674589961666480271979997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6582891400797237588029318836336810604899982934083674589961666480271979997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32914457003986187940146594181684053024499914670418372949808332401359899985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6582891400797237588029318836336810604899982934083674589961666480271979997 + (36694163176274250055405331369850344037774763566529501375118395908798695 : Int) * 5) * (32914457003986187940146594181684053024499914670418372949808332401359899985 : Int) = (6766362216678608838306345493186062325088856751916322096837258459815973472 : Int) * 5 * 6582891400797237588029318836336810604899982934083674589961666480271979997 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082P04LogY ^ 2) * q11EdgeS003G015082P04LogH3)) = N3.frac (6766362216678608838306345493186062325088856751916322096837258459815973472) (32914457003986187940146594181684053024499914670418372949808332401359899985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32914457003986187940146594181684053024499914670418372949808332401359899985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32914457003986187940146594181684053024499914670418372949808332401359899985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6766362216678608838306345493186062325088856751916322096837258459815973472 : Int) * 32914457003986187940146594181684053024499914670418372949808332401359899985 = (6766362216678608838306345493186062325088856751916322096837258459815973472 : Int) * 32914457003986187940146594181684053024499914670418372949808332401359899985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082P04LogY ^ 2) * q11EdgeS003G015082P04LogH3)) = q11EdgeS003G015082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P04LogY ^ 2) 2 3 q11EdgeS003G015082P04LogH3 q11EdgeS003G015082P04LogH2 q11EdgeS003G015082P04LogH3_exact hBridge32
theorem q11EdgeS003G015082P04LogH1_exact : hsum (q11EdgeS003G015082P04LogY ^ 2) 1 5 = q11EdgeS003G015082P04LogH1 := by
  have hBridge1 : q11EdgeS003G015082P04LogY = N3.frac (-89555148091) (460200665797) := rfl
  have hInt2 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89555148091 : Int) * (-89555148091 : Int) * (211784652800002085645209 : Int) = (8020124549600940944281 : Int) * 460200665797 * 460200665797 := rfl
  have hBridge6 : (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogY) = N3.frac (8020124549600940944281) (211784652800002085645209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P04LogY ^ 2) = (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogY) := pow_two q11EdgeS003G015082P04LogY
  have hBridge8 : (q11EdgeS003G015082P04LogY ^ 2) = N3.frac (8020124549600940944281) (211784652800002085645209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P04LogH1 = N3.frac (2377859350622080244346790826647574574854657625828896778990603912676119616591508825499913737587587) (6970776848689811676779050830157236829413417018724923796122722771062565009111891383740488434421865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P04LogH2 = N3.frac (6766362216678608838306345493186062325088856751916322096837258459815973472) (32914457003986187940146594181684053024499914670418372949808332401359899985) := rfl
  have hInt19 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32914457003986187940146594181684053024499914670418372949808332401359899985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6970776848689811676779050830157236829413417018724923796122722771062565009111891383740488434421865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8020124549600940944281 : Int) * (6766362216678608838306345493186062325088856751916322096837258459815973472 : Int) * (6970776848689811676779050830157236829413417018724923796122722771062565009111891383740488434421865 : Int) = (54267067725476352087107216595162298383518619587255513616362988988597946887545030919750926113632 : Int) * 211784652800002085645209 * 32914457003986187940146594181684053024499914670418372949808332401359899985 := rfl
  have hBridge23 : ((q11EdgeS003G015082P04LogY ^ 2) * q11EdgeS003G015082P04LogH2) = N3.frac (54267067725476352087107216595162298383518619587255513616362988988597946887545030919750926113632) (6970776848689811676779050830157236829413417018724923796122722771062565009111891383740488434421865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6970776848689811676779050830157236829413417018724923796122722771062565009111891383740488434421865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6970776848689811676779050830157236829413417018724923796122722771062565009111891383740488434421865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6970776848689811676779050830157236829413417018724923796122722771062565009111891383740488434421865 + (54267067725476352087107216595162298383518619587255513616362988988597946887545030919750926113632 : Int) * 3) * (6970776848689811676779050830157236829413417018724923796122722771062565009111891383740488434421865 : Int) = (2377859350622080244346790826647574574854657625828896778990603912676119616591508825499913737587587 : Int) * 3 * 6970776848689811676779050830157236829413417018724923796122722771062565009111891383740488434421865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082P04LogY ^ 2) * q11EdgeS003G015082P04LogH2)) = N3.frac (2377859350622080244346790826647574574854657625828896778990603912676119616591508825499913737587587) (6970776848689811676779050830157236829413417018724923796122722771062565009111891383740488434421865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6970776848689811676779050830157236829413417018724923796122722771062565009111891383740488434421865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6970776848689811676779050830157236829413417018724923796122722771062565009111891383740488434421865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2377859350622080244346790826647574574854657625828896778990603912676119616591508825499913737587587 : Int) * 6970776848689811676779050830157236829413417018724923796122722771062565009111891383740488434421865 = (2377859350622080244346790826647574574854657625828896778990603912676119616591508825499913737587587 : Int) * 6970776848689811676779050830157236829413417018724923796122722771062565009111891383740488434421865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082P04LogY ^ 2) * q11EdgeS003G015082P04LogH2)) = q11EdgeS003G015082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P04LogY ^ 2) 1 4 q11EdgeS003G015082P04LogH2 q11EdgeS003G015082P04LogH1 q11EdgeS003G015082P04LogH2_exact hBridge32
theorem q11EdgeS003G015082P04LogH0_exact : hsum (q11EdgeS003G015082P04LogY ^ 2) 0 6 = q11EdgeS003G015082P04LogH0 := by
  have hBridge1 : q11EdgeS003G015082P04LogY = N3.frac (-89555148091) (460200665797) := rfl
  have hInt2 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89555148091 : Int) * (-89555148091 : Int) * (211784652800002085645209 : Int) = (8020124549600940944281 : Int) * 460200665797 * 460200665797 := rfl
  have hBridge6 : (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogY) = N3.frac (8020124549600940944281) (211784652800002085645209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P04LogY ^ 2) = (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogY) := pow_two q11EdgeS003G015082P04LogY
  have hBridge8 : (q11EdgeS003G015082P04LogY ^ 2) = N3.frac (8020124549600940944281) (211784652800002085645209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P04LogH0 = N3.frac (1495374282799486736664038434347023489719106495660490945914560395646835783082110323123796837996510688433397763448146334732) (1476303554646064439431374580402052957808608835885979029311794250960743490981714254899341413644059674483674571873422094785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P04LogH1 = N3.frac (2377859350622080244346790826647574574854657625828896778990603912676119616591508825499913737587587) (6970776848689811676779050830157236829413417018724923796122722771062565009111891383740488434421865) := rfl
  have hInt19 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6970776848689811676779050830157236829413417018724923796122722771062565009111891383740488434421865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1476303554646064439431374580402052957808608835885979029311794250960743490981714254899341413644059674483674571873422094785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8020124549600940944281 : Int) * (2377859350622080244346790826647574574854657625828896778990603912676119616591508825499913737587587 : Int) * (1476303554646064439431374580402052957808608835885979029311794250960743490981714254899341413644059674483674571873422094785 : Int) = (19070728153422297232663853944970531910497659774511916602766144686092292100396068224455424352451013949723191574724239947 : Int) * 211784652800002085645209 * 6970776848689811676779050830157236829413417018724923796122722771062565009111891383740488434421865 := rfl
  have hBridge23 : ((q11EdgeS003G015082P04LogY ^ 2) * q11EdgeS003G015082P04LogH1) = N3.frac (19070728153422297232663853944970531910497659774511916602766144686092292100396068224455424352451013949723191574724239947) (1476303554646064439431374580402052957808608835885979029311794250960743490981714254899341413644059674483674571873422094785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1476303554646064439431374580402052957808608835885979029311794250960743490981714254899341413644059674483674571873422094785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1476303554646064439431374580402052957808608835885979029311794250960743490981714254899341413644059674483674571873422094785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1476303554646064439431374580402052957808608835885979029311794250960743490981714254899341413644059674483674571873422094785 + (19070728153422297232663853944970531910497659774511916602766144686092292100396068224455424352451013949723191574724239947 : Int) * 1) * (1476303554646064439431374580402052957808608835885979029311794250960743490981714254899341413644059674483674571873422094785 : Int) = (1495374282799486736664038434347023489719106495660490945914560395646835783082110323123796837996510688433397763448146334732 : Int) * 1 * 1476303554646064439431374580402052957808608835885979029311794250960743490981714254899341413644059674483674571873422094785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082P04LogY ^ 2) * q11EdgeS003G015082P04LogH1)) = N3.frac (1495374282799486736664038434347023489719106495660490945914560395646835783082110323123796837996510688433397763448146334732) (1476303554646064439431374580402052957808608835885979029311794250960743490981714254899341413644059674483674571873422094785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1476303554646064439431374580402052957808608835885979029311794250960743490981714254899341413644059674483674571873422094785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1476303554646064439431374580402052957808608835885979029311794250960743490981714254899341413644059674483674571873422094785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1495374282799486736664038434347023489719106495660490945914560395646835783082110323123796837996510688433397763448146334732 : Int) * 1476303554646064439431374580402052957808608835885979029311794250960743490981714254899341413644059674483674571873422094785 = (1495374282799486736664038434347023489719106495660490945914560395646835783082110323123796837996510688433397763448146334732 : Int) * 1476303554646064439431374580402052957808608835885979029311794250960743490981714254899341413644059674483674571873422094785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082P04LogY ^ 2) * q11EdgeS003G015082P04LogH1)) = q11EdgeS003G015082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P04LogY ^ 2) 0 5 q11EdgeS003G015082P04LogH1 q11EdgeS003G015082P04LogH0 q11EdgeS003G015082P04LogH1_exact hBridge32
theorem q11EdgeS003G015082P04LogP0_exact : (q11EdgeS003G015082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G015082P04LogP0 := by
  have hBridge1 : q11EdgeS003G015082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G015082P04LogP1_exact : (q11EdgeS003G015082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G015082P04LogP1 := by
  have hBridge1 : q11EdgeS003G015082P04LogP1 = N3.frac (8020124549600940944281) (211784652800002085645209) := rfl
  have hBridge2 : q11EdgeS003G015082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082P04LogY = N3.frac (-89555148091) (460200665797) := rfl
  have hInt4 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89555148091 : Int) * (-89555148091 : Int) * (211784652800002085645209 : Int) = (8020124549600940944281 : Int) * 460200665797 * 460200665797 := rfl
  have hBridge8 : (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogY) = N3.frac (8020124549600940944281) (211784652800002085645209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P04LogY ^ 2) = (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogY) := pow_two q11EdgeS003G015082P04LogY
  have hBridge10 : (q11EdgeS003G015082P04LogY ^ 2) = N3.frac (8020124549600940944281) (211784652800002085645209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8020124549600940944281 : Int) * (211784652800002085645209 : Int) = (8020124549600940944281 : Int) * 1 * 211784652800002085645209 := rfl
  have hBridge15 : (q11EdgeS003G015082P04LogP0 * (q11EdgeS003G015082P04LogY ^ 2)) = N3.frac (8020124549600940944281) (211784652800002085645209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8020124549600940944281 : Int) * 211784652800002085645209 = (8020124549600940944281 : Int) * 211784652800002085645209 := rfl
  have hBridge19 : (q11EdgeS003G015082P04LogP0 * (q11EdgeS003G015082P04LogY ^ 2)) = q11EdgeS003G015082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P04LogY ^ 2) 0 q11EdgeS003G015082P04LogP0 q11EdgeS003G015082P04LogP1 q11EdgeS003G015082P04LogP0_exact hBridge19
theorem q11EdgeS003G015082P04LogP2_exact : (q11EdgeS003G015082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G015082P04LogP2 := by
  have hBridge1 : q11EdgeS003G015082P04LogP2 = N3.frac (64322397791111695840815708527051339946606961) (44852739161617431255292904101220315937824653681) := rfl
  have hBridge2 : q11EdgeS003G015082P04LogP1 = N3.frac (8020124549600940944281) (211784652800002085645209) := rfl
  have hBridge3 : q11EdgeS003G015082P04LogY = N3.frac (-89555148091) (460200665797) := rfl
  have hInt4 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89555148091 : Int) * (-89555148091 : Int) * (211784652800002085645209 : Int) = (8020124549600940944281 : Int) * 460200665797 * 460200665797 := rfl
  have hBridge8 : (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogY) = N3.frac (8020124549600940944281) (211784652800002085645209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P04LogY ^ 2) = (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogY) := pow_two q11EdgeS003G015082P04LogY
  have hBridge10 : (q11EdgeS003G015082P04LogY ^ 2) = N3.frac (8020124549600940944281) (211784652800002085645209) := hBridge9.trans hBridge8
  have hInt11 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44852739161617431255292904101220315937824653681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8020124549600940944281 : Int) * (8020124549600940944281 : Int) * (44852739161617431255292904101220315937824653681 : Int) = (64322397791111695840815708527051339946606961 : Int) * 211784652800002085645209 * 211784652800002085645209 := rfl
  have hBridge15 : (q11EdgeS003G015082P04LogP1 * (q11EdgeS003G015082P04LogY ^ 2)) = N3.frac (64322397791111695840815708527051339946606961) (44852739161617431255292904101220315937824653681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44852739161617431255292904101220315937824653681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44852739161617431255292904101220315937824653681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64322397791111695840815708527051339946606961 : Int) * 44852739161617431255292904101220315937824653681 = (64322397791111695840815708527051339946606961 : Int) * 44852739161617431255292904101220315937824653681 := rfl
  have hBridge19 : (q11EdgeS003G015082P04LogP1 * (q11EdgeS003G015082P04LogY ^ 2)) = q11EdgeS003G015082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P04LogY ^ 2) 1 q11EdgeS003G015082P04LogP1 q11EdgeS003G015082P04LogP2 q11EdgeS003G015082P04LogP1_exact hBridge19
theorem q11EdgeS003G015082P04LogP3_exact : (q11EdgeS003G015082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G015082P04LogP3 := by
  have hBridge1 : q11EdgeS003G015082P04LogP3 = N3.frac (515873641613692248280956031229956134232671133030465912265307740041) (9499121790472204311730618811452829155699831073713816147130831861864329) := rfl
  have hBridge2 : q11EdgeS003G015082P04LogP2 = N3.frac (64322397791111695840815708527051339946606961) (44852739161617431255292904101220315937824653681) := rfl
  have hBridge3 : q11EdgeS003G015082P04LogY = N3.frac (-89555148091) (460200665797) := rfl
  have hInt4 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89555148091 : Int) * (-89555148091 : Int) * (211784652800002085645209 : Int) = (8020124549600940944281 : Int) * 460200665797 * 460200665797 := rfl
  have hBridge8 : (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogY) = N3.frac (8020124549600940944281) (211784652800002085645209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P04LogY ^ 2) = (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogY) := pow_two q11EdgeS003G015082P04LogY
  have hBridge10 : (q11EdgeS003G015082P04LogY ^ 2) = N3.frac (8020124549600940944281) (211784652800002085645209) := hBridge9.trans hBridge8
  have hInt11 : (44852739161617431255292904101220315937824653681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9499121790472204311730618811452829155699831073713816147130831861864329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64322397791111695840815708527051339946606961 : Int) * (8020124549600940944281 : Int) * (9499121790472204311730618811452829155699831073713816147130831861864329 : Int) = (515873641613692248280956031229956134232671133030465912265307740041 : Int) * 44852739161617431255292904101220315937824653681 * 211784652800002085645209 := rfl
  have hBridge15 : (q11EdgeS003G015082P04LogP2 * (q11EdgeS003G015082P04LogY ^ 2)) = N3.frac (515873641613692248280956031229956134232671133030465912265307740041) (9499121790472204311730618811452829155699831073713816147130831861864329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9499121790472204311730618811452829155699831073713816147130831861864329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9499121790472204311730618811452829155699831073713816147130831861864329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (515873641613692248280956031229956134232671133030465912265307740041 : Int) * 9499121790472204311730618811452829155699831073713816147130831861864329 = (515873641613692248280956031229956134232671133030465912265307740041 : Int) * 9499121790472204311730618811452829155699831073713816147130831861864329 := rfl
  have hBridge19 : (q11EdgeS003G015082P04LogP2 * (q11EdgeS003G015082P04LogY ^ 2)) = q11EdgeS003G015082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P04LogY ^ 2) 2 q11EdgeS003G015082P04LogP2 q11EdgeS003G015082P04LogP3 q11EdgeS003G015082P04LogP2_exact hBridge19
theorem q11EdgeS003G015082P04LogP4_exact : (q11EdgeS003G015082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G015082P04LogP4 := by
  have hBridge1 : q11EdgeS003G015082P04LogP4 = N3.frac (4137370857598010768290108911557869472749356997021274207910933161400630499606296613655521) (2011768210300089950008384077967456516425228576832589840150857942586598848228540081887586849761) := rfl
  have hBridge2 : q11EdgeS003G015082P04LogP3 = N3.frac (515873641613692248280956031229956134232671133030465912265307740041) (9499121790472204311730618811452829155699831073713816147130831861864329) := rfl
  have hBridge3 : q11EdgeS003G015082P04LogY = N3.frac (-89555148091) (460200665797) := rfl
  have hInt4 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89555148091 : Int) * (-89555148091 : Int) * (211784652800002085645209 : Int) = (8020124549600940944281 : Int) * 460200665797 * 460200665797 := rfl
  have hBridge8 : (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogY) = N3.frac (8020124549600940944281) (211784652800002085645209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P04LogY ^ 2) = (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogY) := pow_two q11EdgeS003G015082P04LogY
  have hBridge10 : (q11EdgeS003G015082P04LogY ^ 2) = N3.frac (8020124549600940944281) (211784652800002085645209) := hBridge9.trans hBridge8
  have hInt11 : (9499121790472204311730618811452829155699831073713816147130831861864329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2011768210300089950008384077967456516425228576832589840150857942586598848228540081887586849761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (515873641613692248280956031229956134232671133030465912265307740041 : Int) * (8020124549600940944281 : Int) * (2011768210300089950008384077967456516425228576832589840150857942586598848228540081887586849761 : Int) = (4137370857598010768290108911557869472749356997021274207910933161400630499606296613655521 : Int) * 9499121790472204311730618811452829155699831073713816147130831861864329 * 211784652800002085645209 := rfl
  have hBridge15 : (q11EdgeS003G015082P04LogP3 * (q11EdgeS003G015082P04LogY ^ 2)) = N3.frac (4137370857598010768290108911557869472749356997021274207910933161400630499606296613655521) (2011768210300089950008384077967456516425228576832589840150857942586598848228540081887586849761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2011768210300089950008384077967456516425228576832589840150857942586598848228540081887586849761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2011768210300089950008384077967456516425228576832589840150857942586598848228540081887586849761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4137370857598010768290108911557869472749356997021274207910933161400630499606296613655521 : Int) * 2011768210300089950008384077967456516425228576832589840150857942586598848228540081887586849761 = (4137370857598010768290108911557869472749356997021274207910933161400630499606296613655521 : Int) * 2011768210300089950008384077967456516425228576832589840150857942586598848228540081887586849761 := rfl
  have hBridge19 : (q11EdgeS003G015082P04LogP3 * (q11EdgeS003G015082P04LogY ^ 2)) = q11EdgeS003G015082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P04LogY ^ 2) 3 q11EdgeS003G015082P04LogP3 q11EdgeS003G015082P04LogP4 q11EdgeS003G015082P04LogP3_exact hBridge19
theorem q11EdgeS003G015082P04LogP5_exact : (q11EdgeS003G015082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G015082P04LogP5 := by
  have hBridge1 : q11EdgeS003G015082P04LogP5 = N3.frac (33182229585825304886335492610072403133598723771505783341152544079995202388326565779136389287228550428989025401) (426061631932486129706024409928442412065976576013269561128944949772220343717666451630401562379238001293989775432445049) := rfl
  have hBridge2 : q11EdgeS003G015082P04LogP4 = N3.frac (4137370857598010768290108911557869472749356997021274207910933161400630499606296613655521) (2011768210300089950008384077967456516425228576832589840150857942586598848228540081887586849761) := rfl
  have hBridge3 : q11EdgeS003G015082P04LogY = N3.frac (-89555148091) (460200665797) := rfl
  have hInt4 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89555148091 : Int) * (-89555148091 : Int) * (211784652800002085645209 : Int) = (8020124549600940944281 : Int) * 460200665797 * 460200665797 := rfl
  have hBridge8 : (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogY) = N3.frac (8020124549600940944281) (211784652800002085645209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P04LogY ^ 2) = (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogY) := pow_two q11EdgeS003G015082P04LogY
  have hBridge10 : (q11EdgeS003G015082P04LogY ^ 2) = N3.frac (8020124549600940944281) (211784652800002085645209) := hBridge9.trans hBridge8
  have hInt11 : (2011768210300089950008384077967456516425228576832589840150857942586598848228540081887586849761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (426061631932486129706024409928442412065976576013269561128944949772220343717666451630401562379238001293989775432445049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4137370857598010768290108911557869472749356997021274207910933161400630499606296613655521 : Int) * (8020124549600940944281 : Int) * (426061631932486129706024409928442412065976576013269561128944949772220343717666451630401562379238001293989775432445049 : Int) = (33182229585825304886335492610072403133598723771505783341152544079995202388326565779136389287228550428989025401 : Int) * 2011768210300089950008384077967456516425228576832589840150857942586598848228540081887586849761 * 211784652800002085645209 := rfl
  have hBridge15 : (q11EdgeS003G015082P04LogP4 * (q11EdgeS003G015082P04LogY ^ 2)) = N3.frac (33182229585825304886335492610072403133598723771505783341152544079995202388326565779136389287228550428989025401) (426061631932486129706024409928442412065976576013269561128944949772220343717666451630401562379238001293989775432445049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (426061631932486129706024409928442412065976576013269561128944949772220343717666451630401562379238001293989775432445049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (426061631932486129706024409928442412065976576013269561128944949772220343717666451630401562379238001293989775432445049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33182229585825304886335492610072403133598723771505783341152544079995202388326565779136389287228550428989025401 : Int) * 426061631932486129706024409928442412065976576013269561128944949772220343717666451630401562379238001293989775432445049 = (33182229585825304886335492610072403133598723771505783341152544079995202388326565779136389287228550428989025401 : Int) * 426061631932486129706024409928442412065976576013269561128944949772220343717666451630401562379238001293989775432445049 := rfl
  have hBridge19 : (q11EdgeS003G015082P04LogP4 * (q11EdgeS003G015082P04LogY ^ 2)) = q11EdgeS003G015082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P04LogY ^ 2) 4 q11EdgeS003G015082P04LogP4 q11EdgeS003G015082P04LogP5 q11EdgeS003G015082P04LogP4_exact hBridge19
theorem q11EdgeS003G015082P04LogP6_exact : (q11EdgeS003G015082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G015082P04LogP6 := by
  have hBridge1 : q11EdgeS003G015082P04LogP6 = N3.frac (266125614111772190524963733183148939342061858505807120130837927852058951483139114559305740632434391736175301498404161709662834681681) (90233314790223856634007524436127929406576384151852660004339650517803718696008367861753755897347965009870897689088814103119612864919602620241) := rfl
  have hBridge2 : q11EdgeS003G015082P04LogP5 = N3.frac (33182229585825304886335492610072403133598723771505783341152544079995202388326565779136389287228550428989025401) (426061631932486129706024409928442412065976576013269561128944949772220343717666451630401562379238001293989775432445049) := rfl
  have hBridge3 : q11EdgeS003G015082P04LogY = N3.frac (-89555148091) (460200665797) := rfl
  have hInt4 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89555148091 : Int) * (-89555148091 : Int) * (211784652800002085645209 : Int) = (8020124549600940944281 : Int) * 460200665797 * 460200665797 := rfl
  have hBridge8 : (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogY) = N3.frac (8020124549600940944281) (211784652800002085645209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P04LogY ^ 2) = (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogY) := pow_two q11EdgeS003G015082P04LogY
  have hBridge10 : (q11EdgeS003G015082P04LogY ^ 2) = N3.frac (8020124549600940944281) (211784652800002085645209) := hBridge9.trans hBridge8
  have hInt11 : (426061631932486129706024409928442412065976576013269561128944949772220343717666451630401562379238001293989775432445049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (90233314790223856634007524436127929406576384151852660004339650517803718696008367861753755897347965009870897689088814103119612864919602620241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33182229585825304886335492610072403133598723771505783341152544079995202388326565779136389287228550428989025401 : Int) * (8020124549600940944281 : Int) * (90233314790223856634007524436127929406576384151852660004339650517803718696008367861753755897347965009870897689088814103119612864919602620241 : Int) = (266125614111772190524963733183148939342061858505807120130837927852058951483139114559305740632434391736175301498404161709662834681681 : Int) * 426061631932486129706024409928442412065976576013269561128944949772220343717666451630401562379238001293989775432445049 * 211784652800002085645209 := rfl
  have hBridge15 : (q11EdgeS003G015082P04LogP5 * (q11EdgeS003G015082P04LogY ^ 2)) = N3.frac (266125614111772190524963733183148939342061858505807120130837927852058951483139114559305740632434391736175301498404161709662834681681) (90233314790223856634007524436127929406576384151852660004339650517803718696008367861753755897347965009870897689088814103119612864919602620241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (90233314790223856634007524436127929406576384151852660004339650517803718696008367861753755897347965009870897689088814103119612864919602620241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (90233314790223856634007524436127929406576384151852660004339650517803718696008367861753755897347965009870897689088814103119612864919602620241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (266125614111772190524963733183148939342061858505807120130837927852058951483139114559305740632434391736175301498404161709662834681681 : Int) * 90233314790223856634007524436127929406576384151852660004339650517803718696008367861753755897347965009870897689088814103119612864919602620241 = (266125614111772190524963733183148939342061858505807120130837927852058951483139114559305740632434391736175301498404161709662834681681 : Int) * 90233314790223856634007524436127929406576384151852660004339650517803718696008367861753755897347965009870897689088814103119612864919602620241 := rfl
  have hBridge19 : (q11EdgeS003G015082P04LogP5 * (q11EdgeS003G015082P04LogY ^ 2)) = q11EdgeS003G015082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P04LogY ^ 2) 5 q11EdgeS003G015082P04LogP5 q11EdgeS003G015082P04LogP6 q11EdgeS003G015082P04LogP5_exact hBridge19
def q11EdgeS003G015082P04LogPositive : QI := ⟨((136348551723 : Rat) / 137438953472), ((1090788416411 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G015082P04LogPositive_exact : logPos q11EdgeS003G015082P04LogArgument q11EdgeS003G015082P04LogK = q11EdgeS003G015082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G015082P04LogArgument q11EdgeS003G015082P04LogK q11EdgeS003G015082P04LogDown q11EdgeS003G015082P04LogUp q11EdgeS003G015082P04LogY q11EdgeS003G015082P04LogH0 q11EdgeS003G015082P04LogP6 q11EdgeS003G015082P04LogPositive
    q11EdgeS003G015082P04LogDown_exact q11EdgeS003G015082P04LogUp_exact q11EdgeS003G015082P04LogY_exact q11EdgeS003G015082P04LogH0_exact q11EdgeS003G015082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P04LogDown = N3.frac (185322758853) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G015082P04LogUp = N3.frac (741291035413) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G015082P04LogY = N3.frac (-89555148091) (460200665797) := rfl
  have hBridge7 : q11EdgeS003G015082P04LogH0 = N3.frac (1495374282799486736664038434347023489719106495660490945914560395646835783082110323123796837996510688433397763448146334732) (1476303554646064439431374580402052957808608835885979029311794250960743490981714254899341413644059674483674571873422094785) := rfl
  have hBridge8 : q11EdgeS003G015082P04LogP6 = N3.frac (266125614111772190524963733183148939342061858505807120130837927852058951483139114559305740632434391736175301498404161709662834681681) (90233314790223856634007524436127929406576384151852660004339650517803718696008367861753755897347965009870897689088814103119612864919602620241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (185322758853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185322758852 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G015082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (460200665797 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 460200665796 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-89555148091 : Int) * 1 < (0 : Int) * 460200665797 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89555148090 rfl
  have hBridge16 : q11EdgeS003G015082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G015082P04LogY) = N3.frac (89555148091) (460200665797) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-89555148091) (460200665797))
  have hInt18 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1476303554646064439431374580402052957808608835885979029311794250960743490981714254899341413644059674483674571873422094785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (679395878766596627712084161991926279129174936373064655666467492996811061459918965257082687775811442171386130183227777628867441568645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-89555148091 : Int) * (1495374282799486736664038434347023489719106495660490945914560395646835783082110323123796837996510688433397763448146334732 : Int) * (679395878766596627712084161991926279129174936373064655666467492996811061459918965257082687775811442171386130183227777628867441568645 : Int) = (-133918465347580948760738281302063469506850198211075315519143127665315930289476342400151487552975050443917297495906931806363116796612 : Int) * 460200665797 * 1476303554646064439431374580402052957808608835885979029311794250960743490981714254899341413644059674483674571873422094785 := rfl
  have hBridge22 : (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogH0) = N3.frac (-133918465347580948760738281302063469506850198211075315519143127665315930289476342400151487552975050443917297495906931806363116796612) (679395878766596627712084161991926279129174936373064655666467492996811061459918965257082687775811442171386130183227777628867441568645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (679395878766596627712084161991926279129174936373064655666467492996811061459918965257082687775811442171386130183227777628867441568645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (679395878766596627712084161991926279129174936373064655666467492996811061459918965257082687775811442171386130183227777628867441568645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-133918465347580948760738281302063469506850198211075315519143127665315930289476342400151487552975050443917297495906931806363116796612 : Int) * (679395878766596627712084161991926279129174936373064655666467492996811061459918965257082687775811442171386130183227777628867441568645 : Int) = (-267836930695161897521476562604126939013700396422150631038286255330631860578952684800302975105950100887834594991813863612726233593224 : Int) * 1 * 679395878766596627712084161991926279129174936373064655666467492996811061459918965257082687775811442171386130183227777628867441568645 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogH0)) = N3.frac (-267836930695161897521476562604126939013700396422150631038286255330631860578952684800302975105950100887834594991813863612726233593224) (679395878766596627712084161991926279129174936373064655666467492996811061459918965257082687775811442171386130183227777628867441568645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (90233314790223856634007524436127929406576384151852660004339650517803718696008367861753755897347965009870897689088814103119612864919602620241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41525431543531306209643338097813820113573467097019433285042580077619567146065547536262375716024948684125646793532740952520809255164887750711573948597077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (89555148091 : Int) * (266125614111772190524963733183148939342061858505807120130837927852058951483139114559305740632434391736175301498404161709662834681681 : Int) * (41525431543531306209643338097813820113573467097019433285042580077619567146065547536262375716024948684125646793532740952520809255164887750711573948597077 : Int) = (23832918782588077948918594157621114088487925843770244626799417924710712939334707493913239804484097949774685727626158902079566905596792799820971 : Int) * 460200665797 * 90233314790223856634007524436127929406576384151852660004339650517803718696008367861753755897347965009870897689088814103119612864919602620241 := rfl
  have hBridge32 : ((-q11EdgeS003G015082P04LogY) * q11EdgeS003G015082P04LogP6) = N3.frac (23832918782588077948918594157621114088487925843770244626799417924710712939334707493913239804484097949774685727626158902079566905596792799820971) (41525431543531306209643338097813820113573467097019433285042580077619567146065547536262375716024948684125646793532740952520809255164887750711573948597077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (460200665797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-89555148091 : Int) * (-89555148091 : Int) * (211784652800002085645209 : Int) = (8020124549600940944281 : Int) * 460200665797 * 460200665797 := rfl
  have hBridge37 : (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogY) = N3.frac (8020124549600940944281) (211784652800002085645209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G015082P04LogY ^ 2) = (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogY) := pow_two q11EdgeS003G015082P04LogY
  have hBridge39 : (q11EdgeS003G015082P04LogY ^ 2) = N3.frac (8020124549600940944281) (211784652800002085645209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 211784652800002085645209 - (8020124549600940944281 : Int) * 1) * (211784652800002085645209 : Int) = (203764528250401144700928 : Int) * 1 * 211784652800002085645209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G015082P04LogY ^ 2)) = N3.frac (203764528250401144700928) (211784652800002085645209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (41525431543531306209643338097813820113573467097019433285042580077619567146065547536262375716024948684125646793532740952520809255164887750711573948597077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (211784652800002085645209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (39952894872191137015986507429241389879823367530670471081315210535292212726048653375626163136005029706327920562153204971703791051578072881832225285341184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (203764528250401144700928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (23832918782588077948918594157621114088487925843770244626799417924710712939334707493913239804484097949774685727626158902079566905596792799820971 : Int) * 211784652800002085645209 * (39952894872191137015986507429241389879823367530670471081315210535292212726048653375626163136005029706327920562153204971703791051578072881832225285341184 : Int) = (23832918782588077948918594157621114088487925843770244626799417924710712939334707493913239804484097949774685727626158902079566905596792799820971 : Int) * 41525431543531306209643338097813820113573467097019433285042580077619567146065547536262375716024948684125646793532740952520809255164887750711573948597077 * (203764528250401144700928 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G015082P04LogY) * q11EdgeS003G015082P04LogP6) / ((1 : Rat) - (q11EdgeS003G015082P04LogY ^ 2))) = N3.frac (23832918782588077948918594157621114088487925843770244626799417924710712939334707493913239804484097949774685727626158902079566905596792799820971) (39952894872191137015986507429241389879823367530670471081315210535292212726048653375626163136005029706327920562153204971703791051578072881832225285341184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (39952894872191137015986507429241389879823367530670471081315210535292212726048653375626163136005029706327920562153204971703791051578072881832225285341184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (19976447436095568507993253714620694939911683765335235540657605267646106363024326687813081568002514853163960281076602485851895525789036440916112642670592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (23832918782588077948918594157621114088487925843770244626799417924710712939334707493913239804484097949774685727626158902079566905596792799820971 : Int) * (19976447436095568507993253714620694939911683765335235540657605267646106363024326687813081568002514853163960281076602485851895525789036440916112642670592 : Int) = (23832918782588077948918594157621114088487925843770244626799417924710712939334707493913239804484097949774685727626158902079566905596792799820971 : Int) * 1 * 39952894872191137015986507429241389879823367530670471081315210535292212726048653375626163136005029706327920562153204971703791051578072881832225285341184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G015082P04LogY) * q11EdgeS003G015082P04LogP6) / ((1 : Rat) - (q11EdgeS003G015082P04LogY ^ 2)))) = N3.frac (23832918782588077948918594157621114088487925843770244626799417924710712939334707493913239804484097949774685727626158902079566905596792799820971) (19976447436095568507993253714620694939911683765335235540657605267646106363024326687813081568002514853163960281076602485851895525789036440916112642670592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G015082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G015082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G015082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G015082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((741291035413 : Int) * 274877906944 - (185322758853 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G015082P04LogUp - q11EdgeS003G015082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (741291035412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (185322758853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (741291035412 : Int) = (1 : Int) * 1099511627776 * (185322758853 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G015082P04LogUp - q11EdgeS003G015082P04LogDown) / q11EdgeS003G015082P04LogDown) = N3.frac (1) (741291035412) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (679395878766596627712084161991926279129174936373064655666467492996811061459918965257082687775811442171386130183227777628867441568645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (19976447436095568507993253714620694939911683765335235540657605267646106363024326687813081568002514853163960281076602485851895525789036440916112642670592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (23072796788690381626732208040386902655597994748962197049459534084131252849293097324424109211042904655404374124643475871158939332286337089258110102284533760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-267836930695161897521476562604126939013700396422150631038286255330631860578952684800302975105950100887834594991813863612726233593224 : Int) * 19976447436095568507993253714620694939911683765335235540657605267646106363024326687813081568002514853163960281076602485851895525789036440916112642670592 - (23832918782588077948918594157621114088487925843770244626799417924710712939334707493913239804484097949774685727626158902079566905596792799820971 : Int) * 679395878766596627712084161991926279129174936373064655666467492996811061459918965257082687775811442171386130183227777628867441568645) * (23072796788690381626732208040386902655597994748962197049459534084131252849293097324424109211042904655404374124643475871158939332286337089258110102284533760 : Int) = (-9095944332716196189105846731830861407286716027804672703683560070957939146257927621743902713338308018146164364468213076531301009143526776492211301841106817 : Int) * 679395878766596627712084161991926279129174936373064655666467492996811061459918965257082687775811442171386130183227777628867441568645 * 19976447436095568507993253714620694939911683765335235540657605267646106363024326687813081568002514853163960281076602485851895525789036440916112642670592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082P04LogY) * q11EdgeS003G015082P04LogP6) / ((1 : Rat) - (q11EdgeS003G015082P04LogY ^ 2))))) = N3.frac (-9095944332716196189105846731830861407286716027804672703683560070957939146257927621743902713338308018146164364468213076531301009143526776492211301841106817) (23072796788690381626732208040386902655597994748962197049459534084131252849293097324424109211042904655404374124643475871158939332286337089258110102284533760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G015082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (23072796788690381626732208040386902655597994748962197049459534084131252849293097324424109211042904655404374124643475871158939332286337089258110102284533760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2200393370503461992905827335394563928184318041702480034776643188870549473695096714441691323379793611088216221298549258342641766766198834348498354176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-9095944332716196189105846731830861407286716027804672703683560070957939146257927621743902713338308018146164364468213076531301009143526776492211301841106817 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 23072796788690381626732208040386902655597994748962197049459534084131252849293097324424109211042904655404374124643475871158939332286337089258110102284533760) * (2200393370503461992905827335394563928184318041702480034776643188870549473695096714441691323379793611088216221298549258342641766766198834348498354176000000000000000000000 : Int) = (2182936072417297393817733566025629999312012233710994075101431885823485251347550140257921470265238356655378437511504993000971078277599340153725825899825731860954966510159 : Int) * 23072796788690381626732208040386902655597994748962197049459534084131252849293097324424109211042904655404374124643475871158939332286337089258110102284533760 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082P04LogY) * q11EdgeS003G015082P04LogP6) / ((1 : Rat) - (q11EdgeS003G015082P04LogY ^ 2))))) + ((q11EdgeS003G015082P04LogK : Rat) * L2.lo)) = N3.frac (2182936072417297393817733566025629999312012233710994075101431885823485251347550140257921470265238356655378437511504993000971078277599340153725825899825731860954966510159) (2200393370503461992905827335394563928184318041702480034776643188870549473695096714441691323379793611088216221298549258342641766766198834348498354176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (679395878766596627712084161991926279129174936373064655666467492996811061459918965257082687775811442171386130183227777628867441568645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19976447436095568507993253714620694939911683765335235540657605267646106363024326687813081568002514853163960281076602485851895525789036440916112642670592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (23072796788690381626732208040386902655597994748962197049459534084131252849293097324424109211042904655404374124643475871158939332286337089258110102284533760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-267836930695161897521476562604126939013700396422150631038286255330631860578952684800302975105950100887834594991813863612726233593224 : Int) * 19976447436095568507993253714620694939911683765335235540657605267646106363024326687813081568002514853163960281076602485851895525789036440916112642670592 + (23832918782588077948918594157621114088487925843770244626799417924710712939334707493913239804484097949774685727626158902079566905596792799820971 : Int) * 679395878766596627712084161991926279129174936373064655666467492996811061459918965257082687775811442171386130183227777628867441568645) * (23072796788690381626732208040386902655597994748962197049459534084131252849293097324424109211042904655404374124643475871158939332286337089258110102284533760 : Int) = (-9095944277662153801327386669828908903181942483397564004574294983051283740176180731880728402398724069787898100488689045714873945339727224563619934254663807 : Int) * 679395878766596627712084161991926279129174936373064655666467492996811061459918965257082687775811442171386130183227777628867441568645 * 19976447436095568507993253714620694939911683765335235540657605267646106363024326687813081568002514853163960281076602485851895525789036440916112642670592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082P04LogY) * q11EdgeS003G015082P04LogP6) / ((1 : Rat) - (q11EdgeS003G015082P04LogY ^ 2))))) = N3.frac (-9095944277662153801327386669828908903181942483397564004574294983051283740176180731880728402398724069787898100488689045714873945339727224563619934254663807) (23072796788690381626732208040386902655597994748962197049459534084131252849293097324424109211042904655404374124643475871158939332286337089258110102284533760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (23072796788690381626732208040386902655597994748962197049459534084131252849293097324424109211042904655404374124643475871158939332286337089258110102284533760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (741291035412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (23072796788690381626732208040386902655597994748962197049459534084131252849293097324424109211042904655404374124643475871158939332286337089258110102284533760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-9095944277662153801327386669828908903181942483397564004574294983051283740176180731880728402398724069787898100488689045714873945339727224563619934254663807 : Int) * 741291035412 + (1 : Int) * 23072796788690381626732208040386902655597994748962197049459534084131252849293097324424109211042904655404374124643475871158939332286337089258110102284533760) * (23072796788690381626732208040386902655597994748962197049459534084131252849293097324424109211042904655404374124643475871158939332286337089258110102284533760 : Int) = (-9095944277631028648470429727607604489531223661158601084988319585169886631202650998107273490712437879106672616499476260049541019551623266301683707971635327 : Int) * 23072796788690381626732208040386902655597994748962197049459534084131252849293097324424109211042904655404374124643475871158939332286337089258110102284533760 * 741291035412 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082P04LogY) * q11EdgeS003G015082P04LogP6) / ((1 : Rat) - (q11EdgeS003G015082P04LogY ^ 2))))) + ((q11EdgeS003G015082P04LogUp - q11EdgeS003G015082P04LogDown) / q11EdgeS003G015082P04LogDown)) = N3.frac (-9095944277631028648470429727607604489531223661158601084988319585169886631202650998107273490712437879106672616499476260049541019551623266301683707971635327) (23072796788690381626732208040386902655597994748962197049459534084131252849293097324424109211042904655404374124643475871158939332286337089258110102284533760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G015082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (23072796788690381626732208040386902655597994748962197049459534084131252849293097324424109211042904655404374124643475871158939332286337089258110102284533760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2200393370503461992905827335394563928184318041702480034776643188870549473695096714441691323379793611088216221298549258342641766766198834348498354176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-9095944277631028648470429727607604489531223661158601084988319585169886631202650998107273490712437879106672616499476260049541019551623266301683707971635327 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 23072796788690381626732208040386902655597994748962197049459534084131252849293097324424109211042904655404374124643475871158939332286337089258110102284533760) * (2200393370503461992905827335394563928184318041702480034776643188870549473695096714441691323379793611088216221298549258342641766766198834348498354176000000000000000000000 : Int) = (2182936077670628343666057635792689104327667444466041436857416809690327226478985123683528362691200455128769013529916879768603442344790508169477232811107714681324326499761 : Int) * 23072796788690381626732208040386902655597994748962197049459534084131252849293097324424109211042904655404374124643475871158939332286337089258110102284533760 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082P04LogY) * q11EdgeS003G015082P04LogP6) / ((1 : Rat) - (q11EdgeS003G015082P04LogY ^ 2))))) + ((q11EdgeS003G015082P04LogUp - q11EdgeS003G015082P04LogDown) / q11EdgeS003G015082P04LogDown)) + ((q11EdgeS003G015082P04LogK : Rat) * L2.hi)) = N3.frac (2182936077670628343666057635792689104327667444466041436857416809690327226478985123683528362691200455128769013529916879768603442344790508169477232811107714681324326499761) (2200393370503461992905827335394563928184318041702480034776643188870549473695096714441691323379793611088216221298549258342641766766198834348498354176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2200393370503461992905827335394563928184318041702480034776643188870549473695096714441691323379793611088216221298549258342641766766198834348498354176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1090788413784 : Int) * 2200393370503461992905827335394563928184318041702480034776643188870549473695096714441691323379793611088216221298549258342641766766198834348498354176000000000000000000000 ≤ (2182936072417297393817733566025629999312012233710994075101431885823485251347550140257921470265238356655378437511504993000971078277599340153725825899825731860954966510159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2190151892939892170689864478891963305179476668923184369915463994302773820441860462110541158573622769303491374089355886651851183818306092353697991185100925416488130576384 rfl
  have hInt115 : (2182936072417297393817733566025629999312012233710994075101431885823485251347550140257921470265238356655378437511504993000971078277599340153725825899825731860954966510159 : Int) * 1099511627776 < ((1090788413784 : Int)+1) * 2200393370503461992905827335394563928184318041702480034776643188870549473695096714441691323379793611088216221298549258342641766766198834348498354176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10241477563569822215962856502600623004841372779295664861179194567775653253236252331150164806170841784724847209193371690790582947892741994800362990899074583511869423615 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082P04LogY) * q11EdgeS003G015082P04LogP6) / ((1 : Rat) - (q11EdgeS003G015082P04LogY ^ 2))))) + ((q11EdgeS003G015082P04LogK : Rat) * L2.lo))) = N3.frac (1090788413784) 1099511627776 := root129_rdn_cert (1090788413784 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2200393370503461992905827335394563928184318041702480034776643188870549473695096714441691323379793611088216221298549258342641766766198834348498354176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1090788416411 : Int)-1) * 2200393370503461992905827335394563928184318041702480034776643188870549473695096714441691323379793611088216221298549258342641766766198834348498354176000000000000000000000 < (2182936077670628343666057635792689104327667444466041436857416809690327226478985123683528362691200455128769013529916879768603442344790508169477232811107714681324326499761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55624864619717055127427432931874633618765890507926397397302369566846070118503230183638418594076911470016810405859163930984636949704513982809274774283337139109584961535 rfl
  have hInt119 : (2182936077670628343666057635792689104327667444466041436857416809690327226478985123683528362691200455128769013529916879768603442344790508169477232811107714681324326499761 : Int) * 1099511627776 ≤ (1090788416411 : Int) * 2200393370503461992905827335394563928184318041702480034776643188870549473695096714441691323379793611088216221298549258342641766766198834348498354176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2144768505883744937778399902462689294565552151194553637379340819303703403576593484258052904785716699618199410892690094411657129816494320365689079401716662860890415038464 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082P04LogY) * q11EdgeS003G015082P04LogP6) / ((1 : Rat) - (q11EdgeS003G015082P04LogY ^ 2))))) + ((q11EdgeS003G015082P04LogUp - q11EdgeS003G015082P04LogDown) / q11EdgeS003G015082P04LogDown)) + ((q11EdgeS003G015082P04LogK : Rat) * L2.hi))) = N3.frac (1090788416411) 1099511627776 := root129_rup_cert (1090788416411 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G015082P04LogPositive.lo = N3.frac (136348551723) (137438953472) := rfl
  have hBridge122 : q11EdgeS003G015082P04LogPositive.hi = N3.frac (1090788416411) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1090788413784 : Int) * 137438953472 = (136348551723 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082P04LogY) * q11EdgeS003G015082P04LogP6) / ((1 : Rat) - (q11EdgeS003G015082P04LogY ^ 2))))) + ((q11EdgeS003G015082P04LogK : Rat) * L2.lo))) = q11EdgeS003G015082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1090788416411 : Int) * 1099511627776 = (1090788416411 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G015082P04LogY * q11EdgeS003G015082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082P04LogY) * q11EdgeS003G015082P04LogP6) / ((1 : Rat) - (q11EdgeS003G015082P04LogY ^ 2))))) + ((q11EdgeS003G015082P04LogUp - q11EdgeS003G015082P04LogDown) / q11EdgeS003G015082P04LogDown)) + ((q11EdgeS003G015082P04LogK : Rat) * L2.hi))) = q11EdgeS003G015082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G015082P04LogValue : QI := ⟨((136348551723 : Rat) / 137438953472), ((1090788416411 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G015082P04LogValue_exact : logI q11EdgeS003G015082P04LogArgument = q11EdgeS003G015082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G015082P04LogArgument q11EdgeS003G015082P04LogK q11EdgeS003G015082P04LogPositive q11EdgeS003G015082P04LogValue q11EdgeS003G015082P04LogK_exact q11EdgeS003G015082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P04LogArgument = N3.frac (69434623368351068713037235687621118865073161) (25747031906735761170500941393434354025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25747031906735761170500941393434354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25747031906735761170500941393434354024999999 rfl
  have hInt7 : (0 : Int) * 25747031906735761170500941393434354025000000 < (69434623368351068713037235687621118865073161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69434623368351068713037235687621118865073160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G015082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082P04LogPositive.lo = N3.frac (136348551723) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G015082P04LogPositive.hi = N3.frac (1090788416411) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G015082P04LogValue.lo = N3.frac (136348551723) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G015082P04LogValue.hi = N3.frac (1090788416411) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (136348551723 : Int) * 137438953472 = (136348551723 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G015082P04LogPositive.lo = q11EdgeS003G015082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1090788416411 : Int) * 1099511627776 = (1090788416411 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G015082P04LogPositive.hi = q11EdgeS003G015082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G015082P04AtanMagnitude : Rat := ((8215247182057279088131 : Rat) / 1394394888850000000000)
def q11EdgeS003G015082P04AtanReduced : Rat := ((1394394888850000000000 : Rat) / 8215247182057279088131)
def q11EdgeS003G015082P04AtanRatio : Rat := ((-2637667626657279088131 : Rat) / 34255383617079116352524)
def q11EdgeS003G015082P04AtanDown : Rat := ((-84662494461 : Rat) / 1099511627776)
def q11EdgeS003G015082P04AtanUp : Rat := ((-21165623615 : Rat) / 274877906944)
def q11EdgeS003G015082P04AtanIndex : Nat := 1
theorem q11EdgeS003G015082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G015082P04AtanArgument = q11EdgeS003G015082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G015082P04AtanArgument = N3.frac (8215247182057279088131) (1394394888850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt5 : (0 : Int) * 1394394888850000000000 ≤ (8215247182057279088131 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8215247182057279088131 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G015082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G015082P04AtanMagnitude = N3.frac (8215247182057279088131) (1394394888850000000000) := rfl
  have hInt8 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8215247182057279088131 : Int) * 1394394888850000000000 = (8215247182057279088131 : Int) * 1394394888850000000000 := rfl
  have hBridge11 : q11EdgeS003G015082P04AtanArgument = q11EdgeS003G015082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G015082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G015082P04AtanMagnitude = q11EdgeS003G015082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G015082P04AtanMagnitude = N3.frac (8215247182057279088131) (1394394888850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt5 : (1 : Int) * 1394394888850000000000 < (8215247182057279088131 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6820852293207279088130 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G015082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8215247182057279088131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8215247182057279088131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1394394888850000000000 * (8215247182057279088131 : Int) = (1394394888850000000000 : Int) * 1 * (8215247182057279088131 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G015082P04AtanMagnitude) = N3.frac (1394394888850000000000) (8215247182057279088131) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G015082P04AtanReduced = N3.frac (1394394888850000000000) (8215247182057279088131) := rfl
  have hInt14 : (8215247182057279088131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8215247182057279088131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1394394888850000000000 : Int) * 8215247182057279088131 = (1394394888850000000000 : Int) * 8215247182057279088131 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G015082P04AtanMagnitude) = q11EdgeS003G015082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G015082P04AtanIndex_exact : atIdx q11EdgeS003G015082P04AtanReduced = q11EdgeS003G015082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G015082P04AtanReduced = N3.frac (1394394888850000000000) (8215247182057279088131) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8215247182057279088131 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8215247182057279088130 rfl
  have hInt12 : (1 : Int) * 8215247182057279088131 ≤ (1394394888850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2939911928742720911869 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G015082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8215247182057279088131 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8215247182057279088130 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1394394888850000000000 : Int) * 8 < (3 : Int) * 8215247182057279088131 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13490582435371837264392 rfl
  have hBridge25 : q11EdgeS003G015082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G015082P04AtanIndex]
theorem q11EdgeS003G015082P04AtanRatio_exact : (q11EdgeS003G015082P04AtanReduced - (q11EdgeS003G015082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G015082P04AtanReduced * ((q11EdgeS003G015082P04AtanIndex : Rat) / 4)) = q11EdgeS003G015082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G015082P04AtanReduced = N3.frac (1394394888850000000000) (8215247182057279088131) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G015082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G015082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G015082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G015082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8215247182057279088131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32860988728229116352524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1394394888850000000000 : Int) * 4 - (1 : Int) * 8215247182057279088131) * (32860988728229116352524 : Int) = (-2637667626657279088131 : Int) * 8215247182057279088131 * 4 := rfl
  have hBridge16 : (q11EdgeS003G015082P04AtanReduced - ((q11EdgeS003G015082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2637667626657279088131) (32860988728229116352524) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8215247182057279088131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8215247182057279088131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1394394888850000000000 : Int) * (1 : Int) * (8215247182057279088131 : Int) = (348598722212500000000 : Int) * 8215247182057279088131 * 4 := rfl
  have hBridge22 : (q11EdgeS003G015082P04AtanReduced * ((q11EdgeS003G015082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (348598722212500000000) (8215247182057279088131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8215247182057279088131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8215247182057279088131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8215247182057279088131 + (348598722212500000000 : Int) * 1) * (8215247182057279088131 : Int) = (8563845904269779088131 : Int) * 1 * 8215247182057279088131 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G015082P04AtanReduced * ((q11EdgeS003G015082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8563845904269779088131) (8215247182057279088131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32860988728229116352524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8215247182057279088131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34255383617079116352524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8563845904269779088131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2637667626657279088131 : Int) * 8215247182057279088131 * (34255383617079116352524 : Int) = (-2637667626657279088131 : Int) * 32860988728229116352524 * (8563845904269779088131 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G015082P04AtanReduced - ((q11EdgeS003G015082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082P04AtanReduced * ((q11EdgeS003G015082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2637667626657279088131) (34255383617079116352524) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G015082P04AtanRatio = N3.frac (-2637667626657279088131) (34255383617079116352524) := rfl
  have hInt35 : (34255383617079116352524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34255383617079116352524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2637667626657279088131 : Int) * 34255383617079116352524 = (-2637667626657279088131 : Int) * 34255383617079116352524 := rfl
  have hBridge38 : ((q11EdgeS003G015082P04AtanReduced - ((q11EdgeS003G015082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082P04AtanReduced * ((q11EdgeS003G015082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G015082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G015082P04AtanDown_exact : rdn q11EdgeS003G015082P04AtanRatio = q11EdgeS003G015082P04AtanDown := by
  have hBridge1 : q11EdgeS003G015082P04AtanRatio = N3.frac (-2637667626657279088131) (34255383617079116352524) := rfl
  have hInt2 : 0 < (34255383617079116352524 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-84662494461 : Int) * 34255383617079116352524 ≤ (-2637667626657279088131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22387253324296901842908 rfl
  have hInt4 : (-2637667626657279088131 : Int) * 1099511627776 < ((-84662494461 : Int)+1) * 34255383617079116352524 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11868130292782214509615 rfl
  have hBridge5 : (rdn q11EdgeS003G015082P04AtanRatio) = N3.frac (-84662494461) 1099511627776 := root129_rdn_cert (-84662494461 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082P04AtanDown = N3.frac (-84662494461) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-84662494461 : Int) * 1099511627776 = (-84662494461 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G015082P04AtanRatio) = q11EdgeS003G015082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G015082P04AtanUp_exact : rup q11EdgeS003G015082P04AtanRatio = q11EdgeS003G015082P04AtanUp := by
  have hBridge1 : q11EdgeS003G015082P04AtanRatio = N3.frac (-2637667626657279088131) (34255383617079116352524) := rfl
  have hInt2 : 0 < (34255383617079116352524 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-84662494460 : Int)-1) * 34255383617079116352524 < (-2637667626657279088131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22387253324296901842907 rfl
  have hInt4 : (-2637667626657279088131 : Int) * 1099511627776 ≤ (-84662494460 : Int) * 34255383617079116352524 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11868130292782214509616 rfl
  have hBridge5 : (rup q11EdgeS003G015082P04AtanRatio) = N3.frac (-84662494460) 1099511627776 := root129_rup_cert (-84662494460 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082P04AtanUp = N3.frac (-21165623615) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-84662494460 : Int) * 274877906944 = (-21165623615 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G015082P04AtanRatio) = q11EdgeS003G015082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G015082P04AtanH0 : Rat := ((992208354817207813785519838663330702516223553294166988584516659520465311723078871526923605485900052601915577383899877767397 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G015082P04AtanH1 : Rat := ((819441888735896702550524081581727691089379597503082465160215872531714278758122578988100616350534409 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G015082P04AtanH2 : Rat := ((135473706698603682546950398941968569128966885267624092082602089224930069077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G015082P04AtanH3 : Rat := ((16002741502650797167166521774890953544553165012535 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G015082P04AtanH4 : Rat := ((13233674374045691220643247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G015082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082P04AtanP1 : Rat := ((7167737968358855680521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G015082P04AtanP2 : Rat := ((51376467583053135996734476842098190018831441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G015082P04AtanP3 : Rat := ((368253057375207893482542862880735249702970815688562014565246060761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G015082P04AtanP4 : Rat := ((2639541421312509741516441310107192704744562476499828470301204587911776762738203170136481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G015082P04AtanP5 : Rat := ((18919541264597574900645730531001311652538887637873924865044051536760745346859874527187870859594694433703186601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G015082P04AtanP6 : Rat := ((135610314266188156711734534110332395181739470899090215673061125713635348353534125343647134693280364897549508755824174513828103899121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G015082P04AtanH6_exact : hsum (-q11EdgeS003G015082P04AtanDown ^ 2) 6 0 = q11EdgeS003G015082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G015082P04AtanDown = N3.frac (-84662494461) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-84662494461 : Int) * (-84662494461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7167737968358855680521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanDown) = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P04AtanDown ^ 2) = (q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanDown) := pow_two q11EdgeS003G015082P04AtanDown
  have hBridge8 : (q11EdgeS003G015082P04AtanDown ^ 2) = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P04AtanDown ^ 2)) = N3.frac (-7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G015082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G015082P04AtanH5_exact : hsum (-q11EdgeS003G015082P04AtanDown ^ 2) 5 1 = q11EdgeS003G015082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G015082P04AtanDown = N3.frac (-84662494461) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-84662494461 : Int) * (-84662494461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7167737968358855680521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanDown) = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P04AtanDown ^ 2) = (q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanDown) := pow_two q11EdgeS003G015082P04AtanDown
  have hBridge8 : (q11EdgeS003G015082P04AtanDown ^ 2) = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P04AtanDown ^ 2)) = N3.frac (-7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7167737968358855680521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P04AtanDown ^ 2)) * q11EdgeS003G015082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082P04AtanDown ^ 2)) * q11EdgeS003G015082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082P04AtanDown ^ 2)) * q11EdgeS003G015082P04AtanH6)) = q11EdgeS003G015082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P04AtanDown ^ 2) 5 0 q11EdgeS003G015082P04AtanH6 q11EdgeS003G015082P04AtanH5 q11EdgeS003G015082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f8308954b6b3dea8 : q11EdgeS003G015082P04AtanH4 = N3.frac (13233674374045691220643247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G015082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P04AtanH4_exact : hsum (-q11EdgeS003G015082P04AtanDown ^ 2) 4 2 = q11EdgeS003G015082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G015082P04AtanDown = N3.frac (-84662494461) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-84662494461 : Int) * (-84662494461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7167737968358855680521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanDown) = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P04AtanDown ^ 2) = (q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanDown) := pow_two q11EdgeS003G015082P04AtanDown
  have hBridge8 : (q11EdgeS003G015082P04AtanDown ^ 2) = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P04AtanDown ^ 2)) = N3.frac (-7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P04AtanH4 = N3.frac (13233674374045691220643247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f8308954b6b3dea8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7167737968358855680521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7167737968358855680521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P04AtanDown ^ 2)) * q11EdgeS003G015082P04AtanH5) = N3.frac (-7167737968358855680521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7167737968358855680521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13233674374045691220643247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082P04AtanDown ^ 2)) * q11EdgeS003G015082P04AtanH5)) = N3.frac (13233674374045691220643247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13233674374045691220643247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13233674374045691220643247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082P04AtanDown ^ 2)) * q11EdgeS003G015082P04AtanH5)) = q11EdgeS003G015082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P04AtanDown ^ 2) 4 1 q11EdgeS003G015082P04AtanH5 q11EdgeS003G015082P04AtanH4 q11EdgeS003G015082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_56bfa937e37b9699 : q11EdgeS003G015082P04AtanH3 = N3.frac (16002741502650797167166521774890953544553165012535) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G015082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P04AtanH3_exact : hsum (-q11EdgeS003G015082P04AtanDown ^ 2) 3 3 = q11EdgeS003G015082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G015082P04AtanDown = N3.frac (-84662494461) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-84662494461 : Int) * (-84662494461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7167737968358855680521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanDown) = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P04AtanDown ^ 2) = (q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanDown) := pow_two q11EdgeS003G015082P04AtanDown
  have hBridge8 : (q11EdgeS003G015082P04AtanDown ^ 2) = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P04AtanDown ^ 2)) = N3.frac (-7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P04AtanH3 = N3.frac (16002741502650797167166521774890953544553165012535) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_56bfa937e37b9699
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P04AtanH4 = N3.frac (13233674374045691220643247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f8308954b6b3dea8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7167737968358855680521 : Int) * (13233674374045691220643247 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-10539501141304990439144483569737095951727565743 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P04AtanDown ^ 2)) * q11EdgeS003G015082P04AtanH4) = N3.frac (-10539501141304990439144483569737095951727565743) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-10539501141304990439144483569737095951727565743 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16002741502650797167166521774890953544553165012535 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082P04AtanDown ^ 2)) * q11EdgeS003G015082P04AtanH4)) = N3.frac (16002741502650797167166521774890953544553165012535) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16002741502650797167166521774890953544553165012535 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16002741502650797167166521774890953544553165012535 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082P04AtanDown ^ 2)) * q11EdgeS003G015082P04AtanH4)) = q11EdgeS003G015082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P04AtanDown ^ 2) 3 2 q11EdgeS003G015082P04AtanH4 q11EdgeS003G015082P04AtanH3 q11EdgeS003G015082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_831e71cb23048c85 : q11EdgeS003G015082P04AtanH2 = N3.frac (135473706698603682546950398941968569128966885267624092082602089224930069077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G015082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P04AtanH2_exact : hsum (-q11EdgeS003G015082P04AtanDown ^ 2) 2 4 = q11EdgeS003G015082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G015082P04AtanDown = N3.frac (-84662494461) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-84662494461 : Int) * (-84662494461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7167737968358855680521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanDown) = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P04AtanDown ^ 2) = (q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanDown) := pow_two q11EdgeS003G015082P04AtanDown
  have hBridge8 : (q11EdgeS003G015082P04AtanDown ^ 2) = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P04AtanDown ^ 2)) = N3.frac (-7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P04AtanH2 = N3.frac (135473706698603682546950398941968569128966885267624092082602089224930069077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_831e71cb23048c85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P04AtanH3 = N3.frac (16002741502650797167166521774890953544553165012535) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_56bfa937e37b9699
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7167737968358855680521 : Int) * (16002741502650797167166521774890953544553165012535 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-114703457866382166192701723047231317949874958359713538552317654920330735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P04AtanDown ^ 2)) * q11EdgeS003G015082P04AtanH3) = N3.frac (-114703457866382166192701723047231317949874958359713538552317654920330735) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-114703457866382166192701723047231317949874958359713538552317654920330735 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135473706698603682546950398941968569128966885267624092082602089224930069077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082P04AtanDown ^ 2)) * q11EdgeS003G015082P04AtanH3)) = N3.frac (135473706698603682546950398941968569128966885267624092082602089224930069077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135473706698603682546950398941968569128966885267624092082602089224930069077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135473706698603682546950398941968569128966885267624092082602089224930069077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082P04AtanDown ^ 2)) * q11EdgeS003G015082P04AtanH3)) = q11EdgeS003G015082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P04AtanDown ^ 2) 2 3 q11EdgeS003G015082P04AtanH3 q11EdgeS003G015082P04AtanH2 q11EdgeS003G015082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_33cca30fa2c1cf93 : q11EdgeS003G015082P04AtanH1 = N3.frac (819441888735896702550524081581727691089379597503082465160215872531714278758122578988100616350534409) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G015082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P04AtanH1_exact : hsum (-q11EdgeS003G015082P04AtanDown ^ 2) 1 5 = q11EdgeS003G015082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G015082P04AtanDown = N3.frac (-84662494461) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-84662494461 : Int) * (-84662494461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7167737968358855680521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanDown) = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P04AtanDown ^ 2) = (q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanDown) := pow_two q11EdgeS003G015082P04AtanDown
  have hBridge8 : (q11EdgeS003G015082P04AtanDown ^ 2) = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P04AtanDown ^ 2)) = N3.frac (-7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P04AtanH1 = N3.frac (819441888735896702550524081581727691089379597503082465160215872531714278758122578988100616350534409) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_33cca30fa2c1cf93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P04AtanH2 = N3.frac (135473706698603682546950398941968569128966885267624092082602089224930069077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_831e71cb23048c85
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7167737968358855680521 : Int) * (135473706698603682546950398941968569128966885267624092082602089224930069077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-971040031217893057186425097849957677553881201409617089798382159946771889141344256913262373349117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P04AtanDown ^ 2)) * q11EdgeS003G015082P04AtanH2) = N3.frac (-971040031217893057186425097849957677553881201409617089798382159946771889141344256913262373349117) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-971040031217893057186425097849957677553881201409617089798382159946771889141344256913262373349117 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819441888735896702550524081581727691089379597503082465160215872531714278758122578988100616350534409 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082P04AtanDown ^ 2)) * q11EdgeS003G015082P04AtanH2)) = N3.frac (819441888735896702550524081581727691089379597503082465160215872531714278758122578988100616350534409) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819441888735896702550524081581727691089379597503082465160215872531714278758122578988100616350534409 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819441888735896702550524081581727691089379597503082465160215872531714278758122578988100616350534409 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082P04AtanDown ^ 2)) * q11EdgeS003G015082P04AtanH2)) = q11EdgeS003G015082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P04AtanDown ^ 2) 1 4 q11EdgeS003G015082P04AtanH2 q11EdgeS003G015082P04AtanH1 q11EdgeS003G015082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8dde2d7b640ebf3d : q11EdgeS003G015082P04AtanH0 = N3.frac (992208354817207813785519838663330702516223553294166988584516659520465311723078871526923605485900052601915577383899877767397) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G015082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P04AtanH0_exact : hsum (-q11EdgeS003G015082P04AtanDown ^ 2) 0 6 = q11EdgeS003G015082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G015082P04AtanDown = N3.frac (-84662494461) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-84662494461 : Int) * (-84662494461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7167737968358855680521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanDown) = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P04AtanDown ^ 2) = (q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanDown) := pow_two q11EdgeS003G015082P04AtanDown
  have hBridge8 : (q11EdgeS003G015082P04AtanDown ^ 2) = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P04AtanDown ^ 2)) = N3.frac (-7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P04AtanH0 = N3.frac (992208354817207813785519838663330702516223553294166988584516659520465311723078871526923605485900052601915577383899877767397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8dde2d7b640ebf3d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P04AtanH1 = N3.frac (819441888735896702550524081581727691089379597503082465160215872531714278758122578988100616350534409) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_33cca30fa2c1cf93
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7167737968358855680521 : Int) * (819441888735896702550524081581727691089379597503082465160215872531714278758122578988100616350534409 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1957848246251993232009042557828869100713176945084063855287192747684022753404988405489855526953012500907143825607907182363 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P04AtanDown ^ 2)) * q11EdgeS003G015082P04AtanH1) = N3.frac (-1957848246251993232009042557828869100713176945084063855287192747684022753404988405489855526953012500907143825607907182363) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1957848246251993232009042557828869100713176945084063855287192747684022753404988405489855526953012500907143825607907182363 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992208354817207813785519838663330702516223553294166988584516659520465311723078871526923605485900052601915577383899877767397 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082P04AtanDown ^ 2)) * q11EdgeS003G015082P04AtanH1)) = N3.frac (992208354817207813785519838663330702516223553294166988584516659520465311723078871526923605485900052601915577383899877767397) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992208354817207813785519838663330702516223553294166988584516659520465311723078871526923605485900052601915577383899877767397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992208354817207813785519838663330702516223553294166988584516659520465311723078871526923605485900052601915577383899877767397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082P04AtanDown ^ 2)) * q11EdgeS003G015082P04AtanH1)) = q11EdgeS003G015082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P04AtanDown ^ 2) 0 5 q11EdgeS003G015082P04AtanH1 q11EdgeS003G015082P04AtanH0 q11EdgeS003G015082P04AtanH1_exact hBridge33
theorem q11EdgeS003G015082P04AtanP0_exact : (q11EdgeS003G015082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G015082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G015082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4ffed5ae1e46d9ef : q11EdgeS003G015082P04AtanP1 = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G015082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P04AtanP1_exact : (q11EdgeS003G015082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G015082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G015082P04AtanP1 = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4ffed5ae1e46d9ef
  have hBridge2 : q11EdgeS003G015082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082P04AtanDown = N3.frac (-84662494461) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-84662494461 : Int) * (-84662494461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7167737968358855680521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanDown) = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P04AtanDown ^ 2) = (q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanDown) := pow_two q11EdgeS003G015082P04AtanDown
  have hBridge10 : (q11EdgeS003G015082P04AtanDown ^ 2) = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7167737968358855680521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7167737968358855680521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P04AtanP0 * (q11EdgeS003G015082P04AtanDown ^ 2)) = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7167737968358855680521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7167737968358855680521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P04AtanP0 * (q11EdgeS003G015082P04AtanDown ^ 2)) = q11EdgeS003G015082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P04AtanDown ^ 2) 0 q11EdgeS003G015082P04AtanP0 q11EdgeS003G015082P04AtanP1 q11EdgeS003G015082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_69af2c79096a1ba2 : q11EdgeS003G015082P04AtanP2 = N3.frac (51376467583053135996734476842098190018831441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G015082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P04AtanP2_exact : (q11EdgeS003G015082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G015082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G015082P04AtanP2 = N3.frac (51376467583053135996734476842098190018831441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_69af2c79096a1ba2
  have hBridge2 : q11EdgeS003G015082P04AtanP1 = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4ffed5ae1e46d9ef
  have hBridge3 : q11EdgeS003G015082P04AtanDown = N3.frac (-84662494461) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-84662494461 : Int) * (-84662494461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7167737968358855680521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanDown) = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P04AtanDown ^ 2) = (q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanDown) := pow_two q11EdgeS003G015082P04AtanDown
  have hBridge10 : (q11EdgeS003G015082P04AtanDown ^ 2) = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7167737968358855680521 : Int) * (7167737968358855680521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (51376467583053135996734476842098190018831441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P04AtanP1 * (q11EdgeS003G015082P04AtanDown ^ 2)) = N3.frac (51376467583053135996734476842098190018831441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51376467583053135996734476842098190018831441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (51376467583053135996734476842098190018831441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P04AtanP1 * (q11EdgeS003G015082P04AtanDown ^ 2)) = q11EdgeS003G015082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P04AtanDown ^ 2) 1 q11EdgeS003G015082P04AtanP1 q11EdgeS003G015082P04AtanP2 q11EdgeS003G015082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8daaa92fc81ec418 : q11EdgeS003G015082P04AtanP3 = N3.frac (368253057375207893482542862880735249702970815688562014565246060761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G015082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P04AtanP3_exact : (q11EdgeS003G015082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G015082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G015082P04AtanP3 = N3.frac (368253057375207893482542862880735249702970815688562014565246060761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8daaa92fc81ec418
  have hBridge2 : q11EdgeS003G015082P04AtanP2 = N3.frac (51376467583053135996734476842098190018831441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_69af2c79096a1ba2
  have hBridge3 : q11EdgeS003G015082P04AtanDown = N3.frac (-84662494461) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-84662494461 : Int) * (-84662494461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7167737968358855680521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanDown) = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P04AtanDown ^ 2) = (q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanDown) := pow_two q11EdgeS003G015082P04AtanDown
  have hBridge10 : (q11EdgeS003G015082P04AtanDown ^ 2) = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51376467583053135996734476842098190018831441 : Int) * (7167737968358855680521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (368253057375207893482542862880735249702970815688562014565246060761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P04AtanP2 * (q11EdgeS003G015082P04AtanDown ^ 2)) = N3.frac (368253057375207893482542862880735249702970815688562014565246060761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (368253057375207893482542862880735249702970815688562014565246060761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (368253057375207893482542862880735249702970815688562014565246060761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P04AtanP2 * (q11EdgeS003G015082P04AtanDown ^ 2)) = q11EdgeS003G015082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P04AtanDown ^ 2) 2 q11EdgeS003G015082P04AtanP2 q11EdgeS003G015082P04AtanP3 q11EdgeS003G015082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b6dcacfcf42b9b0c : q11EdgeS003G015082P04AtanP4 = N3.frac (2639541421312509741516441310107192704744562476499828470301204587911776762738203170136481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G015082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P04AtanP4_exact : (q11EdgeS003G015082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G015082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G015082P04AtanP4 = N3.frac (2639541421312509741516441310107192704744562476499828470301204587911776762738203170136481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b6dcacfcf42b9b0c
  have hBridge2 : q11EdgeS003G015082P04AtanP3 = N3.frac (368253057375207893482542862880735249702970815688562014565246060761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8daaa92fc81ec418
  have hBridge3 : q11EdgeS003G015082P04AtanDown = N3.frac (-84662494461) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-84662494461 : Int) * (-84662494461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7167737968358855680521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanDown) = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P04AtanDown ^ 2) = (q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanDown) := pow_two q11EdgeS003G015082P04AtanDown
  have hBridge10 : (q11EdgeS003G015082P04AtanDown ^ 2) = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (368253057375207893482542862880735249702970815688562014565246060761 : Int) * (7167737968358855680521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2639541421312509741516441310107192704744562476499828470301204587911776762738203170136481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P04AtanP3 * (q11EdgeS003G015082P04AtanDown ^ 2)) = N3.frac (2639541421312509741516441310107192704744562476499828470301204587911776762738203170136481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2639541421312509741516441310107192704744562476499828470301204587911776762738203170136481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2639541421312509741516441310107192704744562476499828470301204587911776762738203170136481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P04AtanP3 * (q11EdgeS003G015082P04AtanDown ^ 2)) = q11EdgeS003G015082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P04AtanDown ^ 2) 3 q11EdgeS003G015082P04AtanP3 q11EdgeS003G015082P04AtanP4 q11EdgeS003G015082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_13e089f3090c47ab : q11EdgeS003G015082P04AtanP5 = N3.frac (18919541264597574900645730531001311652538887637873924865044051536760745346859874527187870859594694433703186601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G015082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P04AtanP5_exact : (q11EdgeS003G015082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G015082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G015082P04AtanP5 = N3.frac (18919541264597574900645730531001311652538887637873924865044051536760745346859874527187870859594694433703186601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_13e089f3090c47ab
  have hBridge2 : q11EdgeS003G015082P04AtanP4 = N3.frac (2639541421312509741516441310107192704744562476499828470301204587911776762738203170136481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b6dcacfcf42b9b0c
  have hBridge3 : q11EdgeS003G015082P04AtanDown = N3.frac (-84662494461) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-84662494461 : Int) * (-84662494461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7167737968358855680521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanDown) = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P04AtanDown ^ 2) = (q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanDown) := pow_two q11EdgeS003G015082P04AtanDown
  have hBridge10 : (q11EdgeS003G015082P04AtanDown ^ 2) = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2639541421312509741516441310107192704744562476499828470301204587911776762738203170136481 : Int) * (7167737968358855680521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (18919541264597574900645730531001311652538887637873924865044051536760745346859874527187870859594694433703186601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P04AtanP4 * (q11EdgeS003G015082P04AtanDown ^ 2)) = N3.frac (18919541264597574900645730531001311652538887637873924865044051536760745346859874527187870859594694433703186601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18919541264597574900645730531001311652538887637873924865044051536760745346859874527187870859594694433703186601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (18919541264597574900645730531001311652538887637873924865044051536760745346859874527187870859594694433703186601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P04AtanP4 * (q11EdgeS003G015082P04AtanDown ^ 2)) = q11EdgeS003G015082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P04AtanDown ^ 2) 4 q11EdgeS003G015082P04AtanP4 q11EdgeS003G015082P04AtanP5 q11EdgeS003G015082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_22e3c48dd5ac1a30 : q11EdgeS003G015082P04AtanP6 = N3.frac (135610314266188156711734534110332395181739470899090215673061125713635348353534125343647134693280364897549508755824174513828103899121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G015082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P04AtanP6_exact : (q11EdgeS003G015082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G015082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G015082P04AtanP6 = N3.frac (135610314266188156711734534110332395181739470899090215673061125713635348353534125343647134693280364897549508755824174513828103899121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_22e3c48dd5ac1a30
  have hBridge2 : q11EdgeS003G015082P04AtanP5 = N3.frac (18919541264597574900645730531001311652538887637873924865044051536760745346859874527187870859594694433703186601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_13e089f3090c47ab
  have hBridge3 : q11EdgeS003G015082P04AtanDown = N3.frac (-84662494461) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-84662494461 : Int) * (-84662494461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7167737968358855680521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanDown) = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P04AtanDown ^ 2) = (q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanDown) := pow_two q11EdgeS003G015082P04AtanDown
  have hBridge10 : (q11EdgeS003G015082P04AtanDown ^ 2) = N3.frac (7167737968358855680521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18919541264597574900645730531001311652538887637873924865044051536760745346859874527187870859594694433703186601 : Int) * (7167737968358855680521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (135610314266188156711734534110332395181739470899090215673061125713635348353534125343647134693280364897549508755824174513828103899121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P04AtanP5 * (q11EdgeS003G015082P04AtanDown ^ 2)) = N3.frac (135610314266188156711734534110332395181739470899090215673061125713635348353534125343647134693280364897549508755824174513828103899121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (135610314266188156711734534110332395181739470899090215673061125713635348353534125343647134693280364897549508755824174513828103899121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (135610314266188156711734534110332395181739470899090215673061125713635348353534125343647134693280364897549508755824174513828103899121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P04AtanP5 * (q11EdgeS003G015082P04AtanDown ^ 2)) = q11EdgeS003G015082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P04AtanDown ^ 2) 5 q11EdgeS003G015082P04AtanP5 q11EdgeS003G015082P04AtanP6 q11EdgeS003G015082P04AtanP5_exact hBridge19
def q11EdgeS003G015082P04AtanSeries : QI := ⟨((-1320191539668495431787421852640122571384089786989906676771658069838225686889106560419292022949981535138287558659202070120002147107008948842132816565760038289581 : Rat) / (5005 * 2 ^ 520)), ((-1320191539652862239840330391491502840159749769437018087049216517970198349234815738156937936757244758718402649898780301019769021768331506234562994290394798997331 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G015082P04AtanShifted : QI := ⟨((275453106522855513399259659312930719216890079385294691340111337599378748635926482568789729783058915471322167089626102297668924394389824472649213409462585903310253797151146211 : Rat) / (477313995361328125 * 2 ^ 520)), ((275453106524346410766875337474320397489883589731925833267341702927713993885513552259072334937634458394368118910183920629186572459689030662953551657267592034914632784615767837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G015082P04AtanPositive : QI := ⟨((2298032779971264359230121176732946097724497834038288228720189666702576801023897742475217214806797469548595972867355312083061118146947868826724645229245179536583691630067122403 : Rat) / (477313995361328125 * 2 ^ 520)), ((2298032779972755256605928514890595871027199351601230437525842178751134815909166748814160394786875710545237308093958705567848860139276294094729549661556263864304025257824157469 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G015082P04AtanValue : QI := ⟨((771123851497 : Rat) / 549755813888), ((385561925749 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_865bc3bb2d5ecb6e : q11EdgeS003G015082P04AtanSeries.lo = N3.frac (-1320191539668495431787421852640122571384089786989906676771658069838225686889106560419292022949981535138287558659202070120002147107008948842132816565760038289581) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bcbfa7f29e45f331 : q11EdgeS003G015082P04AtanSeries.hi = N3.frac (-1320191539652862239840330391491502840159749769437018087049216517970198349234815738156937936757244758718402649898780301019769021768331506234562994290394798997331) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P04AtanSeries_exact : atser q11EdgeS003G015082P04AtanRatio = q11EdgeS003G015082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G015082P04AtanRatio q11EdgeS003G015082P04AtanDown q11EdgeS003G015082P04AtanUp q11EdgeS003G015082P04AtanH0 q11EdgeS003G015082P04AtanP6 q11EdgeS003G015082P04AtanSeries
    q11EdgeS003G015082P04AtanDown_exact q11EdgeS003G015082P04AtanUp_exact q11EdgeS003G015082P04AtanH0_exact q11EdgeS003G015082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P04AtanDown = N3.frac (-84662494461) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G015082P04AtanUp = N3.frac (-21165623615) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G015082P04AtanH0 = N3.frac (992208354817207813785519838663330702516223553294166988584516659520465311723078871526923605485900052601915577383899877767397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8dde2d7b640ebf3d
  have hBridge7 : q11EdgeS003G015082P04AtanP6 = N3.frac (135610314266188156711734534110332395181739470899090215673061125713635348353534125343647134693280364897549508755824174513828103899121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_22e3c48dd5ac1a30
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-84662494461 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84662494460 rfl
  have hBridge11 : q11EdgeS003G015082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-84662494461 : Int) * (992208354817207813785519838663330702516223553294166988584516659520465311723078871526923605485900052601915577383899877767397 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-84002834343869779202102492782839849245591015343405150974645691917013617369897803326514300361820162417009286208254040272060825558888017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanH0) = N3.frac (-84002834343869779202102492782839849245591015343405150974645691917013617369897803326514300361820162417009286208254040272060825558888017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G015082P04AtanDown) = N3.frac (84662494461) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-84662494461) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (84662494461 : Int) * (135610314266188156711734534110332395181739470899090215673061125713635348353534125343647134693280364897549508755824174513828103899121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (11481107480415624097191024967818431969942881043339296074359832942645077352154888356681005262508369827058844117513235176266869214265464165268781 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G015082P04AtanDown) * q11EdgeS003G015082P04AtanP6) = N3.frac (11481107480415624097191024967818431969942881043339296074359832942645077352154888356681005262508369827058844117513235176266869214265464165268781) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (11481107480415624097191024967818431969942881043339296074359832942645077352154888356681005262508369827058844117513235176266869214265464165268781 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (11481107480415624097191024967818431969942881043339296074359832942645077352154888356681005262508369827058844117513235176266869214265464165268781 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G015082P04AtanDown) * q11EdgeS003G015082P04AtanP6) / (13 : Rat)) = N3.frac (11481107480415624097191024967818431969942881043339296074359832942645077352154888356681005262508369827058844117513235176266869214265464165268781) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-84002834343869779202102492782839849245591015343405150974645691917013617369897803326514300361820162417009286208254040272060825558888017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (11481107480415624097191024967818431969942881043339296074359832942645077352154888356681005262508369827058844117513235176266869214265464165268781 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1320191539668495431787421852640122571384089786989906676771658069838225686889106560419292022949981535138287558659202070120002147107008948842132816565760038289581 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanH0) - (((-q11EdgeS003G015082P04AtanDown) * q11EdgeS003G015082P04AtanP6) / (13 : Rat))) = N3.frac (-1320191539668495431787421852640122571384089786989906676771658069838225686889106560419292022949981535138287558659202070120002147107008948842132816565760038289581) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-84002834343869779202102492782839849245591015343405150974645691917013617369897803326514300361820162417009286208254040272060825558888017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (11481107480415624097191024967818431969942881043339296074359832942645077352154888356681005262508369827058844117513235176266869214265464165268781 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1320191539668486591334661932609567734294864566797289820753254698580248429817740723709730863685946890764235427214435234810031661915923223352837832158352781328211 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanH0) + (((-q11EdgeS003G015082P04AtanDown) * q11EdgeS003G015082P04AtanP6) / (13 : Rat))) = N3.frac (-1320191539668486591334661932609567734294864566797289820753254698580248429817740723709730863685946890764235427214435234810031661915923223352837832158352781328211) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-21165623615 : Int) * 1099511627776 - (-84662494461 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G015082P04AtanUp - q11EdgeS003G015082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1320191539668486591334661932609567734294864566797289820753254698580248429817740723709730863685946890764235427214435234810031661915923223352837832158352781328211 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1320191539652862239840330391491502840159749769437018087049216517970198349234815738156937936757244758718402649898780301019769021768331506234562994290394798997331 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanH0) + (((-q11EdgeS003G015082P04AtanDown) * q11EdgeS003G015082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G015082P04AtanUp - q11EdgeS003G015082P04AtanDown)) = N3.frac (-1320191539652862239840330391491502840159749769437018087049216517970198349234815738156937936757244758718402649898780301019769021768331506234562994290394798997331) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G015082P04AtanSeries.lo = N3.frac (-1320191539668495431787421852640122571384089786989906676771658069838225686889106560419292022949981535138287558659202070120002147107008948842132816565760038289581) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_865bc3bb2d5ecb6e
  have hBridge53 : q11EdgeS003G015082P04AtanSeries.hi = N3.frac (-1320191539652862239840330391491502840159749769437018087049216517970198349234815738156937936757244758718402649898780301019769021768331506234562994290394798997331) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcbfa7f29e45f331
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1320191539668495431787421852640122571384089786989906676771658069838225686889106560419292022949981535138287558659202070120002147107008948842132816565760038289581 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1320191539668495431787421852640122571384089786989906676771658069838225686889106560419292022949981535138287558659202070120002147107008948842132816565760038289581 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanH0) - (((-q11EdgeS003G015082P04AtanDown) * q11EdgeS003G015082P04AtanP6) / (13 : Rat))) = q11EdgeS003G015082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1320191539652862239840330391491502840159749769437018087049216517970198349234815738156937936757244758718402649898780301019769021768331506234562994290394798997331 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1320191539652862239840330391491502840159749769437018087049216517970198349234815738156937936757244758718402649898780301019769021768331506234562994290394798997331 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G015082P04AtanDown * q11EdgeS003G015082P04AtanH0) + (((-q11EdgeS003G015082P04AtanDown) * q11EdgeS003G015082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G015082P04AtanUp - q11EdgeS003G015082P04AtanDown)) = q11EdgeS003G015082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d7d5f9a35089d368 : q11EdgeS003G015082P04AtanShifted.lo = N3.frac (275453106522855513399259659312930719216890079385294691340111337599378748635926482568789729783058915471322167089626102297668924394389824472649213409462585903310253797151146211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fec777ad44141ab5 : q11EdgeS003G015082P04AtanShifted.hi = N3.frac (275453106524346410766875337474320397489883589731925833267341702927713993885513552259072334937634458394368118910183920629186572459689030662953551657267592034914632784615767837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P04AtanShifted_exact : atanS q11EdgeS003G015082P04AtanReduced = q11EdgeS003G015082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G015082P04AtanReduced q11EdgeS003G015082P04AtanRatio q11EdgeS003G015082P04AtanIndex q11EdgeS003G015082P04AtanSeries q11EdgeS003G015082P04AtanShifted
    q11EdgeS003G015082P04AtanIndex_exact q11EdgeS003G015082P04AtanRatio_exact q11EdgeS003G015082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G015082P04AtanSeries.lo = N3.frac (-1320191539668495431787421852640122571384089786989906676771658069838225686889106560419292022949981535138287558659202070120002147107008948842132816565760038289581) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_865bc3bb2d5ecb6e
  have hBridge9 : q11EdgeS003G015082P04AtanSeries.hi = N3.frac (-1320191539652862239840330391491502840159749769437018087049216517970198349234815738156937936757244758718402649898780301019769021768331506234562994290394798997331) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcbfa7f29e45f331
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1320191539668495431787421852640122571384089786989906676771658069838225686889106560419292022949981535138287558659202070120002147107008948842132816565760038289581 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (275453106522855513399259659312930719216890079385294691340111337599378748635926482568789729783058915471322167089626102297668924394389824472649213409462585903310253797151146211 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G015082P04AtanSeries.lo) = N3.frac (275453106522855513399259659312930719216890079385294691340111337599378748635926482568789729783058915471322167089626102297668924394389824472649213409462585903310253797151146211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1320191539652862239840330391491502840159749769437018087049216517970198349234815738156937936757244758718402649898780301019769021768331506234562994290394798997331 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (275453106524346410766875337474320397489883589731925833267341702927713993885513552259072334937634458394368118910183920629186572459689030662953551657267592034914632784615767837 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G015082P04AtanSeries.hi) = N3.frac (275453106524346410766875337474320397489883589731925833267341702927713993885513552259072334937634458394368118910183920629186572459689030662953551657267592034914632784615767837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G015082P04AtanShifted.lo = N3.frac (275453106522855513399259659312930719216890079385294691340111337599378748635926482568789729783058915471322167089626102297668924394389824472649213409462585903310253797151146211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7d5f9a35089d368
  have hBridge21 : q11EdgeS003G015082P04AtanShifted.hi = N3.frac (275453106524346410766875337474320397489883589731925833267341702927713993885513552259072334937634458394368118910183920629186572459689030662953551657267592034914632784615767837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fec777ad44141ab5
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (275453106522855513399259659312930719216890079385294691340111337599378748635926482568789729783058915471322167089626102297668924394389824472649213409462585903310253797151146211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (275453106522855513399259659312930719216890079385294691340111337599378748635926482568789729783058915471322167089626102297668924394389824472649213409462585903310253797151146211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G015082P04AtanSeries.lo) = q11EdgeS003G015082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (275453106524346410766875337474320397489883589731925833267341702927713993885513552259072334937634458394368118910183920629186572459689030662953551657267592034914632784615767837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (275453106524346410766875337474320397489883589731925833267341702927713993885513552259072334937634458394368118910183920629186572459689030662953551657267592034914632784615767837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G015082P04AtanSeries.hi) = q11EdgeS003G015082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G015082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1fbd9dacde4ba75d : q11EdgeS003G015082P04AtanPositive.lo = N3.frac (2298032779971264359230121176732946097724497834038288228720189666702576801023897742475217214806797469548595972867355312083061118146947868826724645229245179536583691630067122403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f79af9d5c32d41b : q11EdgeS003G015082P04AtanPositive.hi = N3.frac (2298032779972755256605928514890595871027199351601230437525842178751134815909166748814160394786875710545237308093958705567848860139276294094729549661556263864304025257824157469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P04AtanPositive_exact : atanP q11EdgeS003G015082P04AtanMagnitude = q11EdgeS003G015082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G015082P04AtanMagnitude q11EdgeS003G015082P04AtanReduced q11EdgeS003G015082P04AtanShifted q11EdgeS003G015082P04AtanPositive
    q11EdgeS003G015082P04AtanReduced_exact q11EdgeS003G015082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P04AtanMagnitude = N3.frac (8215247182057279088131) (1394394888850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt7 : (1 : Int) * 1394394888850000000000 < (8215247182057279088131 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6820852293207279088130 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G015082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G015082P04AtanShifted.lo = N3.frac (275453106522855513399259659312930719216890079385294691340111337599378748635926482568789729783058915471322167089626102297668924394389824472649213409462585903310253797151146211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7d5f9a35089d368
  have hBridge24 : q11EdgeS003G015082P04AtanShifted.hi = N3.frac (275453106524346410766875337474320397489883589731925833267341702927713993885513552259072334937634458394368118910183920629186572459689030662953551657267592034914632784615767837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fec777ad44141ab5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (275453106524346410766875337474320397489883589731925833267341702927713993885513552259072334937634458394368118910183920629186572459689030662953551657267592034914632784615767837 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2298032779971264359230121176732946097724497834038288228720189666702576801023897742475217214806797469548595972867355312083061118146947868826724645229245179536583691630067122403 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082P04AtanShifted.hi) = N3.frac (2298032779971264359230121176732946097724497834038288228720189666702576801023897742475217214806797469548595972867355312083061118146947868826724645229245179536583691630067122403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (275453106522855513399259659312930719216890079385294691340111337599378748635926482568789729783058915471322167089626102297668924394389824472649213409462585903310253797151146211 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2298032779972755256605928514890595871027199351601230437525842178751134815909166748814160394786875710545237308093958705567848860139276294094729549661556263864304025257824157469 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082P04AtanShifted.lo) = N3.frac (2298032779972755256605928514890595871027199351601230437525842178751134815909166748814160394786875710545237308093958705567848860139276294094729549661556263864304025257824157469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G015082P04AtanPositive.lo = N3.frac (2298032779971264359230121176732946097724497834038288228720189666702576801023897742475217214806797469548595972867355312083061118146947868826724645229245179536583691630067122403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1fbd9dacde4ba75d
  have hBridge46 : q11EdgeS003G015082P04AtanPositive.hi = N3.frac (2298032779972755256605928514890595871027199351601230437525842178751134815909166748814160394786875710545237308093958705567848860139276294094729549661556263864304025257824157469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f79af9d5c32d41b
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2298032779971264359230121176732946097724497834038288228720189666702576801023897742475217214806797469548595972867355312083061118146947868826724645229245179536583691630067122403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2298032779971264359230121176732946097724497834038288228720189666702576801023897742475217214806797469548595972867355312083061118146947868826724645229245179536583691630067122403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082P04AtanShifted.hi) = q11EdgeS003G015082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2298032779972755256605928514890595871027199351601230437525842178751134815909166748814160394786875710545237308093958705567848860139276294094729549661556263864304025257824157469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2298032779972755256605928514890595871027199351601230437525842178751134815909166748814160394786875710545237308093958705567848860139276294094729549661556263864304025257824157469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082P04AtanShifted.lo) = q11EdgeS003G015082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G015082P04AtanValue_exact : atanI q11EdgeS003G015082P04AtanArgument = q11EdgeS003G015082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G015082P04AtanArgument q11EdgeS003G015082P04AtanMagnitude q11EdgeS003G015082P04AtanPositive q11EdgeS003G015082P04AtanValue
    q11EdgeS003G015082P04AtanMagnitude_exact q11EdgeS003G015082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P04AtanArgument = N3.frac (8215247182057279088131) (1394394888850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt7 : (0 : Int) * 1394394888850000000000 ≤ (8215247182057279088131 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8215247182057279088131 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G015082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082P04AtanPositive.lo = N3.frac (2298032779971264359230121176732946097724497834038288228720189666702576801023897742475217214806797469548595972867355312083061118146947868826724645229245179536583691630067122403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1fbd9dacde4ba75d
  have hBridge10 : q11EdgeS003G015082P04AtanPositive.hi = N3.frac (2298032779972755256605928514890595871027199351601230437525842178751134815909166748814160394786875710545237308093958705567848860139276294094729549661556263864304025257824157469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f79af9d5c32d41b
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1542247702994 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2298032779971264359230121176732946097724497834038288228720189666702576801023897742475217214806797469548595972867355312083061118146947868826724645229245179536583691630067122403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 817288091658081222386344871515854631221142147340130236765538667600975234699971004092476491254180735655734739546730253091325941650522673249450367155732254230328577462766665728 rfl
  have hInt13 : (2298032779971264359230121176732946097724497834038288228720189666702576801023897742475217214806797469548595972867355312083061118146947868826724645229245179536583691630067122403 : Int) * 1099511627776 < ((1542247702994 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 821043907593937783555256571746358744463287196704423690370848662131139730400568610626600189954934294998284045859113562448787295250692965973740560902750433769671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G015082P04AtanPositive.lo) = N3.frac (1542247702994) 1099511627776 := root129_rdn_cert (1542247702994 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1542247702996 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2298032779972755256605928514890595871027199351601230437525842178751134815909166748814160394786875710545237308093958705567848860139276294094729549661556263864304025257824157469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 818215092926955396327922578824374409432753343015450661962626637942223312972909588842961820100996748850502944165289729387748875568148558347936977876636232579257458715938258943 rfl
  have hInt17 : (2298032779972755256605928514890595871027199351601230437525842178751134815909166748814160394786875710545237308093958705567848860139276294094729549661556263864304025257824157469 : Int) * 1099511627776 ≤ (1542247702996 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 820116906325063609613678864437838966251676001029103265173760691789891652127630025876114861108118281803515841240554086152364361333067080875253950181846455420742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G015082P04AtanPositive.hi) = N3.frac (1542247702996) 1099511627776 := root129_rup_cert (1542247702996 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G015082P04AtanValue.lo = N3.frac (771123851497) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G015082P04AtanValue.hi = N3.frac (385561925749) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1542247702994 : Int) * 549755813888 = (771123851497 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G015082P04AtanPositive.lo) = q11EdgeS003G015082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1542247702996 : Int) * 274877906944 = (385561925749 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G015082P04AtanPositive.hi) = q11EdgeS003G015082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G015082P04 : EV := ⟨⟨((-236661085601 : Rat) / 549755813888), ((-473322169073 : Rat) / 1099511627776)⟩, ⟨((136348551723 : Rat) / 274877906944), ((1090788416411 : Rat) / 2199023255552)⟩, ⟨((771123851497 : Rat) / 549755813888), ((385561925749 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G015082P04AtU_exact : edge q11EdgeS003G015082P04U q11EdgeS003G015082Y = q11EdgeS003G015082P04 := by
  refine q11Edge082_exact q11EdgeS003G015082P04U q11EdgeS003G015082Y q11EdgeS003G015082P04LogArgument q11EdgeS003G015082P04AtanArgument q11EdgeS003G015082P04LogValue q11EdgeS003G015082P04AtanValue q11EdgeS003G015082P04
    q11EdgeS003G015082P04LogArgument_exact q11EdgeS003G015082P04AtanArgument_exact q11EdgeS003G015082P04LogValue_exact q11EdgeS003G015082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P04U = N3.frac (8215247182057279088131) (5074153319198756845000) := rfl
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
  have hInt18 : (0 : Int) * 5074153319198756845000 ≤ (8215247182057279088131 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8215247182057279088131 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G015082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1014830663839751369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1014830663839751368 rfl
  have hInt22 : (0 : Int) * 1014830663839751369 ≤ (278878977770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 278878977770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G015082P04LogValue.lo = N3.frac (136348551723) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G015082P04LogValue.hi = N3.frac (1090788416411) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (136348551723 : Int) * (274877906944 : Int) = (136348551723 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P04LogValue.lo) = N3.frac (136348551723) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1090788416411 : Int) * (2199023255552 : Int) = (1090788416411 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P04LogValue.hi) = N3.frac (1090788416411) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G015082P04AtanValue.lo = N3.frac (771123851497) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G015082P04AtanValue.hi = N3.frac (385561925749) (274877906944) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((136348551723 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-138529355221 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P04LogValue.lo) - (1 : Rat)) = N3.frac (-138529355221) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1394772643894304612680393031680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8215247182057279088131 : Int) * (-138529355221 : Int) * (1394772643894304612680393031680000 : Int) = (-1138052895111532072368434263981951 : Int) * 5074153319198756845000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P04LogValue.lo) - (1 : Rat))) = N3.frac (-1138052895111532072368434263981951) (1394772643894304612680393031680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4358664512169701914626228224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (278878977770000000 : Int) * (771123851497 : Int) * (4358664512169701914626228224 : Int) = (1680079933121473782981953125 : Int) * 1014830663839751369 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G015082Y * q11EdgeS003G015082P04AtanValue.lo) = N3.frac (1680079933121473782981953125) (4358664512169701914626228224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1394772643894304612680393031680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4358664512169701914626228224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (107290203376484970206184079360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1138052895111532072368434263981951 : Int) * 4358664512169701914626228224 + (1680079933121473782981953125 : Int) * 1394772643894304612680393031680000) * (107290203376484970206184079360000 : Int) = (-46186716654820035524169943383227 : Int) * 1394772643894304612680393031680000 * 4358664512169701914626228224 := rfl
  have hBridge57 : ((q11EdgeS003G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P04AtanValue.lo)) = N3.frac (-46186716654820035524169943383227) (107290203376484970206184079360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1090788416411 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1108234839141 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1108234839141) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11158181151154436901443144253440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8215247182057279088131 : Int) * (-1108234839141 : Int) * (11158181151154436901443144253440000 : Int) = (-9104423139310802231683001947335471 : Int) * 5074153319198756845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P04LogValue.hi) - (1 : Rat))) = N3.frac (-9104423139310802231683001947335471) (11158181151154436901443144253440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (167640942775757765947162624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (278878977770000000 : Int) * (385561925749 : Int) * (167640942775757765947162624 : Int) = (64618458966294327884453125 : Int) * 1014830663839751369 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G015082Y * q11EdgeS003G015082P04AtanValue.hi) = N3.frac (64618458966294327884453125) (167640942775757765947162624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11158181151154436901443144253440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (167640942775757765947162624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11158181151154436901443144253440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9104423139310802231683001947335471 : Int) * 167640942775757765947162624 + (64618458966294327884453125 : Int) * 11158181151154436901443144253440000) * (11158181151154436901443144253440000 : Int) = (-4803418510514251767693801947335471 : Int) * 11158181151154436901443144253440000 * 167640942775757765947162624 := rfl
  have hBridge77 : ((q11EdgeS003G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P04AtanValue.hi)) = N3.frac (-4803418510514251767693801947335471) (11158181151154436901443144253440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (107290203376484970206184079360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-473322171202 : Int) * 107290203376484970206184079360000 ≤ (-46186716654820035524169943383227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91950753393090209414995245006848 rfl
  have hInt80 : (-46186716654820035524169943383227 : Int) * 1099511627776 < ((-473322171202 : Int)+1) * 107290203376484970206184079360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15339449983394760791188834353151 rfl
  have hBridge81 : (rdn ((q11EdgeS003G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P04AtanValue.lo))) = N3.frac (-473322171202) 1099511627776 := root129_rdn_cert (-473322171202 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11158181151154436901443144253440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-473322169073 : Int)-1) * 11158181151154436901443144253440000 < (-4803418510514251767693801947335471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146001406439010263916840960917503 rfl
  have hInt84 : (-4803418510514251767693801947335471 : Int) * 1099511627776 ≤ (-473322169073 : Int) * 11158181151154436901443144253440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11012179744715426637526303292522496 rfl
  have hBridge85 : (rup ((q11EdgeS003G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P04AtanValue.hi))) = N3.frac (-473322169073) 1099511627776 := root129_rup_cert (-473322169073 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G015082P04.g.lo = N3.frac (-236661085601) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-473322171202 : Int) * 549755813888 = (-236661085601 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P04AtanValue.lo))) = q11EdgeS003G015082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G015082P04.g.hi = N3.frac (-473322169073) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-473322169073 : Int) * 1099511627776 = (-473322169073 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P04AtanValue.hi))) = q11EdgeS003G015082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G015082P04.l.lo = N3.frac (136348551723) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (136348551723 : Int) * 274877906944 = (136348551723 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P04LogValue.lo) = q11EdgeS003G015082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G015082P04.l.hi = N3.frac (1090788416411) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1090788416411 : Int) * 2199023255552 = (1090788416411 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P04LogValue.hi) = q11EdgeS003G015082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G015082P04.a.lo = N3.frac (771123851497) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (771123851497 : Int) * 549755813888 = (771123851497 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G015082P04AtanValue.lo = q11EdgeS003G015082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G015082P04.a.hi = N3.frac (385561925749) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (385561925749 : Int) * 274877906944 = (385561925749 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G015082P04AtanValue.hi = q11EdgeS003G015082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G015082P04_exact : edge (q11EdgeS003G015082X - pinnedEdge 4) q11EdgeS003G015082Y = q11EdgeS003G015082P04 := by
  rw [q11EdgeS003G015082P04U_exact]
  exact q11EdgeS003G015082P04AtU_exact

end Li2Lean.P0.Q11Data
end
