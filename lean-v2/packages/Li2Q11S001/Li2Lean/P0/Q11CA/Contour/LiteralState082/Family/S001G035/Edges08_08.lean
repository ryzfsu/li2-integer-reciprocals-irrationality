/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G035.Coordinates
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
def q11EdgeS001G035082P08U : Rat := ((5758470891651384190079 : Rat) / 5016804105376814605000)
def q11EdgeS001G035082P08LogArgument : Rat := ((33600599055029055026681866343862874802026241 : Rat) / 25168323431725661139517896296541306025000000)
def q11EdgeS001G035082P08AtanArgument : Rat := ((5758470891651384190079 : Rat) / 663786144050000000000)
theorem q11EdgeS001G035082P08U_exact : q11EdgeS001G035082X - pinnedEdge 8 = q11EdgeS001G035082P08U := by
  have hBridge1 : q11EdgeS001G035082X = N3.frac (12029476023372402446329) (5016804105376814605000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029476023372402446329 : Int) * 32 - (40 : Int) * 5016804105376814605000) * (5016804105376814605000 : Int) = (5758470891651384190079 : Int) * 5016804105376814605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G035082X - pinnedEdge 8) = N3.frac (5758470891651384190079) (5016804105376814605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G035082P08U = N3.frac (5758470891651384190079) (5016804105376814605000) := rfl
  have hInt9 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5758470891651384190079 : Int) * 5016804105376814605000 = (5758470891651384190079 : Int) * 5016804105376814605000 := rfl
  have hBridge12 : (q11EdgeS001G035082X - pinnedEdge 8) = q11EdgeS001G035082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G035082P08LogArgument_exact : q11EdgeS001G035082P08U ^ 2 + q11EdgeS001G035082Y ^ 2 = q11EdgeS001G035082P08LogArgument := by
  have hBridge1 : q11EdgeS001G035082P08U = N3.frac (5758470891651384190079) (5016804105376814605000) := rfl
  have hInt2 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5758470891651384190079 : Int) * (5758470891651384190079 : Int) * (25168323431725661139517896296541306025000000 : Int) = (33159987009996287676279366343862874802026241 : Int) * 5016804105376814605000 * 5016804105376814605000 := rfl
  have hBridge6 : (q11EdgeS001G035082P08U * q11EdgeS001G035082P08U) = N3.frac (33159987009996287676279366343862874802026241) (25168323431725661139517896296541306025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P08U ^ 2) = (q11EdgeS001G035082P08U * q11EdgeS001G035082P08U) := pow_two q11EdgeS001G035082P08U
  have hBridge8 : (q11EdgeS001G035082P08U ^ 2) = N3.frac (33159987009996287676279366343862874802026241) (25168323431725661139517896296541306025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
  have hInt10 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006732937269026445580715851861652241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132757228810000000 : Int) * (132757228810000000 : Int) * (1006732937269026445580715851861652241 : Int) = (17624481801310694016100000000000000 : Int) * 1003360821075362921 * 1003360821075362921 := rfl
  have hBridge14 : (q11EdgeS001G035082Y * q11EdgeS001G035082Y) = N3.frac (17624481801310694016100000000000000) (1006732937269026445580715851861652241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G035082Y ^ 2) = (q11EdgeS001G035082Y * q11EdgeS001G035082Y) := pow_two q11EdgeS001G035082Y
  have hBridge16 : (q11EdgeS001G035082Y ^ 2) = N3.frac (17624481801310694016100000000000000) (1006732937269026445580715851861652241) := hBridge15.trans hBridge14
  have hInt17 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006732937269026445580715851861652241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((33159987009996287676279366343862874802026241 : Int) * 1006732937269026445580715851861652241 + (17624481801310694016100000000000000 : Int) * 25168323431725661139517896296541306025000000) * (25168323431725661139517896296541306025000000 : Int) = (33600599055029055026681866343862874802026241 : Int) * 25168323431725661139517896296541306025000000 * 1006732937269026445580715851861652241 := rfl
  have hBridge21 : ((q11EdgeS001G035082P08U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = N3.frac (33600599055029055026681866343862874802026241) (25168323431725661139517896296541306025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G035082P08LogArgument = N3.frac (33600599055029055026681866343862874802026241) (25168323431725661139517896296541306025000000) := rfl
  have hInt23 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33600599055029055026681866343862874802026241 : Int) * 25168323431725661139517896296541306025000000 = (33600599055029055026681866343862874802026241 : Int) * 25168323431725661139517896296541306025000000 := rfl
  have hBridge26 : ((q11EdgeS001G035082P08U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = q11EdgeS001G035082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G035082P08AtanArgument_exact : q11EdgeS001G035082P08U / q11EdgeS001G035082Y = q11EdgeS001G035082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G035082P08U = N3.frac (5758470891651384190079) (5016804105376814605000) := rfl
  have hBridge2 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (132757228810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5758470891651384190079 : Int) * 1003360821075362921 * (663786144050000000000 : Int) = (5758470891651384190079 : Int) * 5016804105376814605000 * (132757228810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G035082P08U / q11EdgeS001G035082Y) = N3.frac (5758470891651384190079) (663786144050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G035082P08AtanArgument = N3.frac (5758470891651384190079) (663786144050000000000) := rfl
  have hInt10 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5758470891651384190079 : Int) * 663786144050000000000 = (5758470891651384190079 : Int) * 663786144050000000000 := rfl
  have hBridge13 : (q11EdgeS001G035082P08U / q11EdgeS001G035082Y) = q11EdgeS001G035082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G035082P08LogK : Int := 1
def q11EdgeS001G035082P08LogDown : Rat := ((183485848101 : Rat) / 274877906944)
def q11EdgeS001G035082P08LogUp : Rat := ((733943392405 : Rat) / 1099511627776)
def q11EdgeS001G035082P08LogY : Rat := ((-91392058843 : Rat) / 458363755045)
theorem q11EdgeS001G035082P08LogK_exact : logRed q11EdgeS001G035082P08LogArgument = q11EdgeS001G035082P08LogK := by
  have hBridge1 : q11EdgeS001G035082P08LogArgument = N3.frac (33600599055029055026681866343862874802026241) (25168323431725661139517896296541306025000000) := rfl
  have hInt2 : (25168323431725661139517896296541306025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8522431913003544033899022884780081042752639 : Int) * 33600599055029055026681866343862874802026241 + (11377747050153122075640438624218214910696854 : Int) * 25168323431725661139517896296541306025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G035082P08LogArgument.num = (33600599055029055026681866343862874802026241 : Int) ∧ q11EdgeS001G035082P08LogArgument.den = (25168323431725661139517896296541306025000000 : Nat) := N3.canonical hInt2 (-8522431913003544033899022884780081042752639) (11377747050153122075640438624218214910696854) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33600599055029055026681866343862874802026241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33600599055029055026681866343862874802026241 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33600599055029055026681866343862874802026241 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25168323431725661139517896296541306025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25168323431725661139517896296541306025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25168323431725661139517896296541306025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33600599055029055026681866343862874802026241 : Int) * 1 * (25168323431725661139517896296541306025000000 : Int) = (33600599055029055026681866343862874802026241 : Int) * 25168323431725661139517896296541306025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G035082P08LogArgument / pow2z (0 : Int)) = N3.frac (33600599055029055026681866343862874802026241) (25168323431725661139517896296541306025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25168323431725661139517896296541306025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25168323431725661139517896296541306024999999 rfl
  have hInt41 : (4 : Int) * 25168323431725661139517896296541306025000000 < (33600599055029055026681866343862874802026241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128503438184520521974013845423400306078722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G035082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G035082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G035082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33600599055029055026681866343862874802026241 : Int) - (Nat.log2 25168323431725661139517896296541306025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G035082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G035082P08LogDown_exact : rdn (q11EdgeS001G035082P08LogArgument / pow2z q11EdgeS001G035082P08LogK) = q11EdgeS001G035082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G035082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G035082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G035082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P08LogArgument = N3.frac (33600599055029055026681866343862874802026241) (25168323431725661139517896296541306025000000) := rfl
  have hInt10 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50336646863451322279035792593082612050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33600599055029055026681866343862874802026241 : Int) * 1 * (50336646863451322279035792593082612050000000 : Int) = (33600599055029055026681866343862874802026241 : Int) * 25168323431725661139517896296541306025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P08LogArgument / pow2z q11EdgeS001G035082P08LogK) = N3.frac (33600599055029055026681866343862874802026241) (50336646863451322279035792593082612050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50336646863451322279035792593082612050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (733943392404 : Int) * 50336646863451322279035792593082612050000000 ≤ (33600599055029055026681866343862874802026241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40094058167019669936350989508317116776470016 rfl
  have hInt18 : (33600599055029055026681866343862874802026241 : Int) * 1099511627776 < ((733943392404 : Int)+1) * 50336646863451322279035792593082612050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10242588696431652342684803084765495273529983 rfl
  have hBridge19 : (rdn (q11EdgeS001G035082P08LogArgument / pow2z q11EdgeS001G035082P08LogK)) = N3.frac (733943392404) 1099511627776 := root129_rdn_cert (733943392404 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G035082P08LogDown = N3.frac (183485848101) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733943392404 : Int) * 274877906944 = (183485848101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G035082P08LogArgument / pow2z q11EdgeS001G035082P08LogK)) = q11EdgeS001G035082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G035082P08LogUp_exact : rup (q11EdgeS001G035082P08LogArgument / pow2z q11EdgeS001G035082P08LogK) = q11EdgeS001G035082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G035082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G035082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G035082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P08LogArgument = N3.frac (33600599055029055026681866343862874802026241) (25168323431725661139517896296541306025000000) := rfl
  have hInt10 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50336646863451322279035792593082612050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33600599055029055026681866343862874802026241 : Int) * 1 * (50336646863451322279035792593082612050000000 : Int) = (33600599055029055026681866343862874802026241 : Int) * 25168323431725661139517896296541306025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P08LogArgument / pow2z q11EdgeS001G035082P08LogK) = N3.frac (33600599055029055026681866343862874802026241) (50336646863451322279035792593082612050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50336646863451322279035792593082612050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((733943392405 : Int)-1) * 50336646863451322279035792593082612050000000 < (33600599055029055026681866343862874802026241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40094058167019669936350989508317116776470015 rfl
  have hInt18 : (33600599055029055026681866343862874802026241 : Int) * 1099511627776 ≤ (733943392405 : Int) * 50336646863451322279035792593082612050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10242588696431652342684803084765495273529984 rfl
  have hBridge19 : (rup (q11EdgeS001G035082P08LogArgument / pow2z q11EdgeS001G035082P08LogK)) = N3.frac (733943392405) 1099511627776 := root129_rup_cert (733943392405 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G035082P08LogUp = N3.frac (733943392405) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733943392405 : Int) * 1099511627776 = (733943392405 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G035082P08LogArgument / pow2z q11EdgeS001G035082P08LogK)) = q11EdgeS001G035082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G035082P08LogY_exact : logCoordinate q11EdgeS001G035082P08LogDown = q11EdgeS001G035082P08LogY := by
  have hBridge1 : q11EdgeS001G035082P08LogDown = N3.frac (183485848101) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((183485848101 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-91392058843 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G035082P08LogDown - (1 : Rat)) = N3.frac (-91392058843) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((183485848101 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (458363755045 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G035082P08LogDown + (1 : Rat)) = N3.frac (458363755045) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-91392058843 : Int) * 274877906944 * (458363755045 : Int) = (-91392058843 : Int) * 274877906944 * (458363755045 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G035082P08LogDown - (1 : Rat)) / (q11EdgeS001G035082P08LogDown + (1 : Rat))) = N3.frac (-91392058843) (458363755045) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G035082P08LogDown = ((q11EdgeS001G035082P08LogDown - (1 : Rat)) / (q11EdgeS001G035082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G035082P08LogDown = N3.frac (-91392058843) (458363755045) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G035082P08LogY = N3.frac (-91392058843) (458363755045) := rfl
  have hInt23 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-91392058843 : Int) * 458363755045 = (-91392058843 : Int) * 458363755045 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G035082P08LogDown = q11EdgeS001G035082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G035082P08LogH0 : Rat := ((41076620011544493049870454079449477965783371747087607310685407679550749688235385349907591501275359040946520066009776516 : Rat) / 40526386400523374433804643957744302221377472252236968146348518027489107770034054435848660340111634143930988922841796875)
def q11EdgeS001G035082P08LogH1 : Rat := ((65876450927294944400677673378360986009309158800898494839265176084065130106813494423758085938209 : Rat) / 192893389109286656166326499092266315692304234912289892127145379241638791704661235729325538671875)
def q11EdgeS001G035082P08LogH2 : Rat := ((189003647555190192144379563628729580319011345681809197093158024295350816 : Rat) / 918114415490697447438076541326473518357879386263909209856277722166546875)
def q11EdgeS001G035082P08LogH3 : Rat := ((644209402345340601217934853549268394384069806409 : Rat) / 4369947999898783573678231256433373487852708461875)
def q11EdgeS001G035082P08LogH4 : Rat := ((2386243227104541762960116 : Rat) / 20799635861956323532250475)
def q11EdgeS001G035082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082P08LogP1 : Rat := ((8352508419562374498649 : Rat) / 210097331938952762952025)
def q11EdgeS001G035082P08LogP2 : Rat := ((69764396898860355030509618328592714102825201 : Rat) / 44140888887866500744224558145791651392451600625)
def q11EdgeS001G035082P08LogP3 : Rat := ((582707712483422324627207031469792344672422191973157733246857653449 : Rat) / 9273882984754519671091682235620944629877569558221305150063411335015625)
def q11EdgeS001G035082P08LogP4 : Rat := ((4867071074661716322048068035343398183206108191001525825306700968027455738944049960690401 : Rat) / 1948418071810976324912388879719861774669739746588786789163084638804432239441022583124500390625)
def q11EdgeS001G035082P08LogP5 : Rat := ((40652252129720479812398135951776165367553609043397617043069078511765655796234646866278891326290891420281768249 : Rat) / 409357438389124994280854989472164668902802750022595637841904222499889977475091458947966266061733678221525140634765625)
def q11EdgeS001G035082P08LogP6 : Rat := ((339548278187662777660179268464122126516290012408458810414183651236251901461434666176270567438217897084752731387195643300346581595601 : Rat) / 86004905614919398534230157111784614495578465536547253789929201755926333233339940977676447765132613033584542918706187283345963829218994140625)
theorem q11EdgeS001G035082P08LogH6_exact : hsum (q11EdgeS001G035082P08LogY ^ 2) 6 0 = q11EdgeS001G035082P08LogH6 := by
  have hBridge1 : q11EdgeS001G035082P08LogY = N3.frac (-91392058843) (458363755045) := rfl
  have hInt2 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91392058843 : Int) * (-91392058843 : Int) * (210097331938952762952025 : Int) = (8352508419562374498649 : Int) * 458363755045 * 458363755045 := rfl
  have hBridge6 : (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogY) = N3.frac (8352508419562374498649) (210097331938952762952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P08LogY ^ 2) = (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogY) := pow_two q11EdgeS001G035082P08LogY
  have hBridge8 : (q11EdgeS001G035082P08LogY ^ 2) = N3.frac (8352508419562374498649) (210097331938952762952025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G035082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G035082P08LogH5_exact : hsum (q11EdgeS001G035082P08LogY ^ 2) 5 1 = q11EdgeS001G035082P08LogH5 := by
  have hBridge1 : q11EdgeS001G035082P08LogY = N3.frac (-91392058843) (458363755045) := rfl
  have hInt2 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91392058843 : Int) * (-91392058843 : Int) * (210097331938952762952025 : Int) = (8352508419562374498649 : Int) * 458363755045 * 458363755045 := rfl
  have hBridge6 : (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogY) = N3.frac (8352508419562374498649) (210097331938952762952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P08LogY ^ 2) = (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogY) := pow_two q11EdgeS001G035082P08LogY
  have hBridge8 : (q11EdgeS001G035082P08LogY ^ 2) = N3.frac (8352508419562374498649) (210097331938952762952025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8352508419562374498649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 210097331938952762952025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G035082P08LogY ^ 2) * q11EdgeS001G035082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082P08LogY ^ 2) * q11EdgeS001G035082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082P08LogY ^ 2) * q11EdgeS001G035082P08LogH6)) = q11EdgeS001G035082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P08LogY ^ 2) 5 0 q11EdgeS001G035082P08LogH6 q11EdgeS001G035082P08LogH5 q11EdgeS001G035082P08LogH6_exact hBridge32
theorem q11EdgeS001G035082P08LogH4_exact : hsum (q11EdgeS001G035082P08LogY ^ 2) 4 2 = q11EdgeS001G035082P08LogH4 := by
  have hBridge1 : q11EdgeS001G035082P08LogY = N3.frac (-91392058843) (458363755045) := rfl
  have hInt2 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91392058843 : Int) * (-91392058843 : Int) * (210097331938952762952025 : Int) = (8352508419562374498649 : Int) * 458363755045 * 458363755045 := rfl
  have hBridge6 : (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogY) = N3.frac (8352508419562374498649) (210097331938952762952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P08LogY ^ 2) = (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogY) := pow_two q11EdgeS001G035082P08LogY
  have hBridge8 : (q11EdgeS001G035082P08LogY ^ 2) = N3.frac (8352508419562374498649) (210097331938952762952025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P08LogH4 = N3.frac (2386243227104541762960116) (20799635861956323532250475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2311070651328480392472275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8352508419562374498649 : Int) * (1 : Int) * (2311070651328480392472275 : Int) = (8352508419562374498649 : Int) * 210097331938952762952025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G035082P08LogY ^ 2) * q11EdgeS001G035082P08LogH5) = N3.frac (8352508419562374498649) (2311070651328480392472275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2311070651328480392472275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20799635861956323532250475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2311070651328480392472275 + (8352508419562374498649 : Int) * 9) * (20799635861956323532250475 : Int) = (2386243227104541762960116 : Int) * 9 * 2311070651328480392472275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082P08LogY ^ 2) * q11EdgeS001G035082P08LogH5)) = N3.frac (2386243227104541762960116) (20799635861956323532250475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20799635861956323532250475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20799635861956323532250475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2386243227104541762960116 : Int) * 20799635861956323532250475 = (2386243227104541762960116 : Int) * 20799635861956323532250475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082P08LogY ^ 2) * q11EdgeS001G035082P08LogH5)) = q11EdgeS001G035082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P08LogY ^ 2) 4 1 q11EdgeS001G035082P08LogH5 q11EdgeS001G035082P08LogH4 q11EdgeS001G035082P08LogH5_exact hBridge32
theorem q11EdgeS001G035082P08LogH3_exact : hsum (q11EdgeS001G035082P08LogY ^ 2) 3 3 = q11EdgeS001G035082P08LogH3 := by
  have hBridge1 : q11EdgeS001G035082P08LogY = N3.frac (-91392058843) (458363755045) := rfl
  have hInt2 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91392058843 : Int) * (-91392058843 : Int) * (210097331938952762952025 : Int) = (8352508419562374498649 : Int) * 458363755045 * 458363755045 := rfl
  have hBridge6 : (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogY) = N3.frac (8352508419562374498649) (210097331938952762952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P08LogY ^ 2) = (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogY) := pow_two q11EdgeS001G035082P08LogY
  have hBridge8 : (q11EdgeS001G035082P08LogY ^ 2) = N3.frac (8352508419562374498649) (210097331938952762952025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P08LogH3 = N3.frac (644209402345340601217934853549268394384069806409) (4369947999898783573678231256433373487852708461875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P08LogH4 = N3.frac (2386243227104541762960116) (20799635861956323532250475) := rfl
  have hInt19 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20799635861956323532250475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4369947999898783573678231256433373487852708461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8352508419562374498649 : Int) * (2386243227104541762960116 : Int) * (4369947999898783573678231256433373487852708461875 : Int) = (19931116645514376406758959773072181833682883284 : Int) * 210097331938952762952025 * 20799635861956323532250475 := rfl
  have hBridge23 : ((q11EdgeS001G035082P08LogY ^ 2) * q11EdgeS001G035082P08LogH4) = N3.frac (19931116645514376406758959773072181833682883284) (4369947999898783573678231256433373487852708461875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4369947999898783573678231256433373487852708461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4369947999898783573678231256433373487852708461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4369947999898783573678231256433373487852708461875 + (19931116645514376406758959773072181833682883284 : Int) * 7) * (4369947999898783573678231256433373487852708461875 : Int) = (644209402345340601217934853549268394384069806409 : Int) * 7 * 4369947999898783573678231256433373487852708461875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082P08LogY ^ 2) * q11EdgeS001G035082P08LogH4)) = N3.frac (644209402345340601217934853549268394384069806409) (4369947999898783573678231256433373487852708461875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4369947999898783573678231256433373487852708461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4369947999898783573678231256433373487852708461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (644209402345340601217934853549268394384069806409 : Int) * 4369947999898783573678231256433373487852708461875 = (644209402345340601217934853549268394384069806409 : Int) * 4369947999898783573678231256433373487852708461875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082P08LogY ^ 2) * q11EdgeS001G035082P08LogH4)) = q11EdgeS001G035082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P08LogY ^ 2) 3 2 q11EdgeS001G035082P08LogH4 q11EdgeS001G035082P08LogH3 q11EdgeS001G035082P08LogH4_exact hBridge32
theorem q11EdgeS001G035082P08LogH2_exact : hsum (q11EdgeS001G035082P08LogY ^ 2) 2 4 = q11EdgeS001G035082P08LogH2 := by
  have hBridge1 : q11EdgeS001G035082P08LogY = N3.frac (-91392058843) (458363755045) := rfl
  have hInt2 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91392058843 : Int) * (-91392058843 : Int) * (210097331938952762952025 : Int) = (8352508419562374498649 : Int) * 458363755045 * 458363755045 := rfl
  have hBridge6 : (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogY) = N3.frac (8352508419562374498649) (210097331938952762952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P08LogY ^ 2) = (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogY) := pow_two q11EdgeS001G035082P08LogY
  have hBridge8 : (q11EdgeS001G035082P08LogY ^ 2) = N3.frac (8352508419562374498649) (210097331938952762952025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P08LogH2 = N3.frac (189003647555190192144379563628729580319011345681809197093158024295350816) (918114415490697447438076541326473518357879386263909209856277722166546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P08LogH3 = N3.frac (644209402345340601217934853549268394384069806409) (4369947999898783573678231256433373487852708461875) := rfl
  have hInt19 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4369947999898783573678231256433373487852708461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (918114415490697447438076541326473518357879386263909209856277722166546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8352508419562374498649 : Int) * (644209402345340601217934853549268394384069806409 : Int) * (918114415490697447438076541326473518357879386263909209856277722166546875 : Int) = (5380764457050702656764255363434876647435468429027355121902479862041441 : Int) * 210097331938952762952025 * 4369947999898783573678231256433373487852708461875 := rfl
  have hBridge23 : ((q11EdgeS001G035082P08LogY ^ 2) * q11EdgeS001G035082P08LogH3) = N3.frac (5380764457050702656764255363434876647435468429027355121902479862041441) (918114415490697447438076541326473518357879386263909209856277722166546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (918114415490697447438076541326473518357879386263909209856277722166546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (918114415490697447438076541326473518357879386263909209856277722166546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 918114415490697447438076541326473518357879386263909209856277722166546875 + (5380764457050702656764255363434876647435468429027355121902479862041441 : Int) * 5) * (918114415490697447438076541326473518357879386263909209856277722166546875 : Int) = (189003647555190192144379563628729580319011345681809197093158024295350816 : Int) * 5 * 918114415490697447438076541326473518357879386263909209856277722166546875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082P08LogY ^ 2) * q11EdgeS001G035082P08LogH3)) = N3.frac (189003647555190192144379563628729580319011345681809197093158024295350816) (918114415490697447438076541326473518357879386263909209856277722166546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (918114415490697447438076541326473518357879386263909209856277722166546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (918114415490697447438076541326473518357879386263909209856277722166546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (189003647555190192144379563628729580319011345681809197093158024295350816 : Int) * 918114415490697447438076541326473518357879386263909209856277722166546875 = (189003647555190192144379563628729580319011345681809197093158024295350816 : Int) * 918114415490697447438076541326473518357879386263909209856277722166546875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082P08LogY ^ 2) * q11EdgeS001G035082P08LogH3)) = q11EdgeS001G035082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P08LogY ^ 2) 2 3 q11EdgeS001G035082P08LogH3 q11EdgeS001G035082P08LogH2 q11EdgeS001G035082P08LogH3_exact hBridge32
theorem q11EdgeS001G035082P08LogH1_exact : hsum (q11EdgeS001G035082P08LogY ^ 2) 1 5 = q11EdgeS001G035082P08LogH1 := by
  have hBridge1 : q11EdgeS001G035082P08LogY = N3.frac (-91392058843) (458363755045) := rfl
  have hInt2 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91392058843 : Int) * (-91392058843 : Int) * (210097331938952762952025 : Int) = (8352508419562374498649 : Int) * 458363755045 * 458363755045 := rfl
  have hBridge6 : (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogY) = N3.frac (8352508419562374498649) (210097331938952762952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P08LogY ^ 2) = (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogY) := pow_two q11EdgeS001G035082P08LogY
  have hBridge8 : (q11EdgeS001G035082P08LogY ^ 2) = N3.frac (8352508419562374498649) (210097331938952762952025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P08LogH1 = N3.frac (65876450927294944400677673378360986009309158800898494839265176084065130106813494423758085938209) (192893389109286656166326499092266315692304234912289892127145379241638791704661235729325538671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P08LogH2 = N3.frac (189003647555190192144379563628729580319011345681809197093158024295350816) (918114415490697447438076541326473518357879386263909209856277722166546875) := rfl
  have hInt19 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (918114415490697447438076541326473518357879386263909209856277722166546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192893389109286656166326499092266315692304234912289892127145379241638791704661235729325538671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8352508419562374498649 : Int) * (189003647555190192144379563628729580319011345681809197093158024295350816 : Int) * (192893389109286656166326499092266315692304234912289892127145379241638791704661235729325538671875 : Int) = (1578654557532725678568840347605547445207747163468530796883383003518866205259749180649573047584 : Int) * 210097331938952762952025 * 918114415490697447438076541326473518357879386263909209856277722166546875 := rfl
  have hBridge23 : ((q11EdgeS001G035082P08LogY ^ 2) * q11EdgeS001G035082P08LogH2) = N3.frac (1578654557532725678568840347605547445207747163468530796883383003518866205259749180649573047584) (192893389109286656166326499092266315692304234912289892127145379241638791704661235729325538671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (192893389109286656166326499092266315692304234912289892127145379241638791704661235729325538671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (192893389109286656166326499092266315692304234912289892127145379241638791704661235729325538671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 192893389109286656166326499092266315692304234912289892127145379241638791704661235729325538671875 + (1578654557532725678568840347605547445207747163468530796883383003518866205259749180649573047584 : Int) * 3) * (192893389109286656166326499092266315692304234912289892127145379241638791704661235729325538671875 : Int) = (65876450927294944400677673378360986009309158800898494839265176084065130106813494423758085938209 : Int) * 3 * 192893389109286656166326499092266315692304234912289892127145379241638791704661235729325538671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082P08LogY ^ 2) * q11EdgeS001G035082P08LogH2)) = N3.frac (65876450927294944400677673378360986009309158800898494839265176084065130106813494423758085938209) (192893389109286656166326499092266315692304234912289892127145379241638791704661235729325538671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (192893389109286656166326499092266315692304234912289892127145379241638791704661235729325538671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (192893389109286656166326499092266315692304234912289892127145379241638791704661235729325538671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65876450927294944400677673378360986009309158800898494839265176084065130106813494423758085938209 : Int) * 192893389109286656166326499092266315692304234912289892127145379241638791704661235729325538671875 = (65876450927294944400677673378360986009309158800898494839265176084065130106813494423758085938209 : Int) * 192893389109286656166326499092266315692304234912289892127145379241638791704661235729325538671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082P08LogY ^ 2) * q11EdgeS001G035082P08LogH2)) = q11EdgeS001G035082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P08LogY ^ 2) 1 4 q11EdgeS001G035082P08LogH2 q11EdgeS001G035082P08LogH1 q11EdgeS001G035082P08LogH2_exact hBridge32
theorem q11EdgeS001G035082P08LogH0_exact : hsum (q11EdgeS001G035082P08LogY ^ 2) 0 6 = q11EdgeS001G035082P08LogH0 := by
  have hBridge1 : q11EdgeS001G035082P08LogY = N3.frac (-91392058843) (458363755045) := rfl
  have hInt2 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91392058843 : Int) * (-91392058843 : Int) * (210097331938952762952025 : Int) = (8352508419562374498649 : Int) * 458363755045 * 458363755045 := rfl
  have hBridge6 : (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogY) = N3.frac (8352508419562374498649) (210097331938952762952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P08LogY ^ 2) = (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogY) := pow_two q11EdgeS001G035082P08LogY
  have hBridge8 : (q11EdgeS001G035082P08LogY ^ 2) = N3.frac (8352508419562374498649) (210097331938952762952025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P08LogH0 = N3.frac (41076620011544493049870454079449477965783371747087607310685407679550749688235385349907591501275359040946520066009776516) (40526386400523374433804643957744302221377472252236968146348518027489107770034054435848660340111634143930988922841796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P08LogH1 = N3.frac (65876450927294944400677673378360986009309158800898494839265176084065130106813494423758085938209) (192893389109286656166326499092266315692304234912289892127145379241638791704661235729325538671875) := rfl
  have hInt19 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (192893389109286656166326499092266315692304234912289892127145379241638791704661235729325538671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40526386400523374433804643957744302221377472252236968146348518027489107770034054435848660340111634143930988922841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8352508419562374498649 : Int) * (65876450927294944400677673378360986009309158800898494839265176084065130106813494423758085938209 : Int) * (40526386400523374433804643957744302221377472252236968146348518027489107770034054435848660340111634143930988922841796875 : Int) = (550233611021118616065810121705175744405899494850639164336889652061641918201330914058931161163724897015531143167979641 : Int) * 210097331938952762952025 * 192893389109286656166326499092266315692304234912289892127145379241638791704661235729325538671875 := rfl
  have hBridge23 : ((q11EdgeS001G035082P08LogY ^ 2) * q11EdgeS001G035082P08LogH1) = N3.frac (550233611021118616065810121705175744405899494850639164336889652061641918201330914058931161163724897015531143167979641) (40526386400523374433804643957744302221377472252236968146348518027489107770034054435848660340111634143930988922841796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40526386400523374433804643957744302221377472252236968146348518027489107770034054435848660340111634143930988922841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40526386400523374433804643957744302221377472252236968146348518027489107770034054435848660340111634143930988922841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40526386400523374433804643957744302221377472252236968146348518027489107770034054435848660340111634143930988922841796875 + (550233611021118616065810121705175744405899494850639164336889652061641918201330914058931161163724897015531143167979641 : Int) * 1) * (40526386400523374433804643957744302221377472252236968146348518027489107770034054435848660340111634143930988922841796875 : Int) = (41076620011544493049870454079449477965783371747087607310685407679550749688235385349907591501275359040946520066009776516 : Int) * 1 * 40526386400523374433804643957744302221377472252236968146348518027489107770034054435848660340111634143930988922841796875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082P08LogY ^ 2) * q11EdgeS001G035082P08LogH1)) = N3.frac (41076620011544493049870454079449477965783371747087607310685407679550749688235385349907591501275359040946520066009776516) (40526386400523374433804643957744302221377472252236968146348518027489107770034054435848660340111634143930988922841796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40526386400523374433804643957744302221377472252236968146348518027489107770034054435848660340111634143930988922841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40526386400523374433804643957744302221377472252236968146348518027489107770034054435848660340111634143930988922841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41076620011544493049870454079449477965783371747087607310685407679550749688235385349907591501275359040946520066009776516 : Int) * 40526386400523374433804643957744302221377472252236968146348518027489107770034054435848660340111634143930988922841796875 = (41076620011544493049870454079449477965783371747087607310685407679550749688235385349907591501275359040946520066009776516 : Int) * 40526386400523374433804643957744302221377472252236968146348518027489107770034054435848660340111634143930988922841796875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082P08LogY ^ 2) * q11EdgeS001G035082P08LogH1)) = q11EdgeS001G035082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P08LogY ^ 2) 0 5 q11EdgeS001G035082P08LogH1 q11EdgeS001G035082P08LogH0 q11EdgeS001G035082P08LogH1_exact hBridge32
theorem q11EdgeS001G035082P08LogP0_exact : (q11EdgeS001G035082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G035082P08LogP0 := by
  have hBridge1 : q11EdgeS001G035082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G035082P08LogP1_exact : (q11EdgeS001G035082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G035082P08LogP1 := by
  have hBridge1 : q11EdgeS001G035082P08LogP1 = N3.frac (8352508419562374498649) (210097331938952762952025) := rfl
  have hBridge2 : q11EdgeS001G035082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082P08LogY = N3.frac (-91392058843) (458363755045) := rfl
  have hInt4 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91392058843 : Int) * (-91392058843 : Int) * (210097331938952762952025 : Int) = (8352508419562374498649 : Int) * 458363755045 * 458363755045 := rfl
  have hBridge8 : (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogY) = N3.frac (8352508419562374498649) (210097331938952762952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P08LogY ^ 2) = (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogY) := pow_two q11EdgeS001G035082P08LogY
  have hBridge10 : (q11EdgeS001G035082P08LogY ^ 2) = N3.frac (8352508419562374498649) (210097331938952762952025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8352508419562374498649 : Int) * (210097331938952762952025 : Int) = (8352508419562374498649 : Int) * 1 * 210097331938952762952025 := rfl
  have hBridge15 : (q11EdgeS001G035082P08LogP0 * (q11EdgeS001G035082P08LogY ^ 2)) = N3.frac (8352508419562374498649) (210097331938952762952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8352508419562374498649 : Int) * 210097331938952762952025 = (8352508419562374498649 : Int) * 210097331938952762952025 := rfl
  have hBridge19 : (q11EdgeS001G035082P08LogP0 * (q11EdgeS001G035082P08LogY ^ 2)) = q11EdgeS001G035082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P08LogY ^ 2) 0 q11EdgeS001G035082P08LogP0 q11EdgeS001G035082P08LogP1 q11EdgeS001G035082P08LogP0_exact hBridge19
theorem q11EdgeS001G035082P08LogP2_exact : (q11EdgeS001G035082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G035082P08LogP2 := by
  have hBridge1 : q11EdgeS001G035082P08LogP2 = N3.frac (69764396898860355030509618328592714102825201) (44140888887866500744224558145791651392451600625) := rfl
  have hBridge2 : q11EdgeS001G035082P08LogP1 = N3.frac (8352508419562374498649) (210097331938952762952025) := rfl
  have hBridge3 : q11EdgeS001G035082P08LogY = N3.frac (-91392058843) (458363755045) := rfl
  have hInt4 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91392058843 : Int) * (-91392058843 : Int) * (210097331938952762952025 : Int) = (8352508419562374498649 : Int) * 458363755045 * 458363755045 := rfl
  have hBridge8 : (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogY) = N3.frac (8352508419562374498649) (210097331938952762952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P08LogY ^ 2) = (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogY) := pow_two q11EdgeS001G035082P08LogY
  have hBridge10 : (q11EdgeS001G035082P08LogY ^ 2) = N3.frac (8352508419562374498649) (210097331938952762952025) := hBridge9.trans hBridge8
  have hInt11 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44140888887866500744224558145791651392451600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8352508419562374498649 : Int) * (8352508419562374498649 : Int) * (44140888887866500744224558145791651392451600625 : Int) = (69764396898860355030509618328592714102825201 : Int) * 210097331938952762952025 * 210097331938952762952025 := rfl
  have hBridge15 : (q11EdgeS001G035082P08LogP1 * (q11EdgeS001G035082P08LogY ^ 2)) = N3.frac (69764396898860355030509618328592714102825201) (44140888887866500744224558145791651392451600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44140888887866500744224558145791651392451600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44140888887866500744224558145791651392451600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69764396898860355030509618328592714102825201 : Int) * 44140888887866500744224558145791651392451600625 = (69764396898860355030509618328592714102825201 : Int) * 44140888887866500744224558145791651392451600625 := rfl
  have hBridge19 : (q11EdgeS001G035082P08LogP1 * (q11EdgeS001G035082P08LogY ^ 2)) = q11EdgeS001G035082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P08LogY ^ 2) 1 q11EdgeS001G035082P08LogP1 q11EdgeS001G035082P08LogP2 q11EdgeS001G035082P08LogP1_exact hBridge19
theorem q11EdgeS001G035082P08LogP3_exact : (q11EdgeS001G035082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G035082P08LogP3 := by
  have hBridge1 : q11EdgeS001G035082P08LogP3 = N3.frac (582707712483422324627207031469792344672422191973157733246857653449) (9273882984754519671091682235620944629877569558221305150063411335015625) := rfl
  have hBridge2 : q11EdgeS001G035082P08LogP2 = N3.frac (69764396898860355030509618328592714102825201) (44140888887866500744224558145791651392451600625) := rfl
  have hBridge3 : q11EdgeS001G035082P08LogY = N3.frac (-91392058843) (458363755045) := rfl
  have hInt4 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91392058843 : Int) * (-91392058843 : Int) * (210097331938952762952025 : Int) = (8352508419562374498649 : Int) * 458363755045 * 458363755045 := rfl
  have hBridge8 : (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogY) = N3.frac (8352508419562374498649) (210097331938952762952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P08LogY ^ 2) = (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogY) := pow_two q11EdgeS001G035082P08LogY
  have hBridge10 : (q11EdgeS001G035082P08LogY ^ 2) = N3.frac (8352508419562374498649) (210097331938952762952025) := hBridge9.trans hBridge8
  have hInt11 : (44140888887866500744224558145791651392451600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9273882984754519671091682235620944629877569558221305150063411335015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69764396898860355030509618328592714102825201 : Int) * (8352508419562374498649 : Int) * (9273882984754519671091682235620944629877569558221305150063411335015625 : Int) = (582707712483422324627207031469792344672422191973157733246857653449 : Int) * 44140888887866500744224558145791651392451600625 * 210097331938952762952025 := rfl
  have hBridge15 : (q11EdgeS001G035082P08LogP2 * (q11EdgeS001G035082P08LogY ^ 2)) = N3.frac (582707712483422324627207031469792344672422191973157733246857653449) (9273882984754519671091682235620944629877569558221305150063411335015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9273882984754519671091682235620944629877569558221305150063411335015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9273882984754519671091682235620944629877569558221305150063411335015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (582707712483422324627207031469792344672422191973157733246857653449 : Int) * 9273882984754519671091682235620944629877569558221305150063411335015625 = (582707712483422324627207031469792344672422191973157733246857653449 : Int) * 9273882984754519671091682235620944629877569558221305150063411335015625 := rfl
  have hBridge19 : (q11EdgeS001G035082P08LogP2 * (q11EdgeS001G035082P08LogY ^ 2)) = q11EdgeS001G035082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P08LogY ^ 2) 2 q11EdgeS001G035082P08LogP2 q11EdgeS001G035082P08LogP3 q11EdgeS001G035082P08LogP2_exact hBridge19
theorem q11EdgeS001G035082P08LogP4_exact : (q11EdgeS001G035082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G035082P08LogP4 := by
  have hBridge1 : q11EdgeS001G035082P08LogP4 = N3.frac (4867071074661716322048068035343398183206108191001525825306700968027455738944049960690401) (1948418071810976324912388879719861774669739746588786789163084638804432239441022583124500390625) := rfl
  have hBridge2 : q11EdgeS001G035082P08LogP3 = N3.frac (582707712483422324627207031469792344672422191973157733246857653449) (9273882984754519671091682235620944629877569558221305150063411335015625) := rfl
  have hBridge3 : q11EdgeS001G035082P08LogY = N3.frac (-91392058843) (458363755045) := rfl
  have hInt4 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91392058843 : Int) * (-91392058843 : Int) * (210097331938952762952025 : Int) = (8352508419562374498649 : Int) * 458363755045 * 458363755045 := rfl
  have hBridge8 : (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogY) = N3.frac (8352508419562374498649) (210097331938952762952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P08LogY ^ 2) = (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogY) := pow_two q11EdgeS001G035082P08LogY
  have hBridge10 : (q11EdgeS001G035082P08LogY ^ 2) = N3.frac (8352508419562374498649) (210097331938952762952025) := hBridge9.trans hBridge8
  have hInt11 : (9273882984754519671091682235620944629877569558221305150063411335015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1948418071810976324912388879719861774669739746588786789163084638804432239441022583124500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (582707712483422324627207031469792344672422191973157733246857653449 : Int) * (8352508419562374498649 : Int) * (1948418071810976324912388879719861774669739746588786789163084638804432239441022583124500390625 : Int) = (4867071074661716322048068035343398183206108191001525825306700968027455738944049960690401 : Int) * 9273882984754519671091682235620944629877569558221305150063411335015625 * 210097331938952762952025 := rfl
  have hBridge15 : (q11EdgeS001G035082P08LogP3 * (q11EdgeS001G035082P08LogY ^ 2)) = N3.frac (4867071074661716322048068035343398183206108191001525825306700968027455738944049960690401) (1948418071810976324912388879719861774669739746588786789163084638804432239441022583124500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1948418071810976324912388879719861774669739746588786789163084638804432239441022583124500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1948418071810976324912388879719861774669739746588786789163084638804432239441022583124500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4867071074661716322048068035343398183206108191001525825306700968027455738944049960690401 : Int) * 1948418071810976324912388879719861774669739746588786789163084638804432239441022583124500390625 = (4867071074661716322048068035343398183206108191001525825306700968027455738944049960690401 : Int) * 1948418071810976324912388879719861774669739746588786789163084638804432239441022583124500390625 := rfl
  have hBridge19 : (q11EdgeS001G035082P08LogP3 * (q11EdgeS001G035082P08LogY ^ 2)) = q11EdgeS001G035082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P08LogY ^ 2) 3 q11EdgeS001G035082P08LogP3 q11EdgeS001G035082P08LogP4 q11EdgeS001G035082P08LogP3_exact hBridge19
theorem q11EdgeS001G035082P08LogP5_exact : (q11EdgeS001G035082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G035082P08LogP5 := by
  have hBridge1 : q11EdgeS001G035082P08LogP5 = N3.frac (40652252129720479812398135951776165367553609043397617043069078511765655796234646866278891326290891420281768249) (409357438389124994280854989472164668902802750022595637841904222499889977475091458947966266061733678221525140634765625) := rfl
  have hBridge2 : q11EdgeS001G035082P08LogP4 = N3.frac (4867071074661716322048068035343398183206108191001525825306700968027455738944049960690401) (1948418071810976324912388879719861774669739746588786789163084638804432239441022583124500390625) := rfl
  have hBridge3 : q11EdgeS001G035082P08LogY = N3.frac (-91392058843) (458363755045) := rfl
  have hInt4 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91392058843 : Int) * (-91392058843 : Int) * (210097331938952762952025 : Int) = (8352508419562374498649 : Int) * 458363755045 * 458363755045 := rfl
  have hBridge8 : (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogY) = N3.frac (8352508419562374498649) (210097331938952762952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P08LogY ^ 2) = (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogY) := pow_two q11EdgeS001G035082P08LogY
  have hBridge10 : (q11EdgeS001G035082P08LogY ^ 2) = N3.frac (8352508419562374498649) (210097331938952762952025) := hBridge9.trans hBridge8
  have hInt11 : (1948418071810976324912388879719861774669739746588786789163084638804432239441022583124500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (409357438389124994280854989472164668902802750022595637841904222499889977475091458947966266061733678221525140634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4867071074661716322048068035343398183206108191001525825306700968027455738944049960690401 : Int) * (8352508419562374498649 : Int) * (409357438389124994280854989472164668902802750022595637841904222499889977475091458947966266061733678221525140634765625 : Int) = (40652252129720479812398135951776165367553609043397617043069078511765655796234646866278891326290891420281768249 : Int) * 1948418071810976324912388879719861774669739746588786789163084638804432239441022583124500390625 * 210097331938952762952025 := rfl
  have hBridge15 : (q11EdgeS001G035082P08LogP4 * (q11EdgeS001G035082P08LogY ^ 2)) = N3.frac (40652252129720479812398135951776165367553609043397617043069078511765655796234646866278891326290891420281768249) (409357438389124994280854989472164668902802750022595637841904222499889977475091458947966266061733678221525140634765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (409357438389124994280854989472164668902802750022595637841904222499889977475091458947966266061733678221525140634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (409357438389124994280854989472164668902802750022595637841904222499889977475091458947966266061733678221525140634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40652252129720479812398135951776165367553609043397617043069078511765655796234646866278891326290891420281768249 : Int) * 409357438389124994280854989472164668902802750022595637841904222499889977475091458947966266061733678221525140634765625 = (40652252129720479812398135951776165367553609043397617043069078511765655796234646866278891326290891420281768249 : Int) * 409357438389124994280854989472164668902802750022595637841904222499889977475091458947966266061733678221525140634765625 := rfl
  have hBridge19 : (q11EdgeS001G035082P08LogP4 * (q11EdgeS001G035082P08LogY ^ 2)) = q11EdgeS001G035082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P08LogY ^ 2) 4 q11EdgeS001G035082P08LogP4 q11EdgeS001G035082P08LogP5 q11EdgeS001G035082P08LogP4_exact hBridge19
theorem q11EdgeS001G035082P08LogP6_exact : (q11EdgeS001G035082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G035082P08LogP6 := by
  have hBridge1 : q11EdgeS001G035082P08LogP6 = N3.frac (339548278187662777660179268464122126516290012408458810414183651236251901461434666176270567438217897084752731387195643300346581595601) (86004905614919398534230157111784614495578465536547253789929201755926333233339940977676447765132613033584542918706187283345963829218994140625) := rfl
  have hBridge2 : q11EdgeS001G035082P08LogP5 = N3.frac (40652252129720479812398135951776165367553609043397617043069078511765655796234646866278891326290891420281768249) (409357438389124994280854989472164668902802750022595637841904222499889977475091458947966266061733678221525140634765625) := rfl
  have hBridge3 : q11EdgeS001G035082P08LogY = N3.frac (-91392058843) (458363755045) := rfl
  have hInt4 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91392058843 : Int) * (-91392058843 : Int) * (210097331938952762952025 : Int) = (8352508419562374498649 : Int) * 458363755045 * 458363755045 := rfl
  have hBridge8 : (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogY) = N3.frac (8352508419562374498649) (210097331938952762952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P08LogY ^ 2) = (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogY) := pow_two q11EdgeS001G035082P08LogY
  have hBridge10 : (q11EdgeS001G035082P08LogY ^ 2) = N3.frac (8352508419562374498649) (210097331938952762952025) := hBridge9.trans hBridge8
  have hInt11 : (409357438389124994280854989472164668902802750022595637841904222499889977475091458947966266061733678221525140634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86004905614919398534230157111784614495578465536547253789929201755926333233339940977676447765132613033584542918706187283345963829218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40652252129720479812398135951776165367553609043397617043069078511765655796234646866278891326290891420281768249 : Int) * (8352508419562374498649 : Int) * (86004905614919398534230157111784614495578465536547253789929201755926333233339940977676447765132613033584542918706187283345963829218994140625 : Int) = (339548278187662777660179268464122126516290012408458810414183651236251901461434666176270567438217897084752731387195643300346581595601 : Int) * 409357438389124994280854989472164668902802750022595637841904222499889977475091458947966266061733678221525140634765625 * 210097331938952762952025 := rfl
  have hBridge15 : (q11EdgeS001G035082P08LogP5 * (q11EdgeS001G035082P08LogY ^ 2)) = N3.frac (339548278187662777660179268464122126516290012408458810414183651236251901461434666176270567438217897084752731387195643300346581595601) (86004905614919398534230157111784614495578465536547253789929201755926333233339940977676447765132613033584542918706187283345963829218994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (86004905614919398534230157111784614495578465536547253789929201755926333233339940977676447765132613033584542918706187283345963829218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (86004905614919398534230157111784614495578465536547253789929201755926333233339940977676447765132613033584542918706187283345963829218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (339548278187662777660179268464122126516290012408458810414183651236251901461434666176270567438217897084752731387195643300346581595601 : Int) * 86004905614919398534230157111784614495578465536547253789929201755926333233339940977676447765132613033584542918706187283345963829218994140625 = (339548278187662777660179268464122126516290012408458810414183651236251901461434666176270567438217897084752731387195643300346581595601 : Int) * 86004905614919398534230157111784614495578465536547253789929201755926333233339940977676447765132613033584542918706187283345963829218994140625 := rfl
  have hBridge19 : (q11EdgeS001G035082P08LogP5 * (q11EdgeS001G035082P08LogY ^ 2)) = q11EdgeS001G035082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P08LogY ^ 2) 5 q11EdgeS001G035082P08LogP5 q11EdgeS001G035082P08LogP6 q11EdgeS001G035082P08LogP5_exact hBridge19
def q11EdgeS001G035082P08LogPositive : QI := ⟨((317712347973 : Rat) / 1099511627776), ((317712351581 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G035082P08LogPositive_exact : logPos q11EdgeS001G035082P08LogArgument q11EdgeS001G035082P08LogK = q11EdgeS001G035082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G035082P08LogArgument q11EdgeS001G035082P08LogK q11EdgeS001G035082P08LogDown q11EdgeS001G035082P08LogUp q11EdgeS001G035082P08LogY q11EdgeS001G035082P08LogH0 q11EdgeS001G035082P08LogP6 q11EdgeS001G035082P08LogPositive
    q11EdgeS001G035082P08LogDown_exact q11EdgeS001G035082P08LogUp_exact q11EdgeS001G035082P08LogY_exact q11EdgeS001G035082P08LogH0_exact q11EdgeS001G035082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P08LogDown = N3.frac (183485848101) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G035082P08LogUp = N3.frac (733943392405) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G035082P08LogY = N3.frac (-91392058843) (458363755045) := rfl
  have hBridge7 : q11EdgeS001G035082P08LogH0 = N3.frac (41076620011544493049870454079449477965783371747087607310685407679550749688235385349907591501275359040946520066009776516) (40526386400523374433804643957744302221377472252236968146348518027489107770034054435848660340111634143930988922841796875) := rfl
  have hBridge8 : q11EdgeS001G035082P08LogP6 = N3.frac (339548278187662777660179268464122126516290012408458810414183651236251901461434666176270567438217897084752731387195643300346581595601) (86004905614919398534230157111784614495578465536547253789929201755926333233339940977676447765132613033584542918706187283345963829218994140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (183485848101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183485848100 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G035082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (458363755045 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458363755044 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-91392058843 : Int) * 1 < (0 : Int) * 458363755045 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91392058842 rfl
  have hBridge16 : q11EdgeS001G035082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G035082P08LogY) = N3.frac (91392058843) (458363755045) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-91392058843) (458363755045))
  have hInt18 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40526386400523374433804643957744302221377472252236968146348518027489107770034054435848660340111634143930988922841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18575826648948515258773247390430948674143913053905630120726359828350783970309495518741531014826335460703442080014065788100146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-91392058843 : Int) * (41076620011544493049870454079449477965783371747087607310685407679550749688235385349907591501275359040946520066009776516 : Int) * (18575826648948515258773247390430948674143913053905630120726359828350783970309495518741531014826335460703442080014065788100146484375 : Int) = (-3754076873166625648126365072756176087294505851300774321214237761310946203311972242733534747096964323016136408288845739563551530988 : Int) * 458363755045 * 40526386400523374433804643957744302221377472252236968146348518027489107770034054435848660340111634143930988922841796875 := rfl
  have hBridge22 : (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogH0) = N3.frac (-3754076873166625648126365072756176087294505851300774321214237761310946203311972242733534747096964323016136408288845739563551530988) (18575826648948515258773247390430948674143913053905630120726359828350783970309495518741531014826335460703442080014065788100146484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (18575826648948515258773247390430948674143913053905630120726359828350783970309495518741531014826335460703442080014065788100146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18575826648948515258773247390430948674143913053905630120726359828350783970309495518741531014826335460703442080014065788100146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3754076873166625648126365072756176087294505851300774321214237761310946203311972242733534747096964323016136408288845739563551530988 : Int) * (18575826648948515258773247390430948674143913053905630120726359828350783970309495518741531014826335460703442080014065788100146484375 : Int) = (-7508153746333251296252730145512352174589011702601548642428475522621892406623944485467069494193928646032272816577691479127103061976 : Int) * 1 * 18575826648948515258773247390430948674143913053905630120726359828350783970309495518741531014826335460703442080014065788100146484375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogH0)) = N3.frac (-7508153746333251296252730145512352174589011702601548642428475522621892406623944485467069494193928646032272816577691479127103061976) (18575826648948515258773247390430948674143913053905630120726359828350783970309495518741531014826335460703442080014065788100146484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (86004905614919398534230157111784614495578465536547253789929201755926333233339940977676447765132613033584542918706187283345963829218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39421531489945260287162603782037907721451084012770919931234556521545801683231671533506445116682982732466719788688132176269483372605565243934727783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91392058843 : Int) * (339548278187662777660179268464122126516290012408458810414183651236251901461434666176270567438217897084752731387195643300346581595601 : Int) * (39421531489945260287162603782037907721451084012770919931234556521545801683231671533506445116682982732466719788688132176269483372605565243934727783203125 : Int) = (31032016220166209972559929561401743620915067412087067752314853455592123473134074706381781509602609817425439785043557249258513507479067421949643 : Int) * 458363755045 * 86004905614919398534230157111784614495578465536547253789929201755926333233339940977676447765132613033584542918706187283345963829218994140625 := rfl
  have hBridge32 : ((-q11EdgeS001G035082P08LogY) * q11EdgeS001G035082P08LogP6) = N3.frac (31032016220166209972559929561401743620915067412087067752314853455592123473134074706381781509602609817425439785043557249258513507479067421949643) (39421531489945260287162603782037907721451084012770919931234556521545801683231671533506445116682982732466719788688132176269483372605565243934727783203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (458363755045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-91392058843 : Int) * (-91392058843 : Int) * (210097331938952762952025 : Int) = (8352508419562374498649 : Int) * 458363755045 * 458363755045 := rfl
  have hBridge37 : (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogY) = N3.frac (8352508419562374498649) (210097331938952762952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G035082P08LogY ^ 2) = (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogY) := pow_two q11EdgeS001G035082P08LogY
  have hBridge39 : (q11EdgeS001G035082P08LogY ^ 2) = N3.frac (8352508419562374498649) (210097331938952762952025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 210097331938952762952025 - (8352508419562374498649 : Int) * 1) * (210097331938952762952025 : Int) = (201744823519390388453376 : Int) * 1 * 210097331938952762952025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G035082P08LogY ^ 2)) = N3.frac (201744823519390388453376) (210097331938952762952025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (39421531489945260287162603782037907721451084012770919931234556521545801683231671533506445116682982732466719788688132176269483372605565243934727783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (210097331938952762952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (37854311808271789555898496030197404586714607510538334973781706702232415441318056854842401497188003323918018897515290309459959498703278755020800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (201744823519390388453376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (31032016220166209972559929561401743620915067412087067752314853455592123473134074706381781509602609817425439785043557249258513507479067421949643 : Int) * 210097331938952762952025 * (37854311808271789555898496030197404586714607510538334973781706702232415441318056854842401497188003323918018897515290309459959498703278755020800000000000 : Int) = (31032016220166209972559929561401743620915067412087067752314853455592123473134074706381781509602609817425439785043557249258513507479067421949643 : Int) * 39421531489945260287162603782037907721451084012770919931234556521545801683231671533506445116682982732466719788688132176269483372605565243934727783203125 * (201744823519390388453376 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G035082P08LogY) * q11EdgeS001G035082P08LogP6) / ((1 : Rat) - (q11EdgeS001G035082P08LogY ^ 2))) = N3.frac (31032016220166209972559929561401743620915067412087067752314853455592123473134074706381781509602609817425439785043557249258513507479067421949643) (37854311808271789555898496030197404586714607510538334973781706702232415441318056854842401497188003323918018897515290309459959498703278755020800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37854311808271789555898496030197404586714607510538334973781706702232415441318056854842401497188003323918018897515290309459959498703278755020800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (18927155904135894777949248015098702293357303755269167486890853351116207720659028427421200748594001661959009448757645154729979749351639377510400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (31032016220166209972559929561401743620915067412087067752314853455592123473134074706381781509602609817425439785043557249258513507479067421949643 : Int) * (18927155904135894777949248015098702293357303755269167486890853351116207720659028427421200748594001661959009448757645154729979749351639377510400000000000 : Int) = (31032016220166209972559929561401743620915067412087067752314853455592123473134074706381781509602609817425439785043557249258513507479067421949643 : Int) * 1 * 37854311808271789555898496030197404586714607510538334973781706702232415441318056854842401497188003323918018897515290309459959498703278755020800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G035082P08LogY) * q11EdgeS001G035082P08LogP6) / ((1 : Rat) - (q11EdgeS001G035082P08LogY ^ 2)))) = N3.frac (31032016220166209972559929561401743620915067412087067752314853455592123473134074706381781509602609817425439785043557249258513507479067421949643) (18927155904135894777949248015098702293357303755269167486890853351116207720659028427421200748594001661959009448757645154729979749351639377510400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G035082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G035082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G035082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G035082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((733943392405 : Int) * 274877906944 - (183485848101 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G035082P08LogUp - q11EdgeS001G035082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733943392404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (183485848101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (733943392404 : Int) = (1 : Int) * 1099511627776 * (183485848101 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G035082P08LogUp - q11EdgeS001G035082P08LogDown) / q11EdgeS001G035082P08LogDown) = N3.frac (1) (733943392404) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (18575826648948515258773247390430948674143913053905630120726359828350783970309495518741531014826335460703442080014065788100146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (18927155904135894777949248015098702293357303755269167486890853351116207720659028427421200748594001661959009448757645154729979749351639377510400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (124919228967296905534465036899651435136158204784776505413479632117366970956349587620979924940720410968929462361800458021217866345720819891568640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7508153746333251296252730145512352174589011702601548642428475522621892406623944485467069494193928646032272816577691479127103061976 : Int) * 18927155904135894777949248015098702293357303755269167486890853351116207720659028427421200748594001661959009448757645154729979749351639377510400000000000 - (31032016220166209972559929561401743620915067412087067752314853455592123473134074706381781509602609817425439785043557249258513507479067421949643 : Int) * 18575826648948515258773247390430948674143913053905630120726359828350783970309495518741531014826335460703442080014065788100146484375) * (124919228967296905534465036899651435136158204784776505413479632117366970956349587620979924940720410968929462361800458021217866345720819891568640000000000 : Int) = (-50491038621826359474854495399993746098683511261056670874769640930000201498645738279260472914706181404173124040836611439713255569037974581509583802015343 : Int) * 18575826648948515258773247390430948674143913053905630120726359828350783970309495518741531014826335460703442080014065788100146484375 * 18927155904135894777949248015098702293357303755269167486890853351116207720659028427421200748594001661959009448757645154729979749351639377510400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082P08LogY) * q11EdgeS001G035082P08LogP6) / ((1 : Rat) - (q11EdgeS001G035082P08LogY ^ 2))))) = N3.frac (-50491038621826359474854495399993746098683511261056670874769640930000201498645738279260472914706181404173124040836611439713255569037974581509583802015343) (124919228967296905534465036899651435136158204784776505413479632117366970956349587620979924940720410968929462361800458021217866345720819891568640000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G035082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (124919228967296905534465036899651435136158204784776505413479632117366970956349587620979924940720410968929462361800458021217866345720819891568640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6099571726918794215550050629865792731257724843006665303392560161980809128728007208055660397496113816842258904384787989317278630162149408768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-50491038621826359474854495399993746098683511261056670874769640930000201498645738279260472914706181404173124040836611439713255569037974581509583802015343 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 124919228967296905534465036899651435136158204784776505413479632117366970956349587620979924940720410968929462361800458021217866345720819891568640000000000) * (6099571726918794215550050629865792731257724843006665303392560161980809128728007208055660397496113816842258904384787989317278630162149408768000000000000000000000 : Int) = (1762518199930553668716429339804601269201226056940326283482101087623680252611145551068061188272255645461842105324517789835356529395433325963980487231600952846381 : Int) * 124919228967296905534465036899651435136158204784776505413479632117366970956349587620979924940720410968929462361800458021217866345720819891568640000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082P08LogY) * q11EdgeS001G035082P08LogP6) / ((1 : Rat) - (q11EdgeS001G035082P08LogY ^ 2))))) + ((q11EdgeS001G035082P08LogK : Rat) * L2.lo)) = N3.frac (1762518199930553668716429339804601269201226056940326283482101087623680252611145551068061188272255645461842105324517789835356529395433325963980487231600952846381) (6099571726918794215550050629865792731257724843006665303392560161980809128728007208055660397496113816842258904384787989317278630162149408768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (18575826648948515258773247390430948674143913053905630120726359828350783970309495518741531014826335460703442080014065788100146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (18927155904135894777949248015098702293357303755269167486890853351116207720659028427421200748594001661959009448757645154729979749351639377510400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (624596144836484527672325184498257175680791023923882527067398160586834854781747938104899624703602054844647311809002290106089331728604099457843200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7508153746333251296252730145512352174589011702601548642428475522621892406623944485467069494193928646032272816577691479127103061976 : Int) * 18927155904135894777949248015098702293357303755269167486890853351116207720659028427421200748594001661959009448757645154729979749351639377510400000000000 + (31032016220166209972559929561401743620915067412087067752314853455592123473134074706381781509602609817425439785043557249258513507479067421949643 : Int) * 18575826648948515258773247390430948674143913053905630120726359828350783970309495518741531014826335460703442080014065788100146484375) * (624596144836484527672325184498257175680791023923882527067398160586834854781747938104899624703602054844647311809002290106089331728604099457843200000000000 : Int) = (-252455191061018726843302618811013379440902477324888905176101732997220679424148542169453433952333327387093372254104031385691499394127981413929469161400277 : Int) * 18575826648948515258773247390430948674143913053905630120726359828350783970309495518741531014826335460703442080014065788100146484375 * 18927155904135894777949248015098702293357303755269167486890853351116207720659028427421200748594001661959009448757645154729979749351639377510400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P08LogY) * q11EdgeS001G035082P08LogP6) / ((1 : Rat) - (q11EdgeS001G035082P08LogY ^ 2))))) = N3.frac (-252455191061018726843302618811013379440902477324888905176101732997220679424148542169453433952333327387093372254104031385691499394127981413929469161400277) (624596144836484527672325184498257175680791023923882527067398160586834854781747938104899624703602054844647311809002290106089331728604099457843200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (624596144836484527672325184498257175680791023923882527067398160586834854781747938104899624703602054844647311809002290106089331728604099457843200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733943392404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (624596144836484527672325184498257175680791023923882527067398160586834854781747938104899624703602054844647311809002290106089331728604099457843200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-252455191061018726843302618811013379440902477324888905176101732997220679424148542169453433952333327387093372254104031385691499394127981413929469161400277 : Int) * 733943392404 + (1 : Int) * 624596144836484527672325184498257175680791023923882527067398160586834854781747938104899624703602054844647311809002290106089331728604099457843200000000000) * (624596144836484527672325184498257175680791023923882527067398160586834854781747938104899624703602054844647311809002290106089331728604099457843200000000000 : Int) = (-252455191060167712785133027922222039978271882467270743390885816555206895453717664401256737224319957458713118366922736698883066031142567065948669161400277 : Int) * 624596144836484527672325184498257175680791023923882527067398160586834854781747938104899624703602054844647311809002290106089331728604099457843200000000000 * 733943392404 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P08LogY) * q11EdgeS001G035082P08LogP6) / ((1 : Rat) - (q11EdgeS001G035082P08LogY ^ 2))))) + ((q11EdgeS001G035082P08LogUp - q11EdgeS001G035082P08LogDown) / q11EdgeS001G035082P08LogDown)) = N3.frac (-252455191060167712785133027922222039978271882467270743390885816555206895453717664401256737224319957458713118366922736698883066031142567065948669161400277) (624596144836484527672325184498257175680791023923882527067398160586834854781747938104899624703602054844647311809002290106089331728604099457843200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G035082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (624596144836484527672325184498257175680791023923882527067398160586834854781747938104899624703602054844647311809002290106089331728604099457843200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6099571726918794215550050629865792731257724843006665303392560161980809128728007208055660397496113816842258904384787989317278630162149408768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-252455191060167712785133027922222039978271882467270743390885816555206895453717664401256737224319957458713118366922736698883066031142567065948669161400277 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 624596144836484527672325184498257175680791023923882527067398160586834854781747938104899624703602054844647311809002290106089331728604099457843200000000000) * (6099571726918794215550050629865792731257724843006665303392560161980809128728007208055660397496113816842258904384787989317278630162149408768000000000000000000000 : Int) = (1762518219939968557288343843931390087978745578644533980343850883704910668300387984228534451983121831987793291476509221031917653671373835062665440165243942098899 : Int) * 624596144836484527672325184498257175680791023923882527067398160586834854781747938104899624703602054844647311809002290106089331728604099457843200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P08LogY) * q11EdgeS001G035082P08LogP6) / ((1 : Rat) - (q11EdgeS001G035082P08LogY ^ 2))))) + ((q11EdgeS001G035082P08LogUp - q11EdgeS001G035082P08LogDown) / q11EdgeS001G035082P08LogDown)) + ((q11EdgeS001G035082P08LogK : Rat) * L2.hi)) = N3.frac (1762518219939968557288343843931390087978745578644533980343850883704910668300387984228534451983121831987793291476509221031917653671373835062665440165243942098899) (6099571726918794215550050629865792731257724843006665303392560161980809128728007208055660397496113816842258904384787989317278630162149408768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6099571726918794215550050629865792731257724843006665303392560161980809128728007208055660397496113816842258904384787989317278630162149408768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (317712347973 : Int) * 6099571726918794215550050629865792731257724843006665303392560161980809128728007208055660397496113816842258904384787989317278630162149408768000000000000000000000 ≤ (1762518199930553668716429339804601269201226056940326283482101087623680252611145551068061188272255645461842105324517789835356529395433325963980487231600952846381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1371995522912618649353604751227287895783771618158696611108607417699942258272307519995794909154611439597894674340489825409303039418756633055147570596993780678656 rfl
  have hInt115 : (1762518199930553668716429339804601269201226056940326283482101087623680252611145551068061188272255645461842105324517789835356529395433325963980487231600952846381 : Int) * 1099511627776 < ((317712347973 : Int)+1) * 6099571726918794215550050629865792731257724843006665303392560161980809128728007208055660397496113816842258904384787989317278630162149408768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4727576204006175566196445878638504835473953224847968692283952744280866870455699688059865488341502377244364230044298163907975590743392775712852429403006219321343 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082P08LogY) * q11EdgeS001G035082P08LogP6) / ((1 : Rat) - (q11EdgeS001G035082P08LogY ^ 2))))) + ((q11EdgeS001G035082P08LogK : Rat) * L2.lo))) = N3.frac (317712347973) 1099511627776 := root129_rdn_cert (317712347973 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6099571726918794215550050629865792731257724843006665303392560161980809128728007208055660397496113816842258904384787989317278630162149408768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((317712351581 : Int)-1) * 6099571726918794215550050629865792731257724843006665303392560161980809128728007208055660397496113816842258904384787989317278630162149408768000000000000000000000 < (1762518219939968557288343843931390087978745578644533980343850883704910668300387984228534451983121831987793291476509221031917653671373835062665440165243942098899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 801111505857259629470426447179669953780629257967432395053823428321491592913146468490532106738301242264114817345041524105262596979070427946897197283533467418623 rfl
  have hInt119 : (1762518219939968557288343843931390087978745578644533980343850883704910668300387984228534451983121831987793291476509221031917653671373835062665440165243942098899 : Int) * 1099511627776 ≤ (317712351581 : Int) * 6099571726918794215550050629865792731257724843006665303392560161980809128728007208055660397496113816842258904384787989317278630162149408768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5298460221061534586079624182686122777477095585039232908338736733659317535814860739565128290757812574578144087039746465212016033183078980821102802716466532581376 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P08LogY) * q11EdgeS001G035082P08LogP6) / ((1 : Rat) - (q11EdgeS001G035082P08LogY ^ 2))))) + ((q11EdgeS001G035082P08LogUp - q11EdgeS001G035082P08LogDown) / q11EdgeS001G035082P08LogDown)) + ((q11EdgeS001G035082P08LogK : Rat) * L2.hi))) = N3.frac (317712351581) 1099511627776 := root129_rup_cert (317712351581 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G035082P08LogPositive.lo = N3.frac (317712347973) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G035082P08LogPositive.hi = N3.frac (317712351581) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (317712347973 : Int) * 1099511627776 = (317712347973 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082P08LogY) * q11EdgeS001G035082P08LogP6) / ((1 : Rat) - (q11EdgeS001G035082P08LogY ^ 2))))) + ((q11EdgeS001G035082P08LogK : Rat) * L2.lo))) = q11EdgeS001G035082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (317712351581 : Int) * 1099511627776 = (317712351581 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G035082P08LogY * q11EdgeS001G035082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P08LogY) * q11EdgeS001G035082P08LogP6) / ((1 : Rat) - (q11EdgeS001G035082P08LogY ^ 2))))) + ((q11EdgeS001G035082P08LogUp - q11EdgeS001G035082P08LogDown) / q11EdgeS001G035082P08LogDown)) + ((q11EdgeS001G035082P08LogK : Rat) * L2.hi))) = q11EdgeS001G035082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G035082P08LogValue : QI := ⟨((317712347973 : Rat) / 1099511627776), ((317712351581 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G035082P08LogValue_exact : logI q11EdgeS001G035082P08LogArgument = q11EdgeS001G035082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G035082P08LogArgument q11EdgeS001G035082P08LogK q11EdgeS001G035082P08LogPositive q11EdgeS001G035082P08LogValue q11EdgeS001G035082P08LogK_exact q11EdgeS001G035082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P08LogArgument = N3.frac (33600599055029055026681866343862874802026241) (25168323431725661139517896296541306025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25168323431725661139517896296541306025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25168323431725661139517896296541306024999999 rfl
  have hInt7 : (0 : Int) * 25168323431725661139517896296541306025000000 < (33600599055029055026681866343862874802026241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33600599055029055026681866343862874802026240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G035082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082P08LogPositive.lo = N3.frac (317712347973) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G035082P08LogPositive.hi = N3.frac (317712351581) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G035082P08LogValue.lo = N3.frac (317712347973) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G035082P08LogValue.hi = N3.frac (317712351581) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (317712347973 : Int) * 1099511627776 = (317712347973 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G035082P08LogPositive.lo = q11EdgeS001G035082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (317712351581 : Int) * 1099511627776 = (317712351581 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G035082P08LogPositive.hi = q11EdgeS001G035082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G035082P08AtanMagnitude : Rat := ((5758470891651384190079 : Rat) / 663786144050000000000)
def q11EdgeS001G035082P08AtanReduced : Rat := ((663786144050000000000 : Rat) / 5758470891651384190079)
def q11EdgeS001G035082P08AtanRatio : Rat := ((663786144050000000000 : Rat) / 5758470891651384190079)
def q11EdgeS001G035082P08AtanDown : Rat := ((63371040461 : Rat) / 549755813888)
def q11EdgeS001G035082P08AtanUp : Rat := ((126742080923 : Rat) / 1099511627776)
def q11EdgeS001G035082P08AtanIndex : Nat := 0
theorem q11EdgeS001G035082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G035082P08AtanArgument = q11EdgeS001G035082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G035082P08AtanArgument = N3.frac (5758470891651384190079) (663786144050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt5 : (0 : Int) * 663786144050000000000 ≤ (5758470891651384190079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5758470891651384190079 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G035082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G035082P08AtanMagnitude = N3.frac (5758470891651384190079) (663786144050000000000) := rfl
  have hInt8 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5758470891651384190079 : Int) * 663786144050000000000 = (5758470891651384190079 : Int) * 663786144050000000000 := rfl
  have hBridge11 : q11EdgeS001G035082P08AtanArgument = q11EdgeS001G035082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G035082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G035082P08AtanMagnitude = q11EdgeS001G035082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G035082P08AtanMagnitude = N3.frac (5758470891651384190079) (663786144050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt5 : (1 : Int) * 663786144050000000000 < (5758470891651384190079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5094684747601384190078 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G035082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5758470891651384190079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5758470891651384190079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 663786144050000000000 * (5758470891651384190079 : Int) = (663786144050000000000 : Int) * 1 * (5758470891651384190079 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G035082P08AtanMagnitude) = N3.frac (663786144050000000000) (5758470891651384190079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G035082P08AtanReduced = N3.frac (663786144050000000000) (5758470891651384190079) := rfl
  have hInt14 : (5758470891651384190079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5758470891651384190079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (663786144050000000000 : Int) * 5758470891651384190079 = (663786144050000000000 : Int) * 5758470891651384190079 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G035082P08AtanMagnitude) = q11EdgeS001G035082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G035082P08AtanIndex_exact : atIdx q11EdgeS001G035082P08AtanReduced = q11EdgeS001G035082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G035082P08AtanReduced = N3.frac (663786144050000000000) (5758470891651384190079) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5758470891651384190079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5758470891651384190078 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (663786144050000000000 : Int) * 8 < (1 : Int) * 5758470891651384190079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 448181739251384190078 rfl
  have hBridge13 : q11EdgeS001G035082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G035082P08AtanIndex]
theorem q11EdgeS001G035082P08AtanRatio_exact : (q11EdgeS001G035082P08AtanReduced - (q11EdgeS001G035082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G035082P08AtanReduced * ((q11EdgeS001G035082P08AtanIndex : Rat) / 4)) = q11EdgeS001G035082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G035082P08AtanReduced = N3.frac (663786144050000000000) (5758470891651384190079) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G035082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G035082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G035082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G035082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5758470891651384190079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5758470891651384190079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((663786144050000000000 : Int) * 1 - (0 : Int) * 5758470891651384190079) * (5758470891651384190079 : Int) = (663786144050000000000 : Int) * 5758470891651384190079 * 1 := rfl
  have hBridge16 : (q11EdgeS001G035082P08AtanReduced - ((q11EdgeS001G035082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (663786144050000000000) (5758470891651384190079) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5758470891651384190079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (663786144050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5758470891651384190079 * 1 := rfl
  have hBridge22 : (q11EdgeS001G035082P08AtanReduced * ((q11EdgeS001G035082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G035082P08AtanReduced * ((q11EdgeS001G035082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5758470891651384190079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5758470891651384190079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (663786144050000000000 : Int) * 1 * (5758470891651384190079 : Int) = (663786144050000000000 : Int) * 5758470891651384190079 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082P08AtanReduced - ((q11EdgeS001G035082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082P08AtanReduced * ((q11EdgeS001G035082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (663786144050000000000) (5758470891651384190079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G035082P08AtanRatio = N3.frac (663786144050000000000) (5758470891651384190079) := rfl
  have hInt35 : (5758470891651384190079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5758470891651384190079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (663786144050000000000 : Int) * 5758470891651384190079 = (663786144050000000000 : Int) * 5758470891651384190079 := rfl
  have hBridge38 : ((q11EdgeS001G035082P08AtanReduced - ((q11EdgeS001G035082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082P08AtanReduced * ((q11EdgeS001G035082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G035082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G035082P08AtanDown_exact : rdn q11EdgeS001G035082P08AtanRatio = q11EdgeS001G035082P08AtanDown := by
  have hBridge1 : q11EdgeS001G035082P08AtanRatio = N3.frac (663786144050000000000) (5758470891651384190079) := rfl
  have hInt2 : 0 < (5758470891651384190079 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (126742080922 : Int) * 5758470891651384190079 ≤ (663786144050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2908687900495952427162 rfl
  have hInt4 : (663786144050000000000 : Int) * 1099511627776 < ((126742080922 : Int)+1) * 5758470891651384190079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2849782991155431762916 rfl
  have hBridge5 : (rdn q11EdgeS001G035082P08AtanRatio) = N3.frac (126742080922) 1099511627776 := root129_rdn_cert (126742080922 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082P08AtanDown = N3.frac (63371040461) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126742080922 : Int) * 549755813888 = (63371040461 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G035082P08AtanRatio) = q11EdgeS001G035082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G035082P08AtanUp_exact : rup q11EdgeS001G035082P08AtanRatio = q11EdgeS001G035082P08AtanUp := by
  have hBridge1 : q11EdgeS001G035082P08AtanRatio = N3.frac (663786144050000000000) (5758470891651384190079) := rfl
  have hInt2 : 0 < (5758470891651384190079 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((126742080923 : Int)-1) * 5758470891651384190079 < (663786144050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2908687900495952427161 rfl
  have hInt4 : (663786144050000000000 : Int) * 1099511627776 ≤ (126742080923 : Int) * 5758470891651384190079 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2849782991155431762917 rfl
  have hBridge5 : (rup q11EdgeS001G035082P08AtanRatio) = N3.frac (126742080923) 1099511627776 := root129_rup_cert (126742080923 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082P08AtanUp = N3.frac (126742080923) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126742080923 : Int) * 1099511627776 = (126742080923 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G035082P08AtanRatio) = q11EdgeS001G035082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G035082P08AtanH0 : Rat := ((8699393527888832546494814280343706576496548776883499939187115972688732520980536320626346340511870635435308660220645631277 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G035082P08AtanH1 : Rat := ((9560863965890970004455988396780211634522815848518346969097916609121522903582377589340259032928923 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G035082P08AtanH2 : Rat := ((18951917796068948633251995231178927334075770507086772971999674656751377117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G035082P08AtanH3 : Rat := ((8950600356111846375405920717929538707294153530799 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G035082P08AtanH4 : Rat := ((3288403005018242938609295 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G035082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082P08AtanP1 : Rat := ((4015888769109699092521 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G035082P08AtanP2 : Rat := ((16127362605861414068261185484197930918135441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G035082P08AtanP3 : Rat := ((64765694364238583369808801063394372543202146940027435219068136761 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G035082P08AtanP4 : Rat := ((260091824620937060089534754498643345339980851653071368034910691718630826646948020264481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G035082P08AtanP5 : Rat := ((1044499837432470659002488635334753645865009286138055904892722098586748554717478674258699920591160084109046601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G035082P08AtanP6 : Rat := ((4194595166481965399714796911602505564187932252287013814709397583042531391189313589001038135746581166132720639334924613936199571121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G035082P08AtanH6_exact : hsum (-q11EdgeS001G035082P08AtanDown ^ 2) 6 0 = q11EdgeS001G035082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G035082P08AtanDown = N3.frac (63371040461) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63371040461 : Int) * (63371040461 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4015888769109699092521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanDown) = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P08AtanDown ^ 2) = (q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanDown) := pow_two q11EdgeS001G035082P08AtanDown
  have hBridge8 : (q11EdgeS001G035082P08AtanDown ^ 2) = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P08AtanDown ^ 2)) = N3.frac (-4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G035082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G035082P08AtanH5_exact : hsum (-q11EdgeS001G035082P08AtanDown ^ 2) 5 1 = q11EdgeS001G035082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G035082P08AtanDown = N3.frac (63371040461) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63371040461 : Int) * (63371040461 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4015888769109699092521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanDown) = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P08AtanDown ^ 2) = (q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanDown) := pow_two q11EdgeS001G035082P08AtanDown
  have hBridge8 : (q11EdgeS001G035082P08AtanDown ^ 2) = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P08AtanDown ^ 2)) = N3.frac (-4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4015888769109699092521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P08AtanDown ^ 2)) * q11EdgeS001G035082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082P08AtanDown ^ 2)) * q11EdgeS001G035082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082P08AtanDown ^ 2)) * q11EdgeS001G035082P08AtanH6)) = q11EdgeS001G035082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P08AtanDown ^ 2) 5 0 q11EdgeS001G035082P08AtanH6 q11EdgeS001G035082P08AtanH5 q11EdgeS001G035082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_acdf2be9d1fd9fda : q11EdgeS001G035082P08AtanH4 = N3.frac (3288403005018242938609295) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G035082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P08AtanH4_exact : hsum (-q11EdgeS001G035082P08AtanDown ^ 2) 4 2 = q11EdgeS001G035082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G035082P08AtanDown = N3.frac (63371040461) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63371040461 : Int) * (63371040461 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4015888769109699092521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanDown) = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P08AtanDown ^ 2) = (q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanDown) := pow_two q11EdgeS001G035082P08AtanDown
  have hBridge8 : (q11EdgeS001G035082P08AtanDown ^ 2) = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P08AtanDown ^ 2)) = N3.frac (-4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P08AtanH4 = N3.frac (3288403005018242938609295) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_acdf2be9d1fd9fda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4015888769109699092521 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4015888769109699092521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P08AtanDown ^ 2)) * q11EdgeS001G035082P08AtanH5) = N3.frac (-4015888769109699092521) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4015888769109699092521 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3288403005018242938609295 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082P08AtanDown ^ 2)) * q11EdgeS001G035082P08AtanH5)) = N3.frac (3288403005018242938609295) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3288403005018242938609295 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3288403005018242938609295 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082P08AtanDown ^ 2)) * q11EdgeS001G035082P08AtanH5)) = q11EdgeS001G035082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P08AtanDown ^ 2) 4 1 q11EdgeS001G035082P08AtanH5 q11EdgeS001G035082P08AtanH4 q11EdgeS001G035082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_77f4bbfc91f900d1 : q11EdgeS001G035082P08AtanH3 = N3.frac (8950600356111846375405920717929538707294153530799) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G035082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P08AtanH3_exact : hsum (-q11EdgeS001G035082P08AtanDown ^ 2) 3 3 = q11EdgeS001G035082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G035082P08AtanDown = N3.frac (63371040461) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63371040461 : Int) * (63371040461 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4015888769109699092521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanDown) = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P08AtanDown ^ 2) = (q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanDown) := pow_two q11EdgeS001G035082P08AtanDown
  have hBridge8 : (q11EdgeS001G035082P08AtanDown ^ 2) = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P08AtanDown ^ 2)) = N3.frac (-4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P08AtanH3 = N3.frac (8950600356111846375405920717929538707294153530799) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_77f4bbfc91f900d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P08AtanH4 = N3.frac (3288403005018242938609295) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_acdf2be9d1fd9fda
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4015888769109699092521 : Int) * (3288403005018242938609295 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-13205860696159347282768454928923210975275582695 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P08AtanDown ^ 2)) * q11EdgeS001G035082P08AtanH4) = N3.frac (-13205860696159347282768454928923210975275582695) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-13205860696159347282768454928923210975275582695 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8950600356111846375405920717929538707294153530799 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082P08AtanDown ^ 2)) * q11EdgeS001G035082P08AtanH4)) = N3.frac (8950600356111846375405920717929538707294153530799) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8950600356111846375405920717929538707294153530799 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8950600356111846375405920717929538707294153530799 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082P08AtanDown ^ 2)) * q11EdgeS001G035082P08AtanH4)) = q11EdgeS001G035082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P08AtanDown ^ 2) 3 2 q11EdgeS001G035082P08AtanH4 q11EdgeS001G035082P08AtanH3 q11EdgeS001G035082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a4ed6f4c4ce5bd11 : q11EdgeS001G035082P08AtanH2 = N3.frac (18951917796068948633251995231178927334075770507086772971999674656751377117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G035082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P08AtanH2_exact : hsum (-q11EdgeS001G035082P08AtanDown ^ 2) 2 4 = q11EdgeS001G035082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G035082P08AtanDown = N3.frac (63371040461) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63371040461 : Int) * (63371040461 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4015888769109699092521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanDown) = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P08AtanDown ^ 2) = (q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanDown) := pow_two q11EdgeS001G035082P08AtanDown
  have hBridge8 : (q11EdgeS001G035082P08AtanDown ^ 2) = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P08AtanDown ^ 2)) = N3.frac (-4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P08AtanH2 = N3.frac (18951917796068948633251995231178927334075770507086772971999674656751377117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a4ed6f4c4ce5bd11
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P08AtanH3 = N3.frac (8950600356111846375405920717929538707294153530799) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_77f4bbfc91f900d1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4015888769109699092521 : Int) * (8950600356111846375405920717929538707294153530799 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-35944615446898837103429603810597444023740712753907711782168498324054279 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P08AtanDown ^ 2)) * q11EdgeS001G035082P08AtanH3) = N3.frac (-35944615446898837103429603810597444023740712753907711782168498324054279) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-35944615446898837103429603810597444023740712753907711782168498324054279 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18951917796068948633251995231178927334075770507086772971999674656751377117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082P08AtanDown ^ 2)) * q11EdgeS001G035082P08AtanH3)) = N3.frac (18951917796068948633251995231178927334075770507086772971999674656751377117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18951917796068948633251995231178927334075770507086772971999674656751377117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18951917796068948633251995231178927334075770507086772971999674656751377117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082P08AtanDown ^ 2)) * q11EdgeS001G035082P08AtanH3)) = q11EdgeS001G035082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P08AtanDown ^ 2) 2 3 q11EdgeS001G035082P08AtanH3 q11EdgeS001G035082P08AtanH2 q11EdgeS001G035082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_14df67382051bccc : q11EdgeS001G035082P08AtanH1 = N3.frac (9560863965890970004455988396780211634522815848518346969097916609121522903582377589340259032928923) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G035082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P08AtanH1_exact : hsum (-q11EdgeS001G035082P08AtanDown ^ 2) 1 5 = q11EdgeS001G035082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G035082P08AtanDown = N3.frac (63371040461) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63371040461 : Int) * (63371040461 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4015888769109699092521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanDown) = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P08AtanDown ^ 2) = (q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanDown) := pow_two q11EdgeS001G035082P08AtanDown
  have hBridge8 : (q11EdgeS001G035082P08AtanDown ^ 2) = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P08AtanDown ^ 2)) = N3.frac (-4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P08AtanH1 = N3.frac (9560863965890970004455988396780211634522815848518346969097916609121522903582377589340259032928923) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_14df67382051bccc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P08AtanH2 = N3.frac (18951917796068948633251995231178927334075770507086772971999674656751377117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a4ed6f4c4ce5bd11
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4015888769109699092521 : Int) * (18951917796068948633251995231178927334075770507086772971999674656751377117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-76108793830323531349675941601947320032354945707957520311587519920132499841996767208651945241957 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P08AtanDown ^ 2)) * q11EdgeS001G035082P08AtanH2) = N3.frac (-76108793830323531349675941601947320032354945707957520311587519920132499841996767208651945241957) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-76108793830323531349675941601947320032354945707957520311587519920132499841996767208651945241957 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9560863965890970004455988396780211634522815848518346969097916609121522903582377589340259032928923 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082P08AtanDown ^ 2)) * q11EdgeS001G035082P08AtanH2)) = N3.frac (9560863965890970004455988396780211634522815848518346969097916609121522903582377589340259032928923) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9560863965890970004455988396780211634522815848518346969097916609121522903582377589340259032928923 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9560863965890970004455988396780211634522815848518346969097916609121522903582377589340259032928923 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082P08AtanDown ^ 2)) * q11EdgeS001G035082P08AtanH2)) = q11EdgeS001G035082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P08AtanDown ^ 2) 1 4 q11EdgeS001G035082P08AtanH2 q11EdgeS001G035082P08AtanH1 q11EdgeS001G035082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2f4756b63bf0ebce : q11EdgeS001G035082P08AtanH0 = N3.frac (8699393527888832546494814280343706576496548776883499939187115972688732520980536320626346340511870635435308660220645631277) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G035082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P08AtanH0_exact : hsum (-q11EdgeS001G035082P08AtanDown ^ 2) 0 6 = q11EdgeS001G035082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G035082P08AtanDown = N3.frac (63371040461) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63371040461 : Int) * (63371040461 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4015888769109699092521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanDown) = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P08AtanDown ^ 2) = (q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanDown) := pow_two q11EdgeS001G035082P08AtanDown
  have hBridge8 : (q11EdgeS001G035082P08AtanDown ^ 2) = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P08AtanDown ^ 2)) = N3.frac (-4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P08AtanH0 = N3.frac (8699393527888832546494814280343706576496548776883499939187115972688732520980536320626346340511870635435308660220645631277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2f4756b63bf0ebce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P08AtanH1 = N3.frac (9560863965890970004455988396780211634522815848518346969097916609121522903582377589340259032928923) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_14df67382051bccc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4015888769109699092521 : Int) * (9560863965890970004455988396780211634522815848518346969097916609121522903582377589340259032928923 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-38395366223607163620185652264141220917934203734917513897097572636798739066685104560881344171408257069969162909793884883 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P08AtanDown ^ 2)) * q11EdgeS001G035082P08AtanH1) = N3.frac (-38395366223607163620185652264141220917934203734917513897097572636798739066685104560881344171408257069969162909793884883) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-38395366223607163620185652264141220917934203734917513897097572636798739066685104560881344171408257069969162909793884883 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8699393527888832546494814280343706576496548776883499939187115972688732520980536320626346340511870635435308660220645631277 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082P08AtanDown ^ 2)) * q11EdgeS001G035082P08AtanH1)) = N3.frac (8699393527888832546494814280343706576496548776883499939187115972688732520980536320626346340511870635435308660220645631277) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8699393527888832546494814280343706576496548776883499939187115972688732520980536320626346340511870635435308660220645631277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8699393527888832546494814280343706576496548776883499939187115972688732520980536320626346340511870635435308660220645631277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082P08AtanDown ^ 2)) * q11EdgeS001G035082P08AtanH1)) = q11EdgeS001G035082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P08AtanDown ^ 2) 0 5 q11EdgeS001G035082P08AtanH1 q11EdgeS001G035082P08AtanH0 q11EdgeS001G035082P08AtanH1_exact hBridge33
theorem q11EdgeS001G035082P08AtanP0_exact : (q11EdgeS001G035082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G035082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G035082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fd9445b84776ac3d : q11EdgeS001G035082P08AtanP1 = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G035082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P08AtanP1_exact : (q11EdgeS001G035082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G035082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G035082P08AtanP1 = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fd9445b84776ac3d
  have hBridge2 : q11EdgeS001G035082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082P08AtanDown = N3.frac (63371040461) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63371040461 : Int) * (63371040461 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4015888769109699092521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanDown) = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P08AtanDown ^ 2) = (q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanDown) := pow_two q11EdgeS001G035082P08AtanDown
  have hBridge10 : (q11EdgeS001G035082P08AtanDown ^ 2) = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4015888769109699092521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4015888769109699092521 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P08AtanP0 * (q11EdgeS001G035082P08AtanDown ^ 2)) = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4015888769109699092521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4015888769109699092521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P08AtanP0 * (q11EdgeS001G035082P08AtanDown ^ 2)) = q11EdgeS001G035082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P08AtanDown ^ 2) 0 q11EdgeS001G035082P08AtanP0 q11EdgeS001G035082P08AtanP1 q11EdgeS001G035082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_57b98fb1af6e99f7 : q11EdgeS001G035082P08AtanP2 = N3.frac (16127362605861414068261185484197930918135441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G035082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P08AtanP2_exact : (q11EdgeS001G035082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G035082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G035082P08AtanP2 = N3.frac (16127362605861414068261185484197930918135441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_57b98fb1af6e99f7
  have hBridge2 : q11EdgeS001G035082P08AtanP1 = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fd9445b84776ac3d
  have hBridge3 : q11EdgeS001G035082P08AtanDown = N3.frac (63371040461) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63371040461 : Int) * (63371040461 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4015888769109699092521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanDown) = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P08AtanDown ^ 2) = (q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanDown) := pow_two q11EdgeS001G035082P08AtanDown
  have hBridge10 : (q11EdgeS001G035082P08AtanDown ^ 2) = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4015888769109699092521 : Int) * (4015888769109699092521 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (16127362605861414068261185484197930918135441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P08AtanP1 * (q11EdgeS001G035082P08AtanDown ^ 2)) = N3.frac (16127362605861414068261185484197930918135441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16127362605861414068261185484197930918135441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (16127362605861414068261185484197930918135441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P08AtanP1 * (q11EdgeS001G035082P08AtanDown ^ 2)) = q11EdgeS001G035082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P08AtanDown ^ 2) 1 q11EdgeS001G035082P08AtanP1 q11EdgeS001G035082P08AtanP2 q11EdgeS001G035082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8a302b69f4fad0ba : q11EdgeS001G035082P08AtanP3 = N3.frac (64765694364238583369808801063394372543202146940027435219068136761) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G035082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P08AtanP3_exact : (q11EdgeS001G035082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G035082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G035082P08AtanP3 = N3.frac (64765694364238583369808801063394372543202146940027435219068136761) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8a302b69f4fad0ba
  have hBridge2 : q11EdgeS001G035082P08AtanP2 = N3.frac (16127362605861414068261185484197930918135441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_57b98fb1af6e99f7
  have hBridge3 : q11EdgeS001G035082P08AtanDown = N3.frac (63371040461) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63371040461 : Int) * (63371040461 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4015888769109699092521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanDown) = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P08AtanDown ^ 2) = (q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanDown) := pow_two q11EdgeS001G035082P08AtanDown
  have hBridge10 : (q11EdgeS001G035082P08AtanDown ^ 2) = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16127362605861414068261185484197930918135441 : Int) * (4015888769109699092521 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (64765694364238583369808801063394372543202146940027435219068136761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P08AtanP2 * (q11EdgeS001G035082P08AtanDown ^ 2)) = N3.frac (64765694364238583369808801063394372543202146940027435219068136761) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64765694364238583369808801063394372543202146940027435219068136761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (64765694364238583369808801063394372543202146940027435219068136761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P08AtanP2 * (q11EdgeS001G035082P08AtanDown ^ 2)) = q11EdgeS001G035082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P08AtanDown ^ 2) 2 q11EdgeS001G035082P08AtanP2 q11EdgeS001G035082P08AtanP3 q11EdgeS001G035082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f34f752b8f2d1f48 : q11EdgeS001G035082P08AtanP4 = N3.frac (260091824620937060089534754498643345339980851653071368034910691718630826646948020264481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G035082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P08AtanP4_exact : (q11EdgeS001G035082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G035082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G035082P08AtanP4 = N3.frac (260091824620937060089534754498643345339980851653071368034910691718630826646948020264481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f34f752b8f2d1f48
  have hBridge2 : q11EdgeS001G035082P08AtanP3 = N3.frac (64765694364238583369808801063394372543202146940027435219068136761) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8a302b69f4fad0ba
  have hBridge3 : q11EdgeS001G035082P08AtanDown = N3.frac (63371040461) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63371040461 : Int) * (63371040461 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4015888769109699092521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanDown) = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P08AtanDown ^ 2) = (q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanDown) := pow_two q11EdgeS001G035082P08AtanDown
  have hBridge10 : (q11EdgeS001G035082P08AtanDown ^ 2) = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64765694364238583369808801063394372543202146940027435219068136761 : Int) * (4015888769109699092521 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (260091824620937060089534754498643345339980851653071368034910691718630826646948020264481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P08AtanP3 * (q11EdgeS001G035082P08AtanDown ^ 2)) = N3.frac (260091824620937060089534754498643345339980851653071368034910691718630826646948020264481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (260091824620937060089534754498643345339980851653071368034910691718630826646948020264481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (260091824620937060089534754498643345339980851653071368034910691718630826646948020264481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P08AtanP3 * (q11EdgeS001G035082P08AtanDown ^ 2)) = q11EdgeS001G035082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P08AtanDown ^ 2) 3 q11EdgeS001G035082P08AtanP3 q11EdgeS001G035082P08AtanP4 q11EdgeS001G035082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d45ee16680a8f877 : q11EdgeS001G035082P08AtanP5 = N3.frac (1044499837432470659002488635334753645865009286138055904892722098586748554717478674258699920591160084109046601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G035082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P08AtanP5_exact : (q11EdgeS001G035082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G035082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G035082P08AtanP5 = N3.frac (1044499837432470659002488635334753645865009286138055904892722098586748554717478674258699920591160084109046601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d45ee16680a8f877
  have hBridge2 : q11EdgeS001G035082P08AtanP4 = N3.frac (260091824620937060089534754498643345339980851653071368034910691718630826646948020264481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f34f752b8f2d1f48
  have hBridge3 : q11EdgeS001G035082P08AtanDown = N3.frac (63371040461) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63371040461 : Int) * (63371040461 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4015888769109699092521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanDown) = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P08AtanDown ^ 2) = (q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanDown) := pow_two q11EdgeS001G035082P08AtanDown
  have hBridge10 : (q11EdgeS001G035082P08AtanDown ^ 2) = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (260091824620937060089534754498643345339980851653071368034910691718630826646948020264481 : Int) * (4015888769109699092521 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1044499837432470659002488635334753645865009286138055904892722098586748554717478674258699920591160084109046601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P08AtanP4 * (q11EdgeS001G035082P08AtanDown ^ 2)) = N3.frac (1044499837432470659002488635334753645865009286138055904892722098586748554717478674258699920591160084109046601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1044499837432470659002488635334753645865009286138055904892722098586748554717478674258699920591160084109046601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1044499837432470659002488635334753645865009286138055904892722098586748554717478674258699920591160084109046601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P08AtanP4 * (q11EdgeS001G035082P08AtanDown ^ 2)) = q11EdgeS001G035082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P08AtanDown ^ 2) 4 q11EdgeS001G035082P08AtanP4 q11EdgeS001G035082P08AtanP5 q11EdgeS001G035082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1b1136d3ab242be6 : q11EdgeS001G035082P08AtanP6 = N3.frac (4194595166481965399714796911602505564187932252287013814709397583042531391189313589001038135746581166132720639334924613936199571121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G035082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P08AtanP6_exact : (q11EdgeS001G035082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G035082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G035082P08AtanP6 = N3.frac (4194595166481965399714796911602505564187932252287013814709397583042531391189313589001038135746581166132720639334924613936199571121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1b1136d3ab242be6
  have hBridge2 : q11EdgeS001G035082P08AtanP5 = N3.frac (1044499837432470659002488635334753645865009286138055904892722098586748554717478674258699920591160084109046601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d45ee16680a8f877
  have hBridge3 : q11EdgeS001G035082P08AtanDown = N3.frac (63371040461) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63371040461 : Int) * (63371040461 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4015888769109699092521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanDown) = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P08AtanDown ^ 2) = (q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanDown) := pow_two q11EdgeS001G035082P08AtanDown
  have hBridge10 : (q11EdgeS001G035082P08AtanDown ^ 2) = N3.frac (4015888769109699092521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1044499837432470659002488635334753645865009286138055904892722098586748554717478674258699920591160084109046601 : Int) * (4015888769109699092521 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (4194595166481965399714796911602505564187932252287013814709397583042531391189313589001038135746581166132720639334924613936199571121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P08AtanP5 * (q11EdgeS001G035082P08AtanDown ^ 2)) = N3.frac (4194595166481965399714796911602505564187932252287013814709397583042531391189313589001038135746581166132720639334924613936199571121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4194595166481965399714796911602505564187932252287013814709397583042531391189313589001038135746581166132720639334924613936199571121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (4194595166481965399714796911602505564187932252287013814709397583042531391189313589001038135746581166132720639334924613936199571121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P08AtanP5 * (q11EdgeS001G035082P08AtanDown ^ 2)) = q11EdgeS001G035082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P08AtanDown ^ 2) 5 q11EdgeS001G035082P08AtanP5 q11EdgeS001G035082P08AtanP6 q11EdgeS001G035082P08AtanP5_exact hBridge19
def q11EdgeS001G035082P08AtanSeries : QI := ⟨((2166021828057405570373589679170367275117546667450871501674868854673806218767769184358305594694855897289551160343208834784496078677992908217210975750398925019 : Rat) / (45045 * 2 ^ 507)), ((2166021828076413099509183338562745154359035324612922330673844881625609633839399733092117555066433562845851609586456436187535539977189151949499628610473699109 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G035082P08AtanShifted : QI := ⟨((2166021828057405570373589679170367275117546667450871501674868854673806218767769184358305594694855897289551160343208834784496078677992908217210975750398925019 : Rat) / (45045 * 2 ^ 507)), ((2166021828076413099509183338562745154359035324612922330673844881625609633839399733092117555066433562845851609586456436187535539977189151949499628610473699109 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G035082P08AtanPositive : QI := ⟨((524149619757709941308140115835284516725743077797316430347872095041567617864933364529550515327251858655111212304893408291960866085267408946449150076335018718617643304007471 : Rat) / (859165191650390625 * 2 ^ 507)), ((524149619758072481157039224389157467737090369749334296853273690293962670226892563651528927618995494736122398257669222866559387190815749696330878731302990423277215856806097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G035082P08AtanValue : QI := ⟨((1600923672033 : Rat) / 1099511627776), ((1600923672035 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b04180ba443d4707 : q11EdgeS001G035082P08AtanSeries.lo = N3.frac (2166021828057405570373589679170367275117546667450871501674868854673806218767769184358305594694855897289551160343208834784496078677992908217210975750398925019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_170525b580141189 : q11EdgeS001G035082P08AtanSeries.hi = N3.frac (2166021828076413099509183338562745154359035324612922330673844881625609633839399733092117555066433562845851609586456436187535539977189151949499628610473699109) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P08AtanSeries_exact : atser q11EdgeS001G035082P08AtanRatio = q11EdgeS001G035082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G035082P08AtanRatio q11EdgeS001G035082P08AtanDown q11EdgeS001G035082P08AtanUp q11EdgeS001G035082P08AtanH0 q11EdgeS001G035082P08AtanP6 q11EdgeS001G035082P08AtanSeries
    q11EdgeS001G035082P08AtanDown_exact q11EdgeS001G035082P08AtanUp_exact q11EdgeS001G035082P08AtanH0_exact q11EdgeS001G035082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P08AtanDown = N3.frac (63371040461) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G035082P08AtanUp = N3.frac (126742080923) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G035082P08AtanH0 = N3.frac (8699393527888832546494814280343706576496548776883499939187115972688732520980536320626346340511870635435308660220645631277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2f4756b63bf0ebce
  have hBridge7 : q11EdgeS001G035082P08AtanP6 = N3.frac (4194595166481965399714796911602505564187932252287013814709397583042531391189313589001038135746581166132720639334924613936199571121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1b1136d3ab242be6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (63371040461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63371040461 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G035082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (63371040461 : Int) * (8699393527888832546494814280343706576496548776883499939187115972688732520980536320626346340511870635435308660220645631277 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (551289619242004739213976539486341626445874584166744336129517765755157039545864098567892262807177037488968725454866235487197654098697 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanH0) = N3.frac (551289619242004739213976539486341626445874584166744336129517765755157039545864098567892262807177037488968725454866235487197654098697) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (63371040461 : Int) * (4194595166481965399714796911602505564187932252287013814709397583042531391189313589001038135746581166132720639334924613936199571121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (265815860012643660372128432945560220457131087367607212236815191191923864274920610359401912271400605521417202531303295840135707494079738126781 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanP6) = N3.frac (265815860012643660372128432945560220457131087367607212236815191191923864274920610359401912271400605521417202531303295840135707494079738126781) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (265815860012643660372128432945560220457131087367607212236815191191923864274920610359401912271400605521417202531303295840135707494079738126781 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (265815860012643660372128432945560220457131087367607212236815191191923864274920610359401912271400605521417202531303295840135707494079738126781 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanP6) / (13 : Rat)) = N3.frac (265815860012643660372128432945560220457131087367607212236815191191923864274920610359401912271400605521417202531303295840135707494079738126781) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((551289619242004739213976539486341626445874584166744336129517765755157039545864098567892262807177037488968725454866235487197654098697 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (265815860012643660372128432945560220457131087367607212236815191191923864274920610359401912271400605521417202531303295840135707494079738126781 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2166021828057405570373589679170367275117546667450871501674868854673806218767769184358305594694855897289551160343208834784496078677992908217210975750398925019 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanH0) - ((q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanP6) / (13 : Rat))) = N3.frac (2166021828057405570373589679170367275117546667450871501674868854673806218767769184358305594694855897289551160343208834784496078677992908217210975750398925019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((551289619242004739213976539486341626445874584166744336129517765755157039545864098567892262807177037488968725454866235487197654098697 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (265815860012643660372128432945560220457131087367607212236815191191923864274920610359401912271400605521417202531303295840135707494079738126781 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2166021828059247674283477299736746125157859399778639420110326372654607348042729216737730794524646552541591966539472255998038010518165048670144948335617517349 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanH0) + ((q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanP6) / (13 : Rat))) = N3.frac (2166021828059247674283477299736746125157859399778639420110326372654607348042729216737730794524646552541591966539472255998038010518165048670144948335617517349) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((126742080923 : Int) * 549755813888 - (63371040461 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G035082P08AtanUp - q11EdgeS001G035082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2166021828059247674283477299736746125157859399778639420110326372654607348042729216737730794524646552541591966539472255998038010518165048670144948335617517349 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2166021828076413099509183338562745154359035324612922330673844881625609633839399733092117555066433562845851609586456436187535539977189151949499628610473699109 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanH0) + ((q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G035082P08AtanUp - q11EdgeS001G035082P08AtanDown)) = N3.frac (2166021828076413099509183338562745154359035324612922330673844881625609633839399733092117555066433562845851609586456436187535539977189151949499628610473699109) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G035082P08AtanSeries.lo = N3.frac (2166021828057405570373589679170367275117546667450871501674868854673806218767769184358305594694855897289551160343208834784496078677992908217210975750398925019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b04180ba443d4707
  have hBridge52 : q11EdgeS001G035082P08AtanSeries.hi = N3.frac (2166021828076413099509183338562745154359035324612922330673844881625609633839399733092117555066433562845851609586456436187535539977189151949499628610473699109) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_170525b580141189
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2166021828057405570373589679170367275117546667450871501674868854673806218767769184358305594694855897289551160343208834784496078677992908217210975750398925019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2166021828057405570373589679170367275117546667450871501674868854673806218767769184358305594694855897289551160343208834784496078677992908217210975750398925019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanH0) - ((q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanP6) / (13 : Rat))) = q11EdgeS001G035082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2166021828076413099509183338562745154359035324612922330673844881625609633839399733092117555066433562845851609586456436187535539977189151949499628610473699109 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2166021828076413099509183338562745154359035324612922330673844881625609633839399733092117555066433562845851609586456436187535539977189151949499628610473699109 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanH0) + ((q11EdgeS001G035082P08AtanDown * q11EdgeS001G035082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G035082P08AtanUp - q11EdgeS001G035082P08AtanDown)) = q11EdgeS001G035082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_84656bf757df1f60 : q11EdgeS001G035082P08AtanShifted.lo = N3.frac (2166021828057405570373589679170367275117546667450871501674868854673806218767769184358305594694855897289551160343208834784496078677992908217210975750398925019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4b6a249db45c6f28 : q11EdgeS001G035082P08AtanShifted.hi = N3.frac (2166021828076413099509183338562745154359035324612922330673844881625609633839399733092117555066433562845851609586456436187535539977189151949499628610473699109) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P08AtanShifted_exact : atanS q11EdgeS001G035082P08AtanReduced = q11EdgeS001G035082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G035082P08AtanReduced q11EdgeS001G035082P08AtanRatio q11EdgeS001G035082P08AtanIndex q11EdgeS001G035082P08AtanSeries q11EdgeS001G035082P08AtanShifted
    q11EdgeS001G035082P08AtanIndex_exact q11EdgeS001G035082P08AtanRatio_exact q11EdgeS001G035082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P08AtanSeries.lo = N3.frac (2166021828057405570373589679170367275117546667450871501674868854673806218767769184358305594694855897289551160343208834784496078677992908217210975750398925019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b04180ba443d4707
  have hBridge5 : q11EdgeS001G035082P08AtanSeries.hi = N3.frac (2166021828076413099509183338562745154359035324612922330673844881625609633839399733092117555066433562845851609586456436187535539977189151949499628610473699109) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_170525b580141189
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2166021828057405570373589679170367275117546667450871501674868854673806218767769184358305594694855897289551160343208834784496078677992908217210975750398925019 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2166021828057405570373589679170367275117546667450871501674868854673806218767769184358305594694855897289551160343208834784496078677992908217210975750398925019 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G035082P08AtanSeries.lo) = N3.frac (2166021828057405570373589679170367275117546667450871501674868854673806218767769184358305594694855897289551160343208834784496078677992908217210975750398925019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2166021828076413099509183338562745154359035324612922330673844881625609633839399733092117555066433562845851609586456436187535539977189151949499628610473699109 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2166021828076413099509183338562745154359035324612922330673844881625609633839399733092117555066433562845851609586456436187535539977189151949499628610473699109 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G035082P08AtanSeries.hi) = N3.frac (2166021828076413099509183338562745154359035324612922330673844881625609633839399733092117555066433562845851609586456436187535539977189151949499628610473699109) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G035082P08AtanShifted.lo = N3.frac (2166021828057405570373589679170367275117546667450871501674868854673806218767769184358305594694855897289551160343208834784496078677992908217210975750398925019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_84656bf757df1f60
  have hBridge17 : q11EdgeS001G035082P08AtanShifted.hi = N3.frac (2166021828076413099509183338562745154359035324612922330673844881625609633839399733092117555066433562845851609586456436187535539977189151949499628610473699109) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4b6a249db45c6f28
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2166021828057405570373589679170367275117546667450871501674868854673806218767769184358305594694855897289551160343208834784496078677992908217210975750398925019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2166021828057405570373589679170367275117546667450871501674868854673806218767769184358305594694855897289551160343208834784496078677992908217210975750398925019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G035082P08AtanSeries.lo) = q11EdgeS001G035082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2166021828076413099509183338562745154359035324612922330673844881625609633839399733092117555066433562845851609586456436187535539977189151949499628610473699109 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2166021828076413099509183338562745154359035324612922330673844881625609633839399733092117555066433562845851609586456436187535539977189151949499628610473699109 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G035082P08AtanSeries.hi) = q11EdgeS001G035082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G035082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8832fe9b585b27c6 : q11EdgeS001G035082P08AtanPositive.lo = N3.frac (524149619757709941308140115835284516725743077797316430347872095041567617864933364529550515327251858655111212304893408291960866085267408946449150076335018718617643304007471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b5604e4450f1b50b : q11EdgeS001G035082P08AtanPositive.hi = N3.frac (524149619758072481157039224389157467737090369749334296853273690293962670226892563651528927618995494736122398257669222866559387190815749696330878731302990423277215856806097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P08AtanPositive_exact : atanP q11EdgeS001G035082P08AtanMagnitude = q11EdgeS001G035082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G035082P08AtanMagnitude q11EdgeS001G035082P08AtanReduced q11EdgeS001G035082P08AtanShifted q11EdgeS001G035082P08AtanPositive
    q11EdgeS001G035082P08AtanReduced_exact q11EdgeS001G035082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P08AtanMagnitude = N3.frac (5758470891651384190079) (663786144050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt7 : (1 : Int) * 663786144050000000000 < (5758470891651384190079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5094684747601384190078 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G035082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G035082P08AtanShifted.lo = N3.frac (2166021828057405570373589679170367275117546667450871501674868854673806218767769184358305594694855897289551160343208834784496078677992908217210975750398925019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_84656bf757df1f60
  have hBridge24 : q11EdgeS001G035082P08AtanShifted.hi = N3.frac (2166021828076413099509183338562745154359035324612922330673844881625609633839399733092117555066433562845851609586456436187535539977189151949499628610473699109) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4b6a249db45c6f28
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (2166021828076413099509183338562745154359035324612922330673844881625609633839399733092117555066433562845851609586456436187535539977189151949499628610473699109 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (524149619757709941308140115835284516725743077797316430347872095041567617864933364529550515327251858655111212304893408291960866085267408946449150076335018718617643304007471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082P08AtanShifted.hi) = N3.frac (524149619757709941308140115835284516725743077797316430347872095041567617864933364529550515327251858655111212304893408291960866085267408946449150076335018718617643304007471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (2166021828057405570373589679170367275117546667450871501674868854673806218767769184358305594694855897289551160343208834784496078677992908217210975750398925019 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (524149619758072481157039224389157467737090369749334296853273690293962670226892563651528927618995494736122398257669222866559387190815749696330878731302990423277215856806097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082P08AtanShifted.lo) = N3.frac (524149619758072481157039224389157467737090369749334296853273690293962670226892563651528927618995494736122398257669222866559387190815749696330878731302990423277215856806097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G035082P08AtanPositive.lo = N3.frac (524149619757709941308140115835284516725743077797316430347872095041567617864933364529550515327251858655111212304893408291960866085267408946449150076335018718617643304007471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8832fe9b585b27c6
  have hBridge46 : q11EdgeS001G035082P08AtanPositive.hi = N3.frac (524149619758072481157039224389157467737090369749334296853273690293962670226892563651528927618995494736122398257669222866559387190815749696330878731302990423277215856806097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b5604e4450f1b50b
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (524149619757709941308140115835284516725743077797316430347872095041567617864933364529550515327251858655111212304893408291960866085267408946449150076335018718617643304007471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (524149619757709941308140115835284516725743077797316430347872095041567617864933364529550515327251858655111212304893408291960866085267408946449150076335018718617643304007471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082P08AtanShifted.hi) = q11EdgeS001G035082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (524149619758072481157039224389157467737090369749334296853273690293962670226892563651528927618995494736122398257669222866559387190815749696330878731302990423277215856806097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (524149619758072481157039224389157467737090369749334296853273690293962670226892563651528927618995494736122398257669222866559387190815749696330878731302990423277215856806097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082P08AtanShifted.lo) = q11EdgeS001G035082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G035082P08AtanValue_exact : atanI q11EdgeS001G035082P08AtanArgument = q11EdgeS001G035082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G035082P08AtanArgument q11EdgeS001G035082P08AtanMagnitude q11EdgeS001G035082P08AtanPositive q11EdgeS001G035082P08AtanValue
    q11EdgeS001G035082P08AtanMagnitude_exact q11EdgeS001G035082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P08AtanArgument = N3.frac (5758470891651384190079) (663786144050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt7 : (0 : Int) * 663786144050000000000 ≤ (5758470891651384190079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5758470891651384190079 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G035082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082P08AtanPositive.lo = N3.frac (524149619757709941308140115835284516725743077797316430347872095041567617864933364529550515327251858655111212304893408291960866085267408946449150076335018718617643304007471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8832fe9b585b27c6
  have hBridge10 : q11EdgeS001G035082P08AtanPositive.hi = N3.frac (524149619758072481157039224389157467737090369749334296853273690293962670226892563651528927618995494736122398257669222866559387190815749696330878731302990423277215856806097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b5604e4450f1b50b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1600923672033 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (524149619757709941308140115835284516725743077797316430347872095041567617864933364529550515327251858655111212304893408291960866085267408946449150076335018718617643304007471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 164070026431322163305955525670091966234587153133413124759753348108472241299442513493694482047969153731041835039555325457564663947690777421319216869633105742201263275114496 rfl
  have hInt13 : (524149619757709941308140115835284516725743077797316430347872095041567617864933364529550515327251858655111212304893408291960866085267408946449150076335018718617643304007471 : Int) * 1099511627776 < ((1600923672033 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 195915031998076544054259635202952964946073591407626556495800508522119425836906522943602640288018035621647839488095903542948498457361487056432696033842094257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G035082P08AtanPositive.lo) = N3.frac (1600923672033) 1099511627776 := root129_rdn_cert (1600923672033 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1600923672035 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (524149619758072481157039224389157467737090369749334296853273690293962670226892563651528927618995494736122398257669222866559387190815749696330878731302990423277215856806097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 202701747398647383609914120380213456066595297781150136052197076584393141266887553483489272433556435379113509033069018900798744501010465848144942101514047210190240871350271 rfl
  have hInt17 : (524149619758072481157039224389157467737090369749334296853273690293962670226892563651528927618995494736122398257669222866559387190815749696330878731302990423277215856806097 : Int) * 1099511627776 ≤ (1600923672035 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 157283311030751323750301040492831475114065446759889545203356780046198525869461482953807849902430753973576165494582210099714417904041798629606970801961152789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G035082P08AtanPositive.hi) = N3.frac (1600923672035) 1099511627776 := root129_rup_cert (1600923672035 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G035082P08AtanValue.lo = N3.frac (1600923672033) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G035082P08AtanValue.hi = N3.frac (1600923672035) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1600923672033 : Int) * 1099511627776 = (1600923672033 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G035082P08AtanPositive.lo) = q11EdgeS001G035082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1600923672035 : Int) * 1099511627776 = (1600923672035 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G035082P08AtanPositive.hi) = q11EdgeS001G035082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G035082P08 : EV := ⟨⟨((-54243523455 : Rat) / 68719476736), ((-108487046651 : Rat) / 137438953472)⟩, ⟨((317712347973 : Rat) / 2199023255552), ((317712351581 : Rat) / 2199023255552)⟩, ⟨((1600923672033 : Rat) / 1099511627776), ((1600923672035 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G035082P08AtU_exact : edge q11EdgeS001G035082P08U q11EdgeS001G035082Y = q11EdgeS001G035082P08 := by
  refine q11Edge082_exact q11EdgeS001G035082P08U q11EdgeS001G035082Y q11EdgeS001G035082P08LogArgument q11EdgeS001G035082P08AtanArgument q11EdgeS001G035082P08LogValue q11EdgeS001G035082P08AtanValue q11EdgeS001G035082P08
    q11EdgeS001G035082P08LogArgument_exact q11EdgeS001G035082P08AtanArgument_exact q11EdgeS001G035082P08LogValue_exact q11EdgeS001G035082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P08U = N3.frac (5758470891651384190079) (5016804105376814605000) := rfl
  have hBridge5 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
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
  have hInt17 : 0 < (5016804105376814605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5016804105376814604999 rfl
  have hInt18 : (0 : Int) * 5016804105376814605000 ≤ (5758470891651384190079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5758470891651384190079 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G035082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003360821075362921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003360821075362920 rfl
  have hInt22 : (0 : Int) * 1003360821075362921 ≤ (132757228810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132757228810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G035082P08LogValue.lo = N3.frac (317712347973) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G035082P08LogValue.hi = N3.frac (317712351581) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (317712347973 : Int) * (2199023255552 : Int) = (317712347973 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P08LogValue.lo) = N3.frac (317712347973) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (317712351581 : Int) * (2199023255552 : Int) = (317712351581 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P08LogValue.hi) = N3.frac (317712351581) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G035082P08AtanValue.lo = N3.frac (1600923672033) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G035082P08AtanValue.hi = N3.frac (1600923672035) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((317712347973 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1881310907579 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1881310907579) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11032068896272361720386640936960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5758470891651384190079 : Int) * (-1881310907579 : Int) * (11032068896272361720386640936960000 : Int) = (-10833474099439918964709135337708741 : Int) * 5016804105376814605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P08LogValue.lo) - (1 : Rat))) = N3.frac (-10833474099439918964709135337708741) (11032068896272361720386640936960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (132757228810000000 : Int) * (1600923672033 : Int) * (8618803825212782594052063232 : Int) = (1660423361214299834927578125 : Int) * 1003360821075362921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G035082Y * q11EdgeS001G035082P08AtanValue.lo) = N3.frac (1660423361214299834927578125) (8618803825212782594052063232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11032068896272361720386640936960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11032068896272361720386640936960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10833474099439918964709135337708741 : Int) * 8618803825212782594052063232 + (1660423361214299834927578125 : Int) * 11032068896272361720386640936960000) * (11032068896272361720386640936960000 : Int) = (-8708132197085615176001835337708741 : Int) * 11032068896272361720386640936960000 * 8618803825212782594052063232 := rfl
  have hBridge57 : ((q11EdgeS001G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P08AtanValue.lo)) = N3.frac (-8708132197085615176001835337708741) (11032068896272361720386640936960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((317712351581 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1881310903971 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1881310903971) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11032068896272361720386640936960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5758470891651384190079 : Int) * (-1881310903971 : Int) * (11032068896272361720386640936960000 : Int) = (-10833474078663355987630941179903709 : Int) * 5016804105376814605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10833474078663355987630941179903709) (11032068896272361720386640936960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (132757228810000000 : Int) * (1600923672035 : Int) * (8618803825212782594052063232 : Int) = (1660423361216374166627734375 : Int) * 1003360821075362921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G035082Y * q11EdgeS001G035082P08AtanValue.hi) = N3.frac (1660423361216374166627734375) (8618803825212782594052063232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11032068896272361720386640936960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11032068896272361720386640936960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10833474078663355987630941179903709 : Int) * 8618803825212782594052063232 + (1660423361216374166627734375 : Int) * 11032068896272361720386640936960000) * (11032068896272361720386640936960000 : Int) = (-8708132176306397054347441179903709 : Int) * 11032068896272361720386640936960000 * 8618803825212782594052063232 := rfl
  have hBridge77 : ((q11EdgeS001G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P08AtanValue.hi)) = N3.frac (-8708132176306397054347441179903709) (11032068896272361720386640936960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11032068896272361720386640936960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-867896375280 : Int) * 11032068896272361720386640936960000 ≤ (-8708132197085615176001835337708741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7813055368483845594790491255209984 rfl
  have hInt80 : (-8708132197085615176001835337708741 : Int) * 1099511627776 < ((-867896375280 : Int)+1) * 11032068896272361720386640936960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3219013527788516125596149681750015 rfl
  have hBridge81 : (rdn ((q11EdgeS001G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P08AtanValue.lo))) = N3.frac (-867896375280) 1099511627776 := root129_rdn_cert (-867896375280 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11032068896272361720386640936960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-867896373208 : Int)-1) * 11032068896272361720386640936960000 < (-8708132176306397054347441179903709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7390312041202837225372460374818815 rfl
  have hInt84 : (-8708132176306397054347441179903709 : Int) * 1099511627776 ≤ (-867896373208 : Int) * 11032068896272361720386640936960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3641756855069524495014180562141184 rfl
  have hBridge85 : (rup ((q11EdgeS001G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P08AtanValue.hi))) = N3.frac (-867896373208) 1099511627776 := root129_rup_cert (-867896373208 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G035082P08.g.lo = N3.frac (-54243523455) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-867896375280 : Int) * 68719476736 = (-54243523455 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P08AtanValue.lo))) = q11EdgeS001G035082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G035082P08.g.hi = N3.frac (-108487046651) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-867896373208 : Int) * 137438953472 = (-108487046651 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P08AtanValue.hi))) = q11EdgeS001G035082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G035082P08.l.lo = N3.frac (317712347973) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (317712347973 : Int) * 2199023255552 = (317712347973 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P08LogValue.lo) = q11EdgeS001G035082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G035082P08.l.hi = N3.frac (317712351581) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (317712351581 : Int) * 2199023255552 = (317712351581 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P08LogValue.hi) = q11EdgeS001G035082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G035082P08.a.lo = N3.frac (1600923672033) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1600923672033 : Int) * 1099511627776 = (1600923672033 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G035082P08AtanValue.lo = q11EdgeS001G035082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G035082P08.a.hi = N3.frac (1600923672035) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1600923672035 : Int) * 1099511627776 = (1600923672035 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G035082P08AtanValue.hi = q11EdgeS001G035082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G035082P08_exact : edge (q11EdgeS001G035082X - pinnedEdge 8) q11EdgeS001G035082Y = q11EdgeS001G035082P08 := by
  rw [q11EdgeS001G035082P08U_exact]
  exact q11EdgeS001G035082P08AtU_exact

end Li2Lean.P0.Q11Data
end
