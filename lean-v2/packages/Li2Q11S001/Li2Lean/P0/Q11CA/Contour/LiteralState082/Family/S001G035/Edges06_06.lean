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
def q11EdgeS001G035082P06U : Rat := ((7012671917995587841329 : Rat) / 5016804105376814605000)
def q11EdgeS001G035082P06LogArgument : Rat := ((49618179474476684031982755665188138080486241 : Rat) / 25168323431725661139517896296541306025000000)
def q11EdgeS001G035082P06AtanArgument : Rat := ((7012671917995587841329 : Rat) / 663786144050000000000)
theorem q11EdgeS001G035082P06U_exact : q11EdgeS001G035082X - pinnedEdge 6 = q11EdgeS001G035082P06U := by
  have hBridge1 : q11EdgeS001G035082X = N3.frac (12029476023372402446329) (5016804105376814605000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029476023372402446329 : Int) * 32 - (32 : Int) * 5016804105376814605000) * (5016804105376814605000 : Int) = (7012671917995587841329 : Int) * 5016804105376814605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G035082X - pinnedEdge 6) = N3.frac (7012671917995587841329) (5016804105376814605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G035082P06U = N3.frac (7012671917995587841329) (5016804105376814605000) := rfl
  have hInt9 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7012671917995587841329 : Int) * 5016804105376814605000 = (7012671917995587841329 : Int) * 5016804105376814605000 := rfl
  have hBridge12 : (q11EdgeS001G035082X - pinnedEdge 6) = q11EdgeS001G035082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G035082P06LogArgument_exact : q11EdgeS001G035082P06U ^ 2 + q11EdgeS001G035082Y ^ 2 = q11EdgeS001G035082P06LogArgument := by
  have hBridge1 : q11EdgeS001G035082P06U = N3.frac (7012671917995587841329) (5016804105376814605000) := rfl
  have hInt2 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7012671917995587841329 : Int) * (7012671917995587841329 : Int) * (25168323431725661139517896296541306025000000 : Int) = (49177567429443916681580255665188138080486241 : Int) * 5016804105376814605000 * 5016804105376814605000 := rfl
  have hBridge6 : (q11EdgeS001G035082P06U * q11EdgeS001G035082P06U) = N3.frac (49177567429443916681580255665188138080486241) (25168323431725661139517896296541306025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P06U ^ 2) = (q11EdgeS001G035082P06U * q11EdgeS001G035082P06U) := pow_two q11EdgeS001G035082P06U
  have hBridge8 : (q11EdgeS001G035082P06U ^ 2) = N3.frac (49177567429443916681580255665188138080486241) (25168323431725661139517896296541306025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((49177567429443916681580255665188138080486241 : Int) * 1006732937269026445580715851861652241 + (17624481801310694016100000000000000 : Int) * 25168323431725661139517896296541306025000000) * (25168323431725661139517896296541306025000000 : Int) = (49618179474476684031982755665188138080486241 : Int) * 25168323431725661139517896296541306025000000 * 1006732937269026445580715851861652241 := rfl
  have hBridge21 : ((q11EdgeS001G035082P06U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = N3.frac (49618179474476684031982755665188138080486241) (25168323431725661139517896296541306025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G035082P06LogArgument = N3.frac (49618179474476684031982755665188138080486241) (25168323431725661139517896296541306025000000) := rfl
  have hInt23 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49618179474476684031982755665188138080486241 : Int) * 25168323431725661139517896296541306025000000 = (49618179474476684031982755665188138080486241 : Int) * 25168323431725661139517896296541306025000000 := rfl
  have hBridge26 : ((q11EdgeS001G035082P06U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = q11EdgeS001G035082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G035082P06AtanArgument_exact : q11EdgeS001G035082P06U / q11EdgeS001G035082Y = q11EdgeS001G035082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G035082P06U = N3.frac (7012671917995587841329) (5016804105376814605000) := rfl
  have hBridge2 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (132757228810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7012671917995587841329 : Int) * 1003360821075362921 * (663786144050000000000 : Int) = (7012671917995587841329 : Int) * 5016804105376814605000 * (132757228810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G035082P06U / q11EdgeS001G035082Y) = N3.frac (7012671917995587841329) (663786144050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G035082P06AtanArgument = N3.frac (7012671917995587841329) (663786144050000000000) := rfl
  have hInt10 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7012671917995587841329 : Int) * 663786144050000000000 = (7012671917995587841329 : Int) * 663786144050000000000 := rfl
  have hBridge13 : (q11EdgeS001G035082P06U / q11EdgeS001G035082Y) = q11EdgeS001G035082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G035082P06LogK : Int := 1
def q11EdgeS001G035082P06LogDown : Rat := ((1083818026839 : Rat) / 1099511627776)
def q11EdgeS001G035082P06LogUp : Rat := ((135477253355 : Rat) / 137438953472)
def q11EdgeS001G035082P06LogY : Rat := ((-15693600937 : Rat) / 2183329654615)
theorem q11EdgeS001G035082P06LogK_exact : logRed q11EdgeS001G035082P06LogArgument = q11EdgeS001G035082P06LogK := by
  have hBridge1 : q11EdgeS001G035082P06LogArgument = N3.frac (49618179474476684031982755665188138080486241) (25168323431725661139517896296541306025000000) := rfl
  have hInt2 : (25168323431725661139517896296541306025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2197763005553495937850598717186823368412639 : Int) * 49618179474476684031982755665188138080486241 + (4332787583079852988257794569486292361262618 : Int) * 25168323431725661139517896296541306025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G035082P06LogArgument.num = (49618179474476684031982755665188138080486241 : Int) ∧ q11EdgeS001G035082P06LogArgument.den = (25168323431725661139517896296541306025000000 : Nat) := N3.canonical hInt2 (-2197763005553495937850598717186823368412639) (4332787583079852988257794569486292361262618) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49618179474476684031982755665188138080486241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49618179474476684031982755665188138080486241 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49618179474476684031982755665188138080486241 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25168323431725661139517896296541306025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25168323431725661139517896296541306025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25168323431725661139517896296541306025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50336646863451322279035792593082612050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49618179474476684031982755665188138080486241 : Int) * 1 * (50336646863451322279035792593082612050000000 : Int) = (49618179474476684031982755665188138080486241 : Int) * 25168323431725661139517896296541306025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G035082P06LogArgument / pow2z (1 : Int)) = N3.frac (49618179474476684031982755665188138080486241) (50336646863451322279035792593082612050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50336646863451322279035792593082612050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50336646863451322279035792593082612049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49618179474476684031982755665188138080486241 : Int) * 3 ≤ (4 : Int) * 50336646863451322279035792593082612050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52492049030375237020194903376766033958541277 rfl
  have hBridge42 : (q11EdgeS001G035082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50336646863451322279035792593082612050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50336646863451322279035792593082612049999999 rfl
  have hInt45 : (2 : Int) * 50336646863451322279035792593082612050000000 ≤ (49618179474476684031982755665188138080486241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48181244696527407537876681809399190141458723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G035082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G035082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G035082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49618179474476684031982755665188138080486241 : Int) - (Nat.log2 25168323431725661139517896296541306025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G035082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G035082P06LogDown_exact : rdn (q11EdgeS001G035082P06LogArgument / pow2z q11EdgeS001G035082P06LogK) = q11EdgeS001G035082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G035082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G035082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G035082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P06LogArgument = N3.frac (49618179474476684031982755665188138080486241) (25168323431725661139517896296541306025000000) := rfl
  have hInt10 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50336646863451322279035792593082612050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49618179474476684031982755665188138080486241 : Int) * 1 * (50336646863451322279035792593082612050000000 : Int) = (49618179474476684031982755665188138080486241 : Int) * 25168323431725661139517896296541306025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P06LogArgument / pow2z q11EdgeS001G035082P06LogK) = N3.frac (49618179474476684031982755665188138080486241) (50336646863451322279035792593082612050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50336646863451322279035792593082612050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1083818026839 : Int) * 50336646863451322279035792593082612050000000 ≤ (49618179474476684031982755665188138080486241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26220727774133222501847525610954133531430016 rfl
  have hInt18 : (49618179474476684031982755665188138080486241 : Int) * 1099511627776 < ((1083818026839 : Int)+1) * 50336646863451322279035792593082612050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24115919089318099777188266982128478518569983 rfl
  have hBridge19 : (rdn (q11EdgeS001G035082P06LogArgument / pow2z q11EdgeS001G035082P06LogK)) = N3.frac (1083818026839) 1099511627776 := root129_rdn_cert (1083818026839 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G035082P06LogDown = N3.frac (1083818026839) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1083818026839 : Int) * 1099511627776 = (1083818026839 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G035082P06LogArgument / pow2z q11EdgeS001G035082P06LogK)) = q11EdgeS001G035082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G035082P06LogUp_exact : rup (q11EdgeS001G035082P06LogArgument / pow2z q11EdgeS001G035082P06LogK) = q11EdgeS001G035082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G035082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G035082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G035082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P06LogArgument = N3.frac (49618179474476684031982755665188138080486241) (25168323431725661139517896296541306025000000) := rfl
  have hInt10 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50336646863451322279035792593082612050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49618179474476684031982755665188138080486241 : Int) * 1 * (50336646863451322279035792593082612050000000 : Int) = (49618179474476684031982755665188138080486241 : Int) * 25168323431725661139517896296541306025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P06LogArgument / pow2z q11EdgeS001G035082P06LogK) = N3.frac (49618179474476684031982755665188138080486241) (50336646863451322279035792593082612050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50336646863451322279035792593082612050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1083818026840 : Int)-1) * 50336646863451322279035792593082612050000000 < (49618179474476684031982755665188138080486241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26220727774133222501847525610954133531430015 rfl
  have hInt18 : (49618179474476684031982755665188138080486241 : Int) * 1099511627776 ≤ (1083818026840 : Int) * 50336646863451322279035792593082612050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24115919089318099777188266982128478518569984 rfl
  have hBridge19 : (rup (q11EdgeS001G035082P06LogArgument / pow2z q11EdgeS001G035082P06LogK)) = N3.frac (1083818026840) 1099511627776 := root129_rup_cert (1083818026840 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G035082P06LogUp = N3.frac (135477253355) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1083818026840 : Int) * 137438953472 = (135477253355 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G035082P06LogArgument / pow2z q11EdgeS001G035082P06LogK)) = q11EdgeS001G035082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G035082P06LogY_exact : logCoordinate q11EdgeS001G035082P06LogDown = q11EdgeS001G035082P06LogY := by
  have hBridge1 : q11EdgeS001G035082P06LogDown = N3.frac (1083818026839) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1083818026839 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-15693600937 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G035082P06LogDown - (1 : Rat)) = N3.frac (-15693600937) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1083818026839 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2183329654615 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G035082P06LogDown + (1 : Rat)) = N3.frac (2183329654615) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-15693600937 : Int) * 1099511627776 * (2183329654615 : Int) = (-15693600937 : Int) * 1099511627776 * (2183329654615 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G035082P06LogDown - (1 : Rat)) / (q11EdgeS001G035082P06LogDown + (1 : Rat))) = N3.frac (-15693600937) (2183329654615) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G035082P06LogDown = ((q11EdgeS001G035082P06LogDown - (1 : Rat)) / (q11EdgeS001G035082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G035082P06LogDown = N3.frac (-15693600937) (2183329654615) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G035082P06LogY = N3.frac (-15693600937) (2183329654615) := rfl
  have hInt23 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-15693600937 : Int) * 2183329654615 = (-15693600937 : Int) * 2183329654615 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G035082P06LogDown = q11EdgeS001G035082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G035082P06LogH0 : Rat := ((243688934726338028946758349542163842106078890630650553185696242515066227460112004533085267406442105418594515277081529689830116 : Rat) / 243684737840833295116083887045089317966748854133016830891916219704900011163911951972182224342750529760028845937210295419921875)
def q11EdgeS001G035082P06LogH1 : Rat := ((17040483431980146751945613188248459146893451268515796918268262844405549024237098580895266780201801089 : Rat) / 51119865535710613454936220813409857263478438945161942213925178914818202969563039509024616392351171875)
def q11EdgeS001G035082P06LogH2 : Rat := ((2144850859013155348410616867642239776586222651543182705919283800570211501856 : Rat) / 10723858521234165223835459003117827252871674273977885331876048655178606421875)
def q11EdgeS001G035082P06LogH3 : Rat := ((2249727417603482071128917119478010214815465960091343 : Rat) / 15747459087539557277358890689915538076457875563383125)
def q11EdgeS001G035082P06LogH4 : Rat := ((52438428789927135364282196 : Rat) / 471925909691404263889024275)
def q11EdgeS001G035082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082P06LogP1 : Rat := ((246289110369807277969 : Rat) / 4766928380721255190798225)
def q11EdgeS001G035082P06LogP2 : Rat := ((60658325886751110861772658018841232764961 : Rat) / 22723606186925768076996956262504383948712663150625)
def q11EdgeS001G035082P06LogP3 : Rat := ((14939485119169782267993277434573866929042680479100562970444209 : Rat) / 108321803244789547715509686900180073261330043171493791231071198537157640625)
def q11EdgeS001G035082P06LogP4 : Rat := ((3679432499383299939856404547029278115283148145703754193489252524779439929069331521 : Rat) / 516362278138491044999355765792018760237155948941029719332577564796143464339020601101258751437890625)
def q11EdgeS001G035082P06LogP5 : Rat := ((906204156938869408117899825622772429223735739963451537432910939051710624874094190867516235259460560849 : Rat) / 2461461998392255506223069566112013312795442971040574049413295148534343547110221737092749740835863936969988342800103994140625)
def q11EdgeS001G035082P06LogP6 : Rat := ((223188215625895363493340102470234503264629098541161333363747344492422958104501288642695537561834878276816784852878781635681 : Rat) / 11733613058202899388119003368749766893446661660937399045457935192142195460864726683175410739649142731000650604115128854192242106682768381816650390625)
theorem q11EdgeS001G035082P06LogH6_exact : hsum (q11EdgeS001G035082P06LogY ^ 2) 6 0 = q11EdgeS001G035082P06LogH6 := by
  have hBridge1 : q11EdgeS001G035082P06LogY = N3.frac (-15693600937) (2183329654615) := rfl
  have hInt2 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15693600937 : Int) * (-15693600937 : Int) * (4766928380721255190798225 : Int) = (246289110369807277969 : Int) * 2183329654615 * 2183329654615 := rfl
  have hBridge6 : (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogY) = N3.frac (246289110369807277969) (4766928380721255190798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P06LogY ^ 2) = (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogY) := pow_two q11EdgeS001G035082P06LogY
  have hBridge8 : (q11EdgeS001G035082P06LogY ^ 2) = N3.frac (246289110369807277969) (4766928380721255190798225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G035082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G035082P06LogH5_exact : hsum (q11EdgeS001G035082P06LogY ^ 2) 5 1 = q11EdgeS001G035082P06LogH5 := by
  have hBridge1 : q11EdgeS001G035082P06LogY = N3.frac (-15693600937) (2183329654615) := rfl
  have hInt2 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15693600937 : Int) * (-15693600937 : Int) * (4766928380721255190798225 : Int) = (246289110369807277969 : Int) * 2183329654615 * 2183329654615 := rfl
  have hBridge6 : (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogY) = N3.frac (246289110369807277969) (4766928380721255190798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P06LogY ^ 2) = (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogY) := pow_two q11EdgeS001G035082P06LogY
  have hBridge8 : (q11EdgeS001G035082P06LogY ^ 2) = N3.frac (246289110369807277969) (4766928380721255190798225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (246289110369807277969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4766928380721255190798225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G035082P06LogY ^ 2) * q11EdgeS001G035082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082P06LogY ^ 2) * q11EdgeS001G035082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082P06LogY ^ 2) * q11EdgeS001G035082P06LogH6)) = q11EdgeS001G035082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P06LogY ^ 2) 5 0 q11EdgeS001G035082P06LogH6 q11EdgeS001G035082P06LogH5 q11EdgeS001G035082P06LogH6_exact hBridge32
theorem q11EdgeS001G035082P06LogH4_exact : hsum (q11EdgeS001G035082P06LogY ^ 2) 4 2 = q11EdgeS001G035082P06LogH4 := by
  have hBridge1 : q11EdgeS001G035082P06LogY = N3.frac (-15693600937) (2183329654615) := rfl
  have hInt2 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15693600937 : Int) * (-15693600937 : Int) * (4766928380721255190798225 : Int) = (246289110369807277969 : Int) * 2183329654615 * 2183329654615 := rfl
  have hBridge6 : (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogY) = N3.frac (246289110369807277969) (4766928380721255190798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P06LogY ^ 2) = (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogY) := pow_two q11EdgeS001G035082P06LogY
  have hBridge8 : (q11EdgeS001G035082P06LogY ^ 2) = N3.frac (246289110369807277969) (4766928380721255190798225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P06LogH4 = N3.frac (52438428789927135364282196) (471925909691404263889024275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52436212187933807098780475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (246289110369807277969 : Int) * (1 : Int) * (52436212187933807098780475 : Int) = (246289110369807277969 : Int) * 4766928380721255190798225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G035082P06LogY ^ 2) * q11EdgeS001G035082P06LogH5) = N3.frac (246289110369807277969) (52436212187933807098780475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52436212187933807098780475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (471925909691404263889024275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52436212187933807098780475 + (246289110369807277969 : Int) * 9) * (471925909691404263889024275 : Int) = (52438428789927135364282196 : Int) * 9 * 52436212187933807098780475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082P06LogY ^ 2) * q11EdgeS001G035082P06LogH5)) = N3.frac (52438428789927135364282196) (471925909691404263889024275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (471925909691404263889024275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (471925909691404263889024275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52438428789927135364282196 : Int) * 471925909691404263889024275 = (52438428789927135364282196 : Int) * 471925909691404263889024275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082P06LogY ^ 2) * q11EdgeS001G035082P06LogH5)) = q11EdgeS001G035082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P06LogY ^ 2) 4 1 q11EdgeS001G035082P06LogH5 q11EdgeS001G035082P06LogH4 q11EdgeS001G035082P06LogH5_exact hBridge32
theorem q11EdgeS001G035082P06LogH3_exact : hsum (q11EdgeS001G035082P06LogY ^ 2) 3 3 = q11EdgeS001G035082P06LogH3 := by
  have hBridge1 : q11EdgeS001G035082P06LogY = N3.frac (-15693600937) (2183329654615) := rfl
  have hInt2 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15693600937 : Int) * (-15693600937 : Int) * (4766928380721255190798225 : Int) = (246289110369807277969 : Int) * 2183329654615 * 2183329654615 := rfl
  have hBridge6 : (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogY) = N3.frac (246289110369807277969) (4766928380721255190798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P06LogY ^ 2) = (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogY) := pow_two q11EdgeS001G035082P06LogY
  have hBridge8 : (q11EdgeS001G035082P06LogY ^ 2) = N3.frac (246289110369807277969) (4766928380721255190798225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P06LogH3 = N3.frac (2249727417603482071128917119478010214815465960091343) (15747459087539557277358890689915538076457875563383125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P06LogH4 = N3.frac (52438428789927135364282196) (471925909691404263889024275) := rfl
  have hInt19 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (471925909691404263889024275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2249637012505651039622698669987934010922553651911875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (246289110369807277969 : Int) * (52438428789927135364282196 : Int) * (2249637012505651039622698669987934010922553651911875 : Int) = (12915013975861643745492784296600556130329739924 : Int) * 4766928380721255190798225 * 471925909691404263889024275 := rfl
  have hBridge23 : ((q11EdgeS001G035082P06LogY ^ 2) * q11EdgeS001G035082P06LogH4) = N3.frac (12915013975861643745492784296600556130329739924) (2249637012505651039622698669987934010922553651911875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2249637012505651039622698669987934010922553651911875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15747459087539557277358890689915538076457875563383125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2249637012505651039622698669987934010922553651911875 + (12915013975861643745492784296600556130329739924 : Int) * 7) * (15747459087539557277358890689915538076457875563383125 : Int) = (2249727417603482071128917119478010214815465960091343 : Int) * 7 * 2249637012505651039622698669987934010922553651911875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082P06LogY ^ 2) * q11EdgeS001G035082P06LogH4)) = N3.frac (2249727417603482071128917119478010214815465960091343) (15747459087539557277358890689915538076457875563383125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15747459087539557277358890689915538076457875563383125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15747459087539557277358890689915538076457875563383125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2249727417603482071128917119478010214815465960091343 : Int) * 15747459087539557277358890689915538076457875563383125 = (2249727417603482071128917119478010214815465960091343 : Int) * 15747459087539557277358890689915538076457875563383125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082P06LogY ^ 2) * q11EdgeS001G035082P06LogH4)) = q11EdgeS001G035082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P06LogY ^ 2) 3 2 q11EdgeS001G035082P06LogH4 q11EdgeS001G035082P06LogH3 q11EdgeS001G035082P06LogH4_exact hBridge32
theorem q11EdgeS001G035082P06LogH2_exact : hsum (q11EdgeS001G035082P06LogY ^ 2) 2 4 = q11EdgeS001G035082P06LogH2 := by
  have hBridge1 : q11EdgeS001G035082P06LogY = N3.frac (-15693600937) (2183329654615) := rfl
  have hInt2 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15693600937 : Int) * (-15693600937 : Int) * (4766928380721255190798225 : Int) = (246289110369807277969 : Int) * 2183329654615 * 2183329654615 := rfl
  have hBridge6 : (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogY) = N3.frac (246289110369807277969) (4766928380721255190798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P06LogY ^ 2) = (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogY) := pow_two q11EdgeS001G035082P06LogY
  have hBridge8 : (q11EdgeS001G035082P06LogY ^ 2) = N3.frac (246289110369807277969) (4766928380721255190798225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P06LogH2 = N3.frac (2144850859013155348410616867642239776586222651543182705919283800570211501856) (10723858521234165223835459003117827252871674273977885331876048655178606421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P06LogH3 = N3.frac (2249727417603482071128917119478010214815465960091343) (15747459087539557277358890689915538076457875563383125) := rfl
  have hInt19 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15747459087539557277358890689915538076457875563383125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10723858521234165223835459003117827252871674273977885331876048655178606421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (246289110369807277969 : Int) * (2249727417603482071128917119478010214815465960091343 : Int) * (10723858521234165223835459003117827252871674273977885331876048655178606421875 : Int) = (79154766322303643525067018674326011887796747605639544074069534490217481 : Int) * 4766928380721255190798225 * 15747459087539557277358890689915538076457875563383125 := rfl
  have hBridge23 : ((q11EdgeS001G035082P06LogY ^ 2) * q11EdgeS001G035082P06LogH3) = N3.frac (79154766322303643525067018674326011887796747605639544074069534490217481) (10723858521234165223835459003117827252871674273977885331876048655178606421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10723858521234165223835459003117827252871674273977885331876048655178606421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10723858521234165223835459003117827252871674273977885331876048655178606421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10723858521234165223835459003117827252871674273977885331876048655178606421875 + (79154766322303643525067018674326011887796747605639544074069534490217481 : Int) * 5) * (10723858521234165223835459003117827252871674273977885331876048655178606421875 : Int) = (2144850859013155348410616867642239776586222651543182705919283800570211501856 : Int) * 5 * 10723858521234165223835459003117827252871674273977885331876048655178606421875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082P06LogY ^ 2) * q11EdgeS001G035082P06LogH3)) = N3.frac (2144850859013155348410616867642239776586222651543182705919283800570211501856) (10723858521234165223835459003117827252871674273977885331876048655178606421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10723858521234165223835459003117827252871674273977885331876048655178606421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10723858521234165223835459003117827252871674273977885331876048655178606421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2144850859013155348410616867642239776586222651543182705919283800570211501856 : Int) * 10723858521234165223835459003117827252871674273977885331876048655178606421875 = (2144850859013155348410616867642239776586222651543182705919283800570211501856 : Int) * 10723858521234165223835459003117827252871674273977885331876048655178606421875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082P06LogY ^ 2) * q11EdgeS001G035082P06LogH3)) = q11EdgeS001G035082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P06LogY ^ 2) 2 3 q11EdgeS001G035082P06LogH3 q11EdgeS001G035082P06LogH2 q11EdgeS001G035082P06LogH3_exact hBridge32
theorem q11EdgeS001G035082P06LogH1_exact : hsum (q11EdgeS001G035082P06LogY ^ 2) 1 5 = q11EdgeS001G035082P06LogH1 := by
  have hBridge1 : q11EdgeS001G035082P06LogY = N3.frac (-15693600937) (2183329654615) := rfl
  have hInt2 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15693600937 : Int) * (-15693600937 : Int) * (4766928380721255190798225 : Int) = (246289110369807277969 : Int) * 2183329654615 * 2183329654615 := rfl
  have hBridge6 : (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogY) = N3.frac (246289110369807277969) (4766928380721255190798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P06LogY ^ 2) = (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogY) := pow_two q11EdgeS001G035082P06LogY
  have hBridge8 : (q11EdgeS001G035082P06LogY ^ 2) = N3.frac (246289110369807277969) (4766928380721255190798225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P06LogH1 = N3.frac (17040483431980146751945613188248459146893451268515796918268262844405549024237098580895266780201801089) (51119865535710613454936220813409857263478438945161942213925178914818202969563039509024616392351171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P06LogH2 = N3.frac (2144850859013155348410616867642239776586222651543182705919283800570211501856) (10723858521234165223835459003117827252871674273977885331876048655178606421875) := rfl
  have hInt19 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10723858521234165223835459003117827252871674273977885331876048655178606421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51119865535710613454936220813409857263478438945161942213925178914818202969563039509024616392351171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (246289110369807277969 : Int) * (2144850859013155348410616867642239776586222651543182705919283800570211501856 : Int) * (51119865535710613454936220813409857263478438945161942213925178914818202969563039509024616392351171875 : Int) = (528253409942266966872917111840059067304953461816180293203206132814701049418744553727982751410464 : Int) * 4766928380721255190798225 * 10723858521234165223835459003117827252871674273977885331876048655178606421875 := rfl
  have hBridge23 : ((q11EdgeS001G035082P06LogY ^ 2) * q11EdgeS001G035082P06LogH2) = N3.frac (528253409942266966872917111840059067304953461816180293203206132814701049418744553727982751410464) (51119865535710613454936220813409857263478438945161942213925178914818202969563039509024616392351171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51119865535710613454936220813409857263478438945161942213925178914818202969563039509024616392351171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51119865535710613454936220813409857263478438945161942213925178914818202969563039509024616392351171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51119865535710613454936220813409857263478438945161942213925178914818202969563039509024616392351171875 + (528253409942266966872917111840059067304953461816180293203206132814701049418744553727982751410464 : Int) * 3) * (51119865535710613454936220813409857263478438945161942213925178914818202969563039509024616392351171875 : Int) = (17040483431980146751945613188248459146893451268515796918268262844405549024237098580895266780201801089 : Int) * 3 * 51119865535710613454936220813409857263478438945161942213925178914818202969563039509024616392351171875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082P06LogY ^ 2) * q11EdgeS001G035082P06LogH2)) = N3.frac (17040483431980146751945613188248459146893451268515796918268262844405549024237098580895266780201801089) (51119865535710613454936220813409857263478438945161942213925178914818202969563039509024616392351171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51119865535710613454936220813409857263478438945161942213925178914818202969563039509024616392351171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51119865535710613454936220813409857263478438945161942213925178914818202969563039509024616392351171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17040483431980146751945613188248459146893451268515796918268262844405549024237098580895266780201801089 : Int) * 51119865535710613454936220813409857263478438945161942213925178914818202969563039509024616392351171875 = (17040483431980146751945613188248459146893451268515796918268262844405549024237098580895266780201801089 : Int) * 51119865535710613454936220813409857263478438945161942213925178914818202969563039509024616392351171875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082P06LogY ^ 2) * q11EdgeS001G035082P06LogH2)) = q11EdgeS001G035082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P06LogY ^ 2) 1 4 q11EdgeS001G035082P06LogH2 q11EdgeS001G035082P06LogH1 q11EdgeS001G035082P06LogH2_exact hBridge32
theorem q11EdgeS001G035082P06LogH0_exact : hsum (q11EdgeS001G035082P06LogY ^ 2) 0 6 = q11EdgeS001G035082P06LogH0 := by
  have hBridge1 : q11EdgeS001G035082P06LogY = N3.frac (-15693600937) (2183329654615) := rfl
  have hInt2 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15693600937 : Int) * (-15693600937 : Int) * (4766928380721255190798225 : Int) = (246289110369807277969 : Int) * 2183329654615 * 2183329654615 := rfl
  have hBridge6 : (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogY) = N3.frac (246289110369807277969) (4766928380721255190798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P06LogY ^ 2) = (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogY) := pow_two q11EdgeS001G035082P06LogY
  have hBridge8 : (q11EdgeS001G035082P06LogY ^ 2) = N3.frac (246289110369807277969) (4766928380721255190798225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P06LogH0 = N3.frac (243688934726338028946758349542163842106078890630650553185696242515066227460112004533085267406442105418594515277081529689830116) (243684737840833295116083887045089317966748854133016830891916219704900011163911951972182224342750529760028845937210295419921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P06LogH1 = N3.frac (17040483431980146751945613188248459146893451268515796918268262844405549024237098580895266780201801089) (51119865535710613454936220813409857263478438945161942213925178914818202969563039509024616392351171875) := rfl
  have hInt19 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51119865535710613454936220813409857263478438945161942213925178914818202969563039509024616392351171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (243684737840833295116083887045089317966748854133016830891916219704900011163911951972182224342750529760028845937210295419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (246289110369807277969 : Int) * (17040483431980146751945613188248459146893451268515796918268262844405549024237098580895266780201801089 : Int) * (243684737840833295116083887045089317966748854133016830891916219704900011163911951972182224342750529760028845937210295419921875 : Int) = (4196885504733830674462497074524139330036497633722293780022810166216296200052560903043063691575658565669339871234269908241 : Int) * 4766928380721255190798225 * 51119865535710613454936220813409857263478438945161942213925178914818202969563039509024616392351171875 := rfl
  have hBridge23 : ((q11EdgeS001G035082P06LogY ^ 2) * q11EdgeS001G035082P06LogH1) = N3.frac (4196885504733830674462497074524139330036497633722293780022810166216296200052560903043063691575658565669339871234269908241) (243684737840833295116083887045089317966748854133016830891916219704900011163911951972182224342750529760028845937210295419921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (243684737840833295116083887045089317966748854133016830891916219704900011163911951972182224342750529760028845937210295419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (243684737840833295116083887045089317966748854133016830891916219704900011163911951972182224342750529760028845937210295419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 243684737840833295116083887045089317966748854133016830891916219704900011163911951972182224342750529760028845937210295419921875 + (4196885504733830674462497074524139330036497633722293780022810166216296200052560903043063691575658565669339871234269908241 : Int) * 1) * (243684737840833295116083887045089317966748854133016830891916219704900011163911951972182224342750529760028845937210295419921875 : Int) = (243688934726338028946758349542163842106078890630650553185696242515066227460112004533085267406442105418594515277081529689830116 : Int) * 1 * 243684737840833295116083887045089317966748854133016830891916219704900011163911951972182224342750529760028845937210295419921875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082P06LogY ^ 2) * q11EdgeS001G035082P06LogH1)) = N3.frac (243688934726338028946758349542163842106078890630650553185696242515066227460112004533085267406442105418594515277081529689830116) (243684737840833295116083887045089317966748854133016830891916219704900011163911951972182224342750529760028845937210295419921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (243684737840833295116083887045089317966748854133016830891916219704900011163911951972182224342750529760028845937210295419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (243684737840833295116083887045089317966748854133016830891916219704900011163911951972182224342750529760028845937210295419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (243688934726338028946758349542163842106078890630650553185696242515066227460112004533085267406442105418594515277081529689830116 : Int) * 243684737840833295116083887045089317966748854133016830891916219704900011163911951972182224342750529760028845937210295419921875 = (243688934726338028946758349542163842106078890630650553185696242515066227460112004533085267406442105418594515277081529689830116 : Int) * 243684737840833295116083887045089317966748854133016830891916219704900011163911951972182224342750529760028845937210295419921875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082P06LogY ^ 2) * q11EdgeS001G035082P06LogH1)) = q11EdgeS001G035082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P06LogY ^ 2) 0 5 q11EdgeS001G035082P06LogH1 q11EdgeS001G035082P06LogH0 q11EdgeS001G035082P06LogH1_exact hBridge32
theorem q11EdgeS001G035082P06LogP0_exact : (q11EdgeS001G035082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G035082P06LogP0 := by
  have hBridge1 : q11EdgeS001G035082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G035082P06LogP1_exact : (q11EdgeS001G035082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G035082P06LogP1 := by
  have hBridge1 : q11EdgeS001G035082P06LogP1 = N3.frac (246289110369807277969) (4766928380721255190798225) := rfl
  have hBridge2 : q11EdgeS001G035082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082P06LogY = N3.frac (-15693600937) (2183329654615) := rfl
  have hInt4 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15693600937 : Int) * (-15693600937 : Int) * (4766928380721255190798225 : Int) = (246289110369807277969 : Int) * 2183329654615 * 2183329654615 := rfl
  have hBridge8 : (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogY) = N3.frac (246289110369807277969) (4766928380721255190798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P06LogY ^ 2) = (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogY) := pow_two q11EdgeS001G035082P06LogY
  have hBridge10 : (q11EdgeS001G035082P06LogY ^ 2) = N3.frac (246289110369807277969) (4766928380721255190798225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (246289110369807277969 : Int) * (4766928380721255190798225 : Int) = (246289110369807277969 : Int) * 1 * 4766928380721255190798225 := rfl
  have hBridge15 : (q11EdgeS001G035082P06LogP0 * (q11EdgeS001G035082P06LogY ^ 2)) = N3.frac (246289110369807277969) (4766928380721255190798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246289110369807277969 : Int) * 4766928380721255190798225 = (246289110369807277969 : Int) * 4766928380721255190798225 := rfl
  have hBridge19 : (q11EdgeS001G035082P06LogP0 * (q11EdgeS001G035082P06LogY ^ 2)) = q11EdgeS001G035082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P06LogY ^ 2) 0 q11EdgeS001G035082P06LogP0 q11EdgeS001G035082P06LogP1 q11EdgeS001G035082P06LogP0_exact hBridge19
theorem q11EdgeS001G035082P06LogP2_exact : (q11EdgeS001G035082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G035082P06LogP2 := by
  have hBridge1 : q11EdgeS001G035082P06LogP2 = N3.frac (60658325886751110861772658018841232764961) (22723606186925768076996956262504383948712663150625) := rfl
  have hBridge2 : q11EdgeS001G035082P06LogP1 = N3.frac (246289110369807277969) (4766928380721255190798225) := rfl
  have hBridge3 : q11EdgeS001G035082P06LogY = N3.frac (-15693600937) (2183329654615) := rfl
  have hInt4 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15693600937 : Int) * (-15693600937 : Int) * (4766928380721255190798225 : Int) = (246289110369807277969 : Int) * 2183329654615 * 2183329654615 := rfl
  have hBridge8 : (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogY) = N3.frac (246289110369807277969) (4766928380721255190798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P06LogY ^ 2) = (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogY) := pow_two q11EdgeS001G035082P06LogY
  have hBridge10 : (q11EdgeS001G035082P06LogY ^ 2) = N3.frac (246289110369807277969) (4766928380721255190798225) := hBridge9.trans hBridge8
  have hInt11 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22723606186925768076996956262504383948712663150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (246289110369807277969 : Int) * (246289110369807277969 : Int) * (22723606186925768076996956262504383948712663150625 : Int) = (60658325886751110861772658018841232764961 : Int) * 4766928380721255190798225 * 4766928380721255190798225 := rfl
  have hBridge15 : (q11EdgeS001G035082P06LogP1 * (q11EdgeS001G035082P06LogY ^ 2)) = N3.frac (60658325886751110861772658018841232764961) (22723606186925768076996956262504383948712663150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22723606186925768076996956262504383948712663150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22723606186925768076996956262504383948712663150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60658325886751110861772658018841232764961 : Int) * 22723606186925768076996956262504383948712663150625 = (60658325886751110861772658018841232764961 : Int) * 22723606186925768076996956262504383948712663150625 := rfl
  have hBridge19 : (q11EdgeS001G035082P06LogP1 * (q11EdgeS001G035082P06LogY ^ 2)) = q11EdgeS001G035082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P06LogY ^ 2) 1 q11EdgeS001G035082P06LogP1 q11EdgeS001G035082P06LogP2 q11EdgeS001G035082P06LogP1_exact hBridge19
theorem q11EdgeS001G035082P06LogP3_exact : (q11EdgeS001G035082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G035082P06LogP3 := by
  have hBridge1 : q11EdgeS001G035082P06LogP3 = N3.frac (14939485119169782267993277434573866929042680479100562970444209) (108321803244789547715509686900180073261330043171493791231071198537157640625) := rfl
  have hBridge2 : q11EdgeS001G035082P06LogP2 = N3.frac (60658325886751110861772658018841232764961) (22723606186925768076996956262504383948712663150625) := rfl
  have hBridge3 : q11EdgeS001G035082P06LogY = N3.frac (-15693600937) (2183329654615) := rfl
  have hInt4 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15693600937 : Int) * (-15693600937 : Int) * (4766928380721255190798225 : Int) = (246289110369807277969 : Int) * 2183329654615 * 2183329654615 := rfl
  have hBridge8 : (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogY) = N3.frac (246289110369807277969) (4766928380721255190798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P06LogY ^ 2) = (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogY) := pow_two q11EdgeS001G035082P06LogY
  have hBridge10 : (q11EdgeS001G035082P06LogY ^ 2) = N3.frac (246289110369807277969) (4766928380721255190798225) := hBridge9.trans hBridge8
  have hInt11 : (22723606186925768076996956262504383948712663150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108321803244789547715509686900180073261330043171493791231071198537157640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60658325886751110861772658018841232764961 : Int) * (246289110369807277969 : Int) * (108321803244789547715509686900180073261330043171493791231071198537157640625 : Int) = (14939485119169782267993277434573866929042680479100562970444209 : Int) * 22723606186925768076996956262504383948712663150625 * 4766928380721255190798225 := rfl
  have hBridge15 : (q11EdgeS001G035082P06LogP2 * (q11EdgeS001G035082P06LogY ^ 2)) = N3.frac (14939485119169782267993277434573866929042680479100562970444209) (108321803244789547715509686900180073261330043171493791231071198537157640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108321803244789547715509686900180073261330043171493791231071198537157640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108321803244789547715509686900180073261330043171493791231071198537157640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14939485119169782267993277434573866929042680479100562970444209 : Int) * 108321803244789547715509686900180073261330043171493791231071198537157640625 = (14939485119169782267993277434573866929042680479100562970444209 : Int) * 108321803244789547715509686900180073261330043171493791231071198537157640625 := rfl
  have hBridge19 : (q11EdgeS001G035082P06LogP2 * (q11EdgeS001G035082P06LogY ^ 2)) = q11EdgeS001G035082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P06LogY ^ 2) 2 q11EdgeS001G035082P06LogP2 q11EdgeS001G035082P06LogP3 q11EdgeS001G035082P06LogP2_exact hBridge19
theorem q11EdgeS001G035082P06LogP4_exact : (q11EdgeS001G035082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G035082P06LogP4 := by
  have hBridge1 : q11EdgeS001G035082P06LogP4 = N3.frac (3679432499383299939856404547029278115283148145703754193489252524779439929069331521) (516362278138491044999355765792018760237155948941029719332577564796143464339020601101258751437890625) := rfl
  have hBridge2 : q11EdgeS001G035082P06LogP3 = N3.frac (14939485119169782267993277434573866929042680479100562970444209) (108321803244789547715509686900180073261330043171493791231071198537157640625) := rfl
  have hBridge3 : q11EdgeS001G035082P06LogY = N3.frac (-15693600937) (2183329654615) := rfl
  have hInt4 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15693600937 : Int) * (-15693600937 : Int) * (4766928380721255190798225 : Int) = (246289110369807277969 : Int) * 2183329654615 * 2183329654615 := rfl
  have hBridge8 : (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogY) = N3.frac (246289110369807277969) (4766928380721255190798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P06LogY ^ 2) = (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogY) := pow_two q11EdgeS001G035082P06LogY
  have hBridge10 : (q11EdgeS001G035082P06LogY ^ 2) = N3.frac (246289110369807277969) (4766928380721255190798225) := hBridge9.trans hBridge8
  have hInt11 : (108321803244789547715509686900180073261330043171493791231071198537157640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (516362278138491044999355765792018760237155948941029719332577564796143464339020601101258751437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14939485119169782267993277434573866929042680479100562970444209 : Int) * (246289110369807277969 : Int) * (516362278138491044999355765792018760237155948941029719332577564796143464339020601101258751437890625 : Int) = (3679432499383299939856404547029278115283148145703754193489252524779439929069331521 : Int) * 108321803244789547715509686900180073261330043171493791231071198537157640625 * 4766928380721255190798225 := rfl
  have hBridge15 : (q11EdgeS001G035082P06LogP3 * (q11EdgeS001G035082P06LogY ^ 2)) = N3.frac (3679432499383299939856404547029278115283148145703754193489252524779439929069331521) (516362278138491044999355765792018760237155948941029719332577564796143464339020601101258751437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (516362278138491044999355765792018760237155948941029719332577564796143464339020601101258751437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (516362278138491044999355765792018760237155948941029719332577564796143464339020601101258751437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3679432499383299939856404547029278115283148145703754193489252524779439929069331521 : Int) * 516362278138491044999355765792018760237155948941029719332577564796143464339020601101258751437890625 = (3679432499383299939856404547029278115283148145703754193489252524779439929069331521 : Int) * 516362278138491044999355765792018760237155948941029719332577564796143464339020601101258751437890625 := rfl
  have hBridge19 : (q11EdgeS001G035082P06LogP3 * (q11EdgeS001G035082P06LogY ^ 2)) = q11EdgeS001G035082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P06LogY ^ 2) 3 q11EdgeS001G035082P06LogP3 q11EdgeS001G035082P06LogP4 q11EdgeS001G035082P06LogP3_exact hBridge19
theorem q11EdgeS001G035082P06LogP5_exact : (q11EdgeS001G035082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G035082P06LogP5 := by
  have hBridge1 : q11EdgeS001G035082P06LogP5 = N3.frac (906204156938869408117899825622772429223735739963451537432910939051710624874094190867516235259460560849) (2461461998392255506223069566112013312795442971040574049413295148534343547110221737092749740835863936969988342800103994140625) := rfl
  have hBridge2 : q11EdgeS001G035082P06LogP4 = N3.frac (3679432499383299939856404547029278115283148145703754193489252524779439929069331521) (516362278138491044999355765792018760237155948941029719332577564796143464339020601101258751437890625) := rfl
  have hBridge3 : q11EdgeS001G035082P06LogY = N3.frac (-15693600937) (2183329654615) := rfl
  have hInt4 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15693600937 : Int) * (-15693600937 : Int) * (4766928380721255190798225 : Int) = (246289110369807277969 : Int) * 2183329654615 * 2183329654615 := rfl
  have hBridge8 : (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogY) = N3.frac (246289110369807277969) (4766928380721255190798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P06LogY ^ 2) = (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogY) := pow_two q11EdgeS001G035082P06LogY
  have hBridge10 : (q11EdgeS001G035082P06LogY ^ 2) = N3.frac (246289110369807277969) (4766928380721255190798225) := hBridge9.trans hBridge8
  have hInt11 : (516362278138491044999355765792018760237155948941029719332577564796143464339020601101258751437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2461461998392255506223069566112013312795442971040574049413295148534343547110221737092749740835863936969988342800103994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3679432499383299939856404547029278115283148145703754193489252524779439929069331521 : Int) * (246289110369807277969 : Int) * (2461461998392255506223069566112013312795442971040574049413295148534343547110221737092749740835863936969988342800103994140625 : Int) = (906204156938869408117899825622772429223735739963451537432910939051710624874094190867516235259460560849 : Int) * 516362278138491044999355765792018760237155948941029719332577564796143464339020601101258751437890625 * 4766928380721255190798225 := rfl
  have hBridge15 : (q11EdgeS001G035082P06LogP4 * (q11EdgeS001G035082P06LogY ^ 2)) = N3.frac (906204156938869408117899825622772429223735739963451537432910939051710624874094190867516235259460560849) (2461461998392255506223069566112013312795442971040574049413295148534343547110221737092749740835863936969988342800103994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2461461998392255506223069566112013312795442971040574049413295148534343547110221737092749740835863936969988342800103994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2461461998392255506223069566112013312795442971040574049413295148534343547110221737092749740835863936969988342800103994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (906204156938869408117899825622772429223735739963451537432910939051710624874094190867516235259460560849 : Int) * 2461461998392255506223069566112013312795442971040574049413295148534343547110221737092749740835863936969988342800103994140625 = (906204156938869408117899825622772429223735739963451537432910939051710624874094190867516235259460560849 : Int) * 2461461998392255506223069566112013312795442971040574049413295148534343547110221737092749740835863936969988342800103994140625 := rfl
  have hBridge19 : (q11EdgeS001G035082P06LogP4 * (q11EdgeS001G035082P06LogY ^ 2)) = q11EdgeS001G035082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P06LogY ^ 2) 4 q11EdgeS001G035082P06LogP4 q11EdgeS001G035082P06LogP5 q11EdgeS001G035082P06LogP4_exact hBridge19
theorem q11EdgeS001G035082P06LogP6_exact : (q11EdgeS001G035082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G035082P06LogP6 := by
  have hBridge1 : q11EdgeS001G035082P06LogP6 = N3.frac (223188215625895363493340102470234503264629098541161333363747344492422958104501288642695537561834878276816784852878781635681) (11733613058202899388119003368749766893446661660937399045457935192142195460864726683175410739649142731000650604115128854192242106682768381816650390625) := rfl
  have hBridge2 : q11EdgeS001G035082P06LogP5 = N3.frac (906204156938869408117899825622772429223735739963451537432910939051710624874094190867516235259460560849) (2461461998392255506223069566112013312795442971040574049413295148534343547110221737092749740835863936969988342800103994140625) := rfl
  have hBridge3 : q11EdgeS001G035082P06LogY = N3.frac (-15693600937) (2183329654615) := rfl
  have hInt4 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15693600937 : Int) * (-15693600937 : Int) * (4766928380721255190798225 : Int) = (246289110369807277969 : Int) * 2183329654615 * 2183329654615 := rfl
  have hBridge8 : (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogY) = N3.frac (246289110369807277969) (4766928380721255190798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P06LogY ^ 2) = (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogY) := pow_two q11EdgeS001G035082P06LogY
  have hBridge10 : (q11EdgeS001G035082P06LogY ^ 2) = N3.frac (246289110369807277969) (4766928380721255190798225) := hBridge9.trans hBridge8
  have hInt11 : (2461461998392255506223069566112013312795442971040574049413295148534343547110221737092749740835863936969988342800103994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11733613058202899388119003368749766893446661660937399045457935192142195460864726683175410739649142731000650604115128854192242106682768381816650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (906204156938869408117899825622772429223735739963451537432910939051710624874094190867516235259460560849 : Int) * (246289110369807277969 : Int) * (11733613058202899388119003368749766893446661660937399045457935192142195460864726683175410739649142731000650604115128854192242106682768381816650390625 : Int) = (223188215625895363493340102470234503264629098541161333363747344492422958104501288642695537561834878276816784852878781635681 : Int) * 2461461998392255506223069566112013312795442971040574049413295148534343547110221737092749740835863936969988342800103994140625 * 4766928380721255190798225 := rfl
  have hBridge15 : (q11EdgeS001G035082P06LogP5 * (q11EdgeS001G035082P06LogY ^ 2)) = N3.frac (223188215625895363493340102470234503264629098541161333363747344492422958104501288642695537561834878276816784852878781635681) (11733613058202899388119003368749766893446661660937399045457935192142195460864726683175410739649142731000650604115128854192242106682768381816650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11733613058202899388119003368749766893446661660937399045457935192142195460864726683175410739649142731000650604115128854192242106682768381816650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11733613058202899388119003368749766893446661660937399045457935192142195460864726683175410739649142731000650604115128854192242106682768381816650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (223188215625895363493340102470234503264629098541161333363747344492422958104501288642695537561834878276816784852878781635681 : Int) * 11733613058202899388119003368749766893446661660937399045457935192142195460864726683175410739649142731000650604115128854192242106682768381816650390625 = (223188215625895363493340102470234503264629098541161333363747344492422958104501288642695537561834878276816784852878781635681 : Int) * 11733613058202899388119003368749766893446661660937399045457935192142195460864726683175410739649142731000650604115128854192242106682768381816650390625 := rfl
  have hBridge19 : (q11EdgeS001G035082P06LogP5 * (q11EdgeS001G035082P06LogY ^ 2)) = q11EdgeS001G035082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P06LogY ^ 2) 5 q11EdgeS001G035082P06LogP5 q11EdgeS001G035082P06LogP6 q11EdgeS001G035082P06LogP5_exact hBridge19
def q11EdgeS001G035082P06LogPositive : QI := ⟨((373158353629 : Rat) / 549755813888), ((186579176815 : Rat) / 274877906944)⟩
theorem q11EdgeS001G035082P06LogPositive_exact : logPos q11EdgeS001G035082P06LogArgument q11EdgeS001G035082P06LogK = q11EdgeS001G035082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G035082P06LogArgument q11EdgeS001G035082P06LogK q11EdgeS001G035082P06LogDown q11EdgeS001G035082P06LogUp q11EdgeS001G035082P06LogY q11EdgeS001G035082P06LogH0 q11EdgeS001G035082P06LogP6 q11EdgeS001G035082P06LogPositive
    q11EdgeS001G035082P06LogDown_exact q11EdgeS001G035082P06LogUp_exact q11EdgeS001G035082P06LogY_exact q11EdgeS001G035082P06LogH0_exact q11EdgeS001G035082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P06LogDown = N3.frac (1083818026839) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G035082P06LogUp = N3.frac (135477253355) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G035082P06LogY = N3.frac (-15693600937) (2183329654615) := rfl
  have hBridge7 : q11EdgeS001G035082P06LogH0 = N3.frac (243688934726338028946758349542163842106078890630650553185696242515066227460112004533085267406442105418594515277081529689830116) (243684737840833295116083887045089317966748854133016830891916219704900011163911951972182224342750529760028845937210295419921875) := rfl
  have hBridge8 : q11EdgeS001G035082P06LogP6 = N3.frac (223188215625895363493340102470234503264629098541161333363747344492422958104501288642695537561834878276816784852878781635681) (11733613058202899388119003368749766893446661660937399045457935192142195460864726683175410739649142731000650604115128854192242106682768381816650390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1083818026839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1083818026838 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G035082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2183329654615 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2183329654614 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-15693600937 : Int) * 1 < (0 : Int) * 2183329654615 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15693600936 rfl
  have hBridge16 : q11EdgeS001G035082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G035082P06LogY) = N3.frac (15693600937) (2183329654615) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-15693600937) (2183329654615))
  have hInt18 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (243684737840833295116083887045089317966748854133016830891916219704900011163911951972182224342750529760028845937210295419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (532044114504973379069591799433521533528167689748686652659229302363815798597613526251695083962099959520072059032526400275800143734033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-15693600937 : Int) * (243688934726338028946758349542163842106078890630650553185696242515066227460112004533085267406442105418594515277081529689830116 : Int) * (532044114504973379069591799433521533528167689748686652659229302363815798597613526251695083962099959520072059032526400275800143734033203125 : Int) = (-3824356894357790329657579957487475993483479731397098042394610886531822583885068884465375200070635385433507662175467508965711227828418692 : Int) * 2183329654615 * 243684737840833295116083887045089317966748854133016830891916219704900011163911951972182224342750529760028845937210295419921875 := rfl
  have hBridge22 : (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogH0) = N3.frac (-3824356894357790329657579957487475993483479731397098042394610886531822583885068884465375200070635385433507662175467508965711227828418692) (532044114504973379069591799433521533528167689748686652659229302363815798597613526251695083962099959520072059032526400275800143734033203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (532044114504973379069591799433521533528167689748686652659229302363815798597613526251695083962099959520072059032526400275800143734033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (532044114504973379069591799433521533528167689748686652659229302363815798597613526251695083962099959520072059032526400275800143734033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3824356894357790329657579957487475993483479731397098042394610886531822583885068884465375200070635385433507662175467508965711227828418692 : Int) * (532044114504973379069591799433521533528167689748686652659229302363815798597613526251695083962099959520072059032526400275800143734033203125 : Int) = (-7648713788715580659315159914974951986966959462794196084789221773063645167770137768930750400141270770867015324350935017931422455656837384 : Int) * 1 * 532044114504973379069591799433521533528167689748686652659229302363815798597613526251695083962099959520072059032526400275800143734033203125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogH0)) = N3.frac (-7648713788715580659315159914974951986966959462794196084789221773063645167770137768930750400141270770867015324350935017931422455656837384) (532044114504973379069591799433521533528167689748686652659229302363815798597613526251695083962099959520072059032526400275800143734033203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11733613058202899388119003368749766893446661660937399045457935192142195460864726683175410739649142731000650604115128854192242106682768381816650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25618345345752190213653458459610450035830661311099213695056104327570873277537604458413744061658924485156488336822975378919768653596148674443789743619486083984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15693600937 : Int) * (223188215625895363493340102470234503264629098541161333363747344492422958104501288642695537561834878276816784852878781635681 : Int) * (25618345345752190213653458459610450035830661311099213695056104327570873277537604458413744061658924485156488336822975378919768653596148674443789743619486083984375 : Int) = (3502626789873909517983037825386548215043512779823034834345474687357550724709113167360714146486130541164332840144465854625141734233097 : Int) * 2183329654615 * 11733613058202899388119003368749766893446661660937399045457935192142195460864726683175410739649142731000650604115128854192242106682768381816650390625 := rfl
  have hBridge32 : ((-q11EdgeS001G035082P06LogY) * q11EdgeS001G035082P06LogP6) = N3.frac (3502626789873909517983037825386548215043512779823034834345474687357550724709113167360714146486130541164332840144465854625141734233097) (25618345345752190213653458459610450035830661311099213695056104327570873277537604458413744061658924485156488336822975378919768653596148674443789743619486083984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2183329654615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-15693600937 : Int) * (-15693600937 : Int) * (4766928380721255190798225 : Int) = (246289110369807277969 : Int) * 2183329654615 * 2183329654615 := rfl
  have hBridge37 : (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogY) = N3.frac (246289110369807277969) (4766928380721255190798225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G035082P06LogY ^ 2) = (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogY) := pow_two q11EdgeS001G035082P06LogY
  have hBridge39 : (q11EdgeS001G035082P06LogY ^ 2) = N3.frac (246289110369807277969) (4766928380721255190798225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4766928380721255190798225 - (246289110369807277969 : Int) * 1) * (4766928380721255190798225 : Int) = (4766682091610885383520256 : Int) * 1 * 4766928380721255190798225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G035082P06LogY ^ 2)) = N3.frac (4766682091610885383520256) (4766928380721255190798225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25618345345752190213653458459610450035830661311099213695056104327570873277537604458413744061658924485156488336822975378919768653596148674443789743619486083984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4766928380721255190798225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25617021743008362721028718524786487265488974818425224216051190612067057753771007376986431001013439679547059673508367385748607216831934018925346842214400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4766682091610885383520256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3502626789873909517983037825386548215043512779823034834345474687357550724709113167360714146486130541164332840144465854625141734233097 : Int) * 4766928380721255190798225 * (25617021743008362721028718524786487265488974818425224216051190612067057753771007376986431001013439679547059673508367385748607216831934018925346842214400000000000 : Int) = (3502626789873909517983037825386548215043512779823034834345474687357550724709113167360714146486130541164332840144465854625141734233097 : Int) * 25618345345752190213653458459610450035830661311099213695056104327570873277537604458413744061658924485156488336822975378919768653596148674443789743619486083984375 * (4766682091610885383520256 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G035082P06LogY) * q11EdgeS001G035082P06LogP6) / ((1 : Rat) - (q11EdgeS001G035082P06LogY ^ 2))) = N3.frac (3502626789873909517983037825386548215043512779823034834345474687357550724709113167360714146486130541164332840144465854625141734233097) (25617021743008362721028718524786487265488974818425224216051190612067057753771007376986431001013439679547059673508367385748607216831934018925346842214400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25617021743008362721028718524786487265488974818425224216051190612067057753771007376986431001013439679547059673508367385748607216831934018925346842214400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12808510871504181360514359262393243632744487409212612108025595306033528876885503688493215500506719839773529836754183692874303608415967009462673421107200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3502626789873909517983037825386548215043512779823034834345474687357550724709113167360714146486130541164332840144465854625141734233097 : Int) * (12808510871504181360514359262393243632744487409212612108025595306033528876885503688493215500506719839773529836754183692874303608415967009462673421107200000000000 : Int) = (3502626789873909517983037825386548215043512779823034834345474687357550724709113167360714146486130541164332840144465854625141734233097 : Int) * 1 * 25617021743008362721028718524786487265488974818425224216051190612067057753771007376986431001013439679547059673508367385748607216831934018925346842214400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G035082P06LogY) * q11EdgeS001G035082P06LogP6) / ((1 : Rat) - (q11EdgeS001G035082P06LogY ^ 2)))) = N3.frac (3502626789873909517983037825386548215043512779823034834345474687357550724709113167360714146486130541164332840144465854625141734233097) (12808510871504181360514359262393243632744487409212612108025595306033528876885503688493215500506719839773529836754183692874303608415967009462673421107200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G035082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G035082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G035082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G035082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((135477253355 : Int) * 1099511627776 - (1083818026839 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G035082P06LogUp - q11EdgeS001G035082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1083818026839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1083818026839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1083818026839 : Int) = (1 : Int) * 1099511627776 * (1083818026839 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G035082P06LogUp - q11EdgeS001G035082P06LogDown) / q11EdgeS001G035082P06LogDown) = N3.frac (1) (1083818026839) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (532044114504973379069591799433521533528167689748686652659229302363815798597613526251695083962099959520072059032526400275800143734033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12808510871504181360514359262393243632744487409212612108025595306033528876885503688493215500506719839773529836754183692874303608415967009462673421107200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (84536171751927596979394771131795407976113616900803239912968929019821290587444324344055222303344350942505296922577612372970403815545382262453644579307520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7648713788715580659315159914974951986966959462794196084789221773063645167770137768930750400141270770867015324350935017931422455656837384 : Int) * 12808510871504181360514359262393243632744487409212612108025595306033528876885503688493215500506719839773529836754183692874303608415967009462673421107200000000000 - (3502626789873909517983037825386548215043512779823034834345474687357550724709113167360714146486130541164332840144465854625141734233097 : Int) * 532044114504973379069591799433521533528167689748686652659229302363815798597613526251695083962099959520072059032526400275800143734033203125) * (84536171751927596979394771131795407976113616900803239912968929019821290587444324344055222303344350942505296922577612372970403815545382262453644579307520000000000 : Int) = (-1215299568017593455922657786500914595291758148578523179444987890060476517491584287754175063189299016655283785192375267266116750849841989062132896758727501340117 : Int) * 532044114504973379069591799433521533528167689748686652659229302363815798597613526251695083962099959520072059032526400275800143734033203125 * 12808510871504181360514359262393243632744487409212612108025595306033528876885503688493215500506719839773529836754183692874303608415967009462673421107200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082P06LogY) * q11EdgeS001G035082P06LogP6) / ((1 : Rat) - (q11EdgeS001G035082P06LogY ^ 2))))) = N3.frac (-1215299568017593455922657786500914595291758148578523179444987890060476517491584287754175063189299016655283785192375267266116750849841989062132896758727501340117) (84536171751927596979394771131795407976113616900803239912968929019821290587444324344055222303344350942505296922577612372970403815545382262453644579307520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G035082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (84536171751927596979394771131795407976113616900803239912968929019821290587444324344055222303344350942505296922577612372970403815545382262453644579307520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4127742761324589696259510309169697655083672700234533198875435987295961454465054899612071401530485885864516451297734979148945498805926868283869364224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1215299568017593455922657786500914595291758148578523179444987890060476517491584287754175063189299016655283785192375267266116750849841989062132896758727501340117 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 84536171751927596979394771131795407976113616900803239912968929019821290587444324344055222303344350942505296922577612372970403815545382262453644579307520000000000) * (4127742761324589696259510309169697655083672700234533198875435987295961454465054899612071401530485885864516451297734979148945498805926868283869364224000000000000000000000 : Int) = (2801792457869253554838041952493015648197557703698157776453131907058217102942721465935734078649387178967454928425543903450469039586751965823175155745396281984041849706783 : Int) * 84536171751927596979394771131795407976113616900803239912968929019821290587444324344055222303344350942505296922577612372970403815545382262453644579307520000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082P06LogY) * q11EdgeS001G035082P06LogP6) / ((1 : Rat) - (q11EdgeS001G035082P06LogY ^ 2))))) + ((q11EdgeS001G035082P06LogK : Rat) * L2.lo)) = N3.frac (2801792457869253554838041952493015648197557703698157776453131907058217102942721465935734078649387178967454928425543903450469039586751965823175155745396281984041849706783) (4127742761324589696259510309169697655083672700234533198875435987295961454465054899612071401530485885864516451297734979148945498805926868283869364224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (532044114504973379069591799433521533528167689748686652659229302363815798597613526251695083962099959520072059032526400275800143734033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12808510871504181360514359262393243632744487409212612108025595306033528876885503688493215500506719839773529836754183692874303608415967009462673421107200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (422680858759637984896973855658977039880568084504016199564844645099106452937221621720276111516721754712526484612888061864852019077726911312268222896537600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7648713788715580659315159914974951986966959462794196084789221773063645167770137768930750400141270770867015324350935017931422455656837384 : Int) * 12808510871504181360514359262393243632744487409212612108025595306033528876885503688493215500506719839773529836754183692874303608415967009462673421107200000000000 + (3502626789873909517983037825386548215043512779823034834345474687357550724709113167360714146486130541164332840144465854625141734233097 : Int) * 532044114504973379069591799433521533528167689748686652659229302363815798597613526251695083962099959520072059032526400275800143734033203125) * (422680858759637984896973855658977039880568084504016199564844645099106452937221621720276111516721754712526484612888061864852019077726911312268222896537600000000000 : Int) = (-6076497840087967279613288701331204844780762556012119421712757257430539119137622371969545950348147252474949880154742668245968037403242495775918078534283047316183 : Int) * 532044114504973379069591799433521533528167689748686652659229302363815798597613526251695083962099959520072059032526400275800143734033203125 * 12808510871504181360514359262393243632744487409212612108025595306033528876885503688493215500506719839773529836754183692874303608415967009462673421107200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P06LogY) * q11EdgeS001G035082P06LogP6) / ((1 : Rat) - (q11EdgeS001G035082P06LogY ^ 2))))) = N3.frac (-6076497840087967279613288701331204844780762556012119421712757257430539119137622371969545950348147252474949880154742668245968037403242495775918078534283047316183) (422680858759637984896973855658977039880568084504016199564844645099106452937221621720276111516721754712526484612888061864852019077726911312268222896537600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (422680858759637984896973855658977039880568084504016199564844645099106452937221621720276111516721754712526484612888061864852019077726911312268222896537600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1083818026839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (422680858759637984896973855658977039880568084504016199564844645099106452937221621720276111516721754712526484612888061864852019077726911312268222896537600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6076497840087967279613288701331204844780762556012119421712757257430539119137622371969545950348147252474949880154742668245968037403242495775918078534283047316183 : Int) * 1083818026839 + (1 : Int) * 422680858759637984896973855658977039880568084504016199564844645099106452937221621720276111516721754712526484612888061864852019077726911312268222896537600000000000) * (422680858759637984896973855658977039880568084504016199564844645099106452937221621720276111516721754712526484612888061864852019077726911312268222896537600000000000 : Int) = (-6076497839697974819354619493018968866261421105325783810444578717548196499623171709783754332829509539377359534832650576664855326671949994857343669215883047316183 : Int) * 422680858759637984896973855658977039880568084504016199564844645099106452937221621720276111516721754712526484612888061864852019077726911312268222896537600000000000 * 1083818026839 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P06LogY) * q11EdgeS001G035082P06LogP6) / ((1 : Rat) - (q11EdgeS001G035082P06LogY ^ 2))))) + ((q11EdgeS001G035082P06LogUp - q11EdgeS001G035082P06LogDown) / q11EdgeS001G035082P06LogDown)) = N3.frac (-6076497839697974819354619493018968866261421105325783810444578717548196499623171709783754332829509539377359534832650576664855326671949994857343669215883047316183) (422680858759637984896973855658977039880568084504016199564844645099106452937221621720276111516721754712526484612888061864852019077726911312268222896537600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G035082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (422680858759637984896973855658977039880568084504016199564844645099106452937221621720276111516721754712526484612888061864852019077726911312268222896537600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4127742761324589696259510309169697655083672700234533198875435987295961454465054899612071401530485885864516451297734979148945498805926868283869364224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6076497839697974819354619493018968866261421105325783810444578717548196499623171709783754332829509539377359534832650576664855326671949994857343669215883047316183 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 422680858759637984896973855658977039880568084504016199564844645099106452937221621720276111516721754712526484612888061864852019077726911312268222896537600000000000) * (4127742761324589696259510309169697655083672700234533198875435987295961454465054899612071401530485885864516451297734979148945498805926868283869364224000000000000000000000 : Int) = (2801792457873062074961883263999316840532463401874191068705680040039254234655608129745169893454604045819206251693570734645569185213608880005969812324063092244751519852257 : Int) * 422680858759637984896973855658977039880568084504016199564844645099106452937221621720276111516721754712526484612888061864852019077726911312268222896537600000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P06LogY) * q11EdgeS001G035082P06LogP6) / ((1 : Rat) - (q11EdgeS001G035082P06LogY ^ 2))))) + ((q11EdgeS001G035082P06LogUp - q11EdgeS001G035082P06LogDown) / q11EdgeS001G035082P06LogDown)) + ((q11EdgeS001G035082P06LogK : Rat) * L2.hi)) = N3.frac (2801792457873062074961883263999316840532463401874191068705680040039254234655608129745169893454604045819206251693570734645569185213608880005969812324063092244751519852257) (4127742761324589696259510309169697655083672700234533198875435987295961454465054899612071401530485885864516451297734979148945498805926868283869364224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4127742761324589696259510309169697655083672700234533198875435987295961454465054899612071401530485885864516451297734979148945498805926868283869364224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (746316707258 : Int) * 4127742761324589696259510309169697655083672700234533198875435987295961454465054899612071401530485885864516451297734979148945498805926868283869364224000000000000000000000 ≤ (2801792457869253554838041952493015648197557703698157776453131907058217102942721465935734078649387178967454928425543903450469039586751965823175155745396281984041849706783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2530504001777894227138578727286017104427650433054732364945158635306364197695041882241896688121874648186659469007904894981325194637978135305398284660157026810924638404608 rfl
  have hInt115 : (2801792457869253554838041952493015648197557703698157776453131907058217102942721465935734078649387178967454928425543903450469039586751965823175155745396281984041849706783 : Int) * 1099511627776 < ((746316707258 : Int)+1) * 4127742761324589696259510309169697655083672700234533198875435987295961454465054899612071401530485885864516451297734979148945498805926868283869364224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1597238759546695469120931581883680550656022267179800833930277351989597256770013017370174713408611237677856982289830084167620304167948732978471079563842973189075361595391 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082P06LogY) * q11EdgeS001G035082P06LogP6) / ((1 : Rat) - (q11EdgeS001G035082P06LogY ^ 2))))) + ((q11EdgeS001G035082P06LogK : Rat) * L2.lo))) = N3.frac (746316707258) 1099511627776 := root129_rdn_cert (746316707258 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4127742761324589696259510309169697655083672700234533198875435987295961454465054899612071401530485885864516451297734979148945498805926868283869364224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((746316707260 : Int)-1) * 4127742761324589696259510309169697655083672700234533198875435987295961454465054899612071401530485885864516451297734979148945498805926868283869364224000000000000000000000 < (2801792457873062074961883263999316840532463401874191068705680040039254234655608129745169893454604045819206251693570734645569185213608880005969812324063092244751519852257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2590273401235718051086970883198137794332097088187726543839570678344529544144828787306702935451142685112308120677906469352473311596944934586380466134785385405073097490431 rfl
  have hInt119 : (2801792457873062074961883263999316840532463401874191068705680040039254234655608129745169893454604045819206251693570734645569185213608880005969812324063092244751519852257 : Int) * 1099511627776 ≤ (746316707260 : Int) * 4127742761324589696259510309169697655083672700234533198875435987295961454465054899612071401530485885864516451297734979148945498805926868283869364224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1537469360088871645172539425971559860751575612046806655035865308951431910320226112305368466079343200752208330619828509796472187208981933697488898089214614594926902509568 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P06LogY) * q11EdgeS001G035082P06LogP6) / ((1 : Rat) - (q11EdgeS001G035082P06LogY ^ 2))))) + ((q11EdgeS001G035082P06LogUp - q11EdgeS001G035082P06LogDown) / q11EdgeS001G035082P06LogDown)) + ((q11EdgeS001G035082P06LogK : Rat) * L2.hi))) = N3.frac (746316707260) 1099511627776 := root129_rup_cert (746316707260 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G035082P06LogPositive.lo = N3.frac (373158353629) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G035082P06LogPositive.hi = N3.frac (186579176815) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (746316707258 : Int) * 549755813888 = (373158353629 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082P06LogY) * q11EdgeS001G035082P06LogP6) / ((1 : Rat) - (q11EdgeS001G035082P06LogY ^ 2))))) + ((q11EdgeS001G035082P06LogK : Rat) * L2.lo))) = q11EdgeS001G035082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (746316707260 : Int) * 274877906944 = (186579176815 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G035082P06LogY * q11EdgeS001G035082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P06LogY) * q11EdgeS001G035082P06LogP6) / ((1 : Rat) - (q11EdgeS001G035082P06LogY ^ 2))))) + ((q11EdgeS001G035082P06LogUp - q11EdgeS001G035082P06LogDown) / q11EdgeS001G035082P06LogDown)) + ((q11EdgeS001G035082P06LogK : Rat) * L2.hi))) = q11EdgeS001G035082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G035082P06LogValue : QI := ⟨((373158353629 : Rat) / 549755813888), ((186579176815 : Rat) / 274877906944)⟩
theorem q11EdgeS001G035082P06LogValue_exact : logI q11EdgeS001G035082P06LogArgument = q11EdgeS001G035082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G035082P06LogArgument q11EdgeS001G035082P06LogK q11EdgeS001G035082P06LogPositive q11EdgeS001G035082P06LogValue q11EdgeS001G035082P06LogK_exact q11EdgeS001G035082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P06LogArgument = N3.frac (49618179474476684031982755665188138080486241) (25168323431725661139517896296541306025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25168323431725661139517896296541306025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25168323431725661139517896296541306024999999 rfl
  have hInt7 : (0 : Int) * 25168323431725661139517896296541306025000000 < (49618179474476684031982755665188138080486241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49618179474476684031982755665188138080486240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G035082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082P06LogPositive.lo = N3.frac (373158353629) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G035082P06LogPositive.hi = N3.frac (186579176815) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G035082P06LogValue.lo = N3.frac (373158353629) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G035082P06LogValue.hi = N3.frac (186579176815) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (373158353629 : Int) * 549755813888 = (373158353629 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G035082P06LogPositive.lo = q11EdgeS001G035082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (186579176815 : Int) * 274877906944 = (186579176815 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G035082P06LogPositive.hi = q11EdgeS001G035082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G035082P06AtanMagnitude : Rat := ((7012671917995587841329 : Rat) / 663786144050000000000)
def q11EdgeS001G035082P06AtanReduced : Rat := ((663786144050000000000 : Rat) / 7012671917995587841329)
def q11EdgeS001G035082P06AtanRatio : Rat := ((663786144050000000000 : Rat) / 7012671917995587841329)
def q11EdgeS001G035082P06AtanDown : Rat := ((104074537105 : Rat) / 1099511627776)
def q11EdgeS001G035082P06AtanUp : Rat := ((52037268553 : Rat) / 549755813888)
def q11EdgeS001G035082P06AtanIndex : Nat := 0
theorem q11EdgeS001G035082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G035082P06AtanArgument = q11EdgeS001G035082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G035082P06AtanArgument = N3.frac (7012671917995587841329) (663786144050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt5 : (0 : Int) * 663786144050000000000 ≤ (7012671917995587841329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7012671917995587841329 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G035082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G035082P06AtanMagnitude = N3.frac (7012671917995587841329) (663786144050000000000) := rfl
  have hInt8 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7012671917995587841329 : Int) * 663786144050000000000 = (7012671917995587841329 : Int) * 663786144050000000000 := rfl
  have hBridge11 : q11EdgeS001G035082P06AtanArgument = q11EdgeS001G035082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G035082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G035082P06AtanMagnitude = q11EdgeS001G035082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G035082P06AtanMagnitude = N3.frac (7012671917995587841329) (663786144050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt5 : (1 : Int) * 663786144050000000000 < (7012671917995587841329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6348885773945587841328 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G035082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7012671917995587841329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7012671917995587841329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 663786144050000000000 * (7012671917995587841329 : Int) = (663786144050000000000 : Int) * 1 * (7012671917995587841329 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G035082P06AtanMagnitude) = N3.frac (663786144050000000000) (7012671917995587841329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G035082P06AtanReduced = N3.frac (663786144050000000000) (7012671917995587841329) := rfl
  have hInt14 : (7012671917995587841329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7012671917995587841329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (663786144050000000000 : Int) * 7012671917995587841329 = (663786144050000000000 : Int) * 7012671917995587841329 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G035082P06AtanMagnitude) = q11EdgeS001G035082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G035082P06AtanIndex_exact : atIdx q11EdgeS001G035082P06AtanReduced = q11EdgeS001G035082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G035082P06AtanReduced = N3.frac (663786144050000000000) (7012671917995587841329) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7012671917995587841329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7012671917995587841328 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (663786144050000000000 : Int) * 8 < (1 : Int) * 7012671917995587841329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1702382765595587841328 rfl
  have hBridge13 : q11EdgeS001G035082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G035082P06AtanIndex]
theorem q11EdgeS001G035082P06AtanRatio_exact : (q11EdgeS001G035082P06AtanReduced - (q11EdgeS001G035082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G035082P06AtanReduced * ((q11EdgeS001G035082P06AtanIndex : Rat) / 4)) = q11EdgeS001G035082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G035082P06AtanReduced = N3.frac (663786144050000000000) (7012671917995587841329) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G035082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G035082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G035082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G035082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7012671917995587841329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7012671917995587841329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((663786144050000000000 : Int) * 1 - (0 : Int) * 7012671917995587841329) * (7012671917995587841329 : Int) = (663786144050000000000 : Int) * 7012671917995587841329 * 1 := rfl
  have hBridge16 : (q11EdgeS001G035082P06AtanReduced - ((q11EdgeS001G035082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (663786144050000000000) (7012671917995587841329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7012671917995587841329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (663786144050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7012671917995587841329 * 1 := rfl
  have hBridge22 : (q11EdgeS001G035082P06AtanReduced * ((q11EdgeS001G035082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G035082P06AtanReduced * ((q11EdgeS001G035082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7012671917995587841329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7012671917995587841329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (663786144050000000000 : Int) * 1 * (7012671917995587841329 : Int) = (663786144050000000000 : Int) * 7012671917995587841329 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082P06AtanReduced - ((q11EdgeS001G035082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082P06AtanReduced * ((q11EdgeS001G035082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (663786144050000000000) (7012671917995587841329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G035082P06AtanRatio = N3.frac (663786144050000000000) (7012671917995587841329) := rfl
  have hInt35 : (7012671917995587841329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7012671917995587841329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (663786144050000000000 : Int) * 7012671917995587841329 = (663786144050000000000 : Int) * 7012671917995587841329 := rfl
  have hBridge38 : ((q11EdgeS001G035082P06AtanReduced - ((q11EdgeS001G035082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082P06AtanReduced * ((q11EdgeS001G035082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G035082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G035082P06AtanDown_exact : rdn q11EdgeS001G035082P06AtanRatio = q11EdgeS001G035082P06AtanDown := by
  have hBridge1 : q11EdgeS001G035082P06AtanRatio = N3.frac (663786144050000000000) (7012671917995587841329) := rfl
  have hInt2 : 0 < (7012671917995587841329 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (104074537105 : Int) * 7012671917995587841329 ≤ (663786144050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4946593114118136987455 rfl
  have hInt4 : (663786144050000000000 : Int) * 1099511627776 < ((104074537105 : Int)+1) * 7012671917995587841329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2066078803877450853873 rfl
  have hBridge5 : (rdn q11EdgeS001G035082P06AtanRatio) = N3.frac (104074537105) 1099511627776 := root129_rdn_cert (104074537105 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082P06AtanDown = N3.frac (104074537105) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104074537105 : Int) * 1099511627776 = (104074537105 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G035082P06AtanRatio) = q11EdgeS001G035082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G035082P06AtanUp_exact : rup q11EdgeS001G035082P06AtanRatio = q11EdgeS001G035082P06AtanUp := by
  have hBridge1 : q11EdgeS001G035082P06AtanRatio = N3.frac (663786144050000000000) (7012671917995587841329) := rfl
  have hInt2 : 0 < (7012671917995587841329 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((104074537106 : Int)-1) * 7012671917995587841329 < (663786144050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4946593114118136987454 rfl
  have hInt4 : (663786144050000000000 : Int) * 1099511627776 ≤ (104074537106 : Int) * 7012671917995587841329 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2066078803877450853874 rfl
  have hBridge5 : (rup q11EdgeS001G035082P06AtanRatio) = N3.frac (104074537106) 1099511627776 := root129_rup_cert (104074537106 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082P06AtanUp = N3.frac (52037268553) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104074537106 : Int) * 549755813888 = (52037268553 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G035082P06AtanRatio) = q11EdgeS001G035082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G035082P06AtanH0 : Rat := ((23171211762028889416756632436038996954722444343649919459376657266445065935398260533807416645462212725820598666019272670309 : Rat) / (9 * 2 ^ 400))
def q11EdgeS001G035082P06AtanH1 : Rat := ((6373732321997527156673523757669536717961583298349541293432022516721816964992451431960552617485883 : Rat) / (9 * 2 ^ 320))
def q11EdgeS001G035082P06AtanH2 : Rat := ((15800561537885945569442679385897625067117370397477504415829245375464519609 : Rat) / (45 * 2 ^ 240))
def q11EdgeS001G035082P06AtanH3 : Rat := ((13062525230154941249609241265504961416215115222109 : Rat) / (63 * 2 ^ 160))
def q11EdgeS001G035082P06AtanH4 : Rat := ((1200063675663485520521701 : Rat) / (9 * 2 ^ 80))
def q11EdgeS001G035082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082P06AtanP1 : Rat := ((10831509273620021781025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G035082P06AtanP2 : Rat := ((117321593144516531870652952898595413050050625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G035082P06AtanP3 : Rat := ((1270769924140705987192931066188966863912751122027133540978914390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G035082P06AtanP4 : Rat := ((13764356217967468488685576752355813316709228235345944257609267165981093088071315062890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G035082P06AtanP5 : Rat := ((149088752020324044804459843092360612894617878212961489671768288334671909162917306416946676819772980197275390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G035082P06AtanP6 : Rat := ((1614856200100575649322810143468322063805234390433758601658058868470363428305131480565569339529336124565884489007471509172715087890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G035082P06AtanH6_exact : hsum (-q11EdgeS001G035082P06AtanDown ^ 2) 6 0 = q11EdgeS001G035082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G035082P06AtanDown = N3.frac (104074537105) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104074537105 : Int) * (104074537105 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10831509273620021781025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanDown) = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P06AtanDown ^ 2) = (q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanDown) := pow_two q11EdgeS001G035082P06AtanDown
  have hBridge8 : (q11EdgeS001G035082P06AtanDown ^ 2) = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P06AtanDown ^ 2)) = N3.frac (-10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G035082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G035082P06AtanH5_exact : hsum (-q11EdgeS001G035082P06AtanDown ^ 2) 5 1 = q11EdgeS001G035082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G035082P06AtanDown = N3.frac (104074537105) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104074537105 : Int) * (104074537105 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10831509273620021781025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanDown) = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P06AtanDown ^ 2) = (q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanDown) := pow_two q11EdgeS001G035082P06AtanDown
  have hBridge8 : (q11EdgeS001G035082P06AtanDown ^ 2) = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P06AtanDown ^ 2)) = N3.frac (-10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10831509273620021781025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P06AtanDown ^ 2)) * q11EdgeS001G035082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082P06AtanDown ^ 2)) * q11EdgeS001G035082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082P06AtanDown ^ 2)) * q11EdgeS001G035082P06AtanH6)) = q11EdgeS001G035082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P06AtanDown ^ 2) 5 0 q11EdgeS001G035082P06AtanH6 q11EdgeS001G035082P06AtanH5 q11EdgeS001G035082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_938ec1b73eae719b : q11EdgeS001G035082P06AtanH4 = N3.frac (1200063675663485520521701) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G035082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P06AtanH4_exact : hsum (-q11EdgeS001G035082P06AtanDown ^ 2) 4 2 = q11EdgeS001G035082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G035082P06AtanDown = N3.frac (104074537105) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104074537105 : Int) * (104074537105 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10831509273620021781025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanDown) = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P06AtanDown ^ 2) = (q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanDown) := pow_two q11EdgeS001G035082P06AtanDown
  have hBridge8 : (q11EdgeS001G035082P06AtanDown ^ 2) = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P06AtanDown ^ 2)) = N3.frac (-10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P06AtanH4 = N3.frac (1200063675663485520521701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_938ec1b73eae719b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-10831509273620021781025 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-984682661238183798275 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P06AtanDown ^ 2)) * q11EdgeS001G035082P06AtanH5) = N3.frac (-984682661238183798275) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-984682661238183798275 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1200063675663485520521701 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082P06AtanDown ^ 2)) * q11EdgeS001G035082P06AtanH5)) = N3.frac (1200063675663485520521701) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1200063675663485520521701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1200063675663485520521701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082P06AtanDown ^ 2)) * q11EdgeS001G035082P06AtanH5)) = q11EdgeS001G035082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P06AtanDown ^ 2) 4 1 q11EdgeS001G035082P06AtanH5 q11EdgeS001G035082P06AtanH4 q11EdgeS001G035082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c63800d18c762458 : q11EdgeS001G035082P06AtanH3 = N3.frac (13062525230154941249609241265504961416215115222109) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G035082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P06AtanH3_exact : hsum (-q11EdgeS001G035082P06AtanDown ^ 2) 3 3 = q11EdgeS001G035082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G035082P06AtanDown = N3.frac (104074537105) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104074537105 : Int) * (104074537105 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10831509273620021781025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanDown) = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P06AtanDown ^ 2) = (q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanDown) := pow_two q11EdgeS001G035082P06AtanDown
  have hBridge8 : (q11EdgeS001G035082P06AtanDown ^ 2) = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P06AtanDown ^ 2)) = N3.frac (-10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P06AtanH3 = N3.frac (13062525230154941249609241265504961416215115222109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c63800d18c762458
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P06AtanH4 = N3.frac (1200063675663485520521701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_938ec1b73eae719b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-10831509273620021781025 : Int) * (1200063675663485520521701 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-12998500831883573460560318420226537241182523525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P06AtanDown ^ 2)) * q11EdgeS001G035082P06AtanH4) = N3.frac (-12998500831883573460560318420226537241182523525) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-12998500831883573460560318420226537241182523525 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13062525230154941249609241265504961416215115222109 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082P06AtanDown ^ 2)) * q11EdgeS001G035082P06AtanH4)) = N3.frac (13062525230154941249609241265504961416215115222109) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13062525230154941249609241265504961416215115222109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13062525230154941249609241265504961416215115222109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082P06AtanDown ^ 2)) * q11EdgeS001G035082P06AtanH4)) = q11EdgeS001G035082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P06AtanDown ^ 2) 3 2 q11EdgeS001G035082P06AtanH4 q11EdgeS001G035082P06AtanH3 q11EdgeS001G035082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_877adbdbfd178d2a : q11EdgeS001G035082P06AtanH2 = N3.frac (15800561537885945569442679385897625067117370397477504415829245375464519609) (((45 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G035082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P06AtanH2_exact : hsum (-q11EdgeS001G035082P06AtanDown ^ 2) 2 4 = q11EdgeS001G035082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G035082P06AtanDown = N3.frac (104074537105) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104074537105 : Int) * (104074537105 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10831509273620021781025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanDown) = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P06AtanDown ^ 2) = (q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanDown) := pow_two q11EdgeS001G035082P06AtanDown
  have hBridge8 : (q11EdgeS001G035082P06AtanDown ^ 2) = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P06AtanDown ^ 2)) = N3.frac (-10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P06AtanH2 = N3.frac (15800561537885945569442679385897625067117370397477504415829245375464519609) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_877adbdbfd178d2a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P06AtanH3 = N3.frac (13062525230154941249609241265504961416215115222109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c63800d18c762458
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-10831509273620021781025 : Int) * (13062525230154941249609241265504961416215115222109 : Int) * (((9 * 2 ^ 240 : Nat) : Int) : Int) = (-20212409023902679361399624157728315065996934880613241453042087233811675 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P06AtanDown ^ 2)) * q11EdgeS001G035082P06AtanH3) = N3.frac (-20212409023902679361399624157728315065996934880613241453042087233811675) (((9 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 240 : Nat) : Int) + (-20212409023902679361399624157728315065996934880613241453042087233811675 : Int) * 5) * (((45 * 2 ^ 240 : Nat) : Int) : Int) = (15800561537885945569442679385897625067117370397477504415829245375464519609 : Int) * 5 * ((9 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082P06AtanDown ^ 2)) * q11EdgeS001G035082P06AtanH3)) = N3.frac (15800561537885945569442679385897625067117370397477504415829245375464519609) (((45 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (15800561537885945569442679385897625067117370397477504415829245375464519609 : Int) * ((45 * 2 ^ 240 : Nat) : Int) = (15800561537885945569442679385897625067117370397477504415829245375464519609 : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082P06AtanDown ^ 2)) * q11EdgeS001G035082P06AtanH3)) = q11EdgeS001G035082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P06AtanDown ^ 2) 2 3 q11EdgeS001G035082P06AtanH3 q11EdgeS001G035082P06AtanH2 q11EdgeS001G035082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d392e92fe98ad617 : q11EdgeS001G035082P06AtanH1 = N3.frac (6373732321997527156673523757669536717961583298349541293432022516721816964992451431960552617485883) (((9 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G035082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P06AtanH1_exact : hsum (-q11EdgeS001G035082P06AtanDown ^ 2) 1 5 = q11EdgeS001G035082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G035082P06AtanDown = N3.frac (104074537105) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104074537105 : Int) * (104074537105 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10831509273620021781025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanDown) = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P06AtanDown ^ 2) = (q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanDown) := pow_two q11EdgeS001G035082P06AtanDown
  have hBridge8 : (q11EdgeS001G035082P06AtanDown ^ 2) = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P06AtanDown ^ 2)) = N3.frac (-10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P06AtanH1 = N3.frac (6373732321997527156673523757669536717961583298349541293432022516721816964992451431960552617485883) (((9 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d392e92fe98ad617
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P06AtanH2 = N3.frac (15800561537885945569442679385897625067117370397477504415829245375464519609) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_877adbdbfd178d2a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-10831509273620021781025 : Int) * (15800561537885945569442679385897625067117370397477504415829245375464519609 : Int) * (((9 * 2 ^ 320 : Nat) : Int) : Int) = (-34228785765203090511541360839119625846530268720417016409102306744842212349470218108333643323845 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P06AtanDown ^ 2)) * q11EdgeS001G035082P06AtanH2) = N3.frac (-34228785765203090511541360839119625846530268720417016409102306744842212349470218108333643323845) (((9 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 320 : Nat) : Int) + (-34228785765203090511541360839119625846530268720417016409102306744842212349470218108333643323845 : Int) * 3) * (((9 * 2 ^ 320 : Nat) : Int) : Int) = (6373732321997527156673523757669536717961583298349541293432022516721816964992451431960552617485883 : Int) * 3 * ((9 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082P06AtanDown ^ 2)) * q11EdgeS001G035082P06AtanH2)) = N3.frac (6373732321997527156673523757669536717961583298349541293432022516721816964992451431960552617485883) (((9 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (6373732321997527156673523757669536717961583298349541293432022516721816964992451431960552617485883 : Int) * ((9 * 2 ^ 320 : Nat) : Int) = (6373732321997527156673523757669536717961583298349541293432022516721816964992451431960552617485883 : Int) * ((9 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082P06AtanDown ^ 2)) * q11EdgeS001G035082P06AtanH2)) = q11EdgeS001G035082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P06AtanDown ^ 2) 1 4 q11EdgeS001G035082P06AtanH2 q11EdgeS001G035082P06AtanH1 q11EdgeS001G035082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cd801601f6c2f0c3 : q11EdgeS001G035082P06AtanH0 = N3.frac (23171211762028889416756632436038996954722444343649919459376657266445065935398260533807416645462212725820598666019272670309) (((9 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G035082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P06AtanH0_exact : hsum (-q11EdgeS001G035082P06AtanDown ^ 2) 0 6 = q11EdgeS001G035082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G035082P06AtanDown = N3.frac (104074537105) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104074537105 : Int) * (104074537105 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10831509273620021781025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanDown) = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P06AtanDown ^ 2) = (q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanDown) := pow_two q11EdgeS001G035082P06AtanDown
  have hBridge8 : (q11EdgeS001G035082P06AtanDown ^ 2) = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P06AtanDown ^ 2)) = N3.frac (-10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P06AtanH0 = N3.frac (23171211762028889416756632436038996954722444343649919459376657266445065935398260533807416645462212725820598666019272670309) (((9 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cd801601f6c2f0c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P06AtanH1 = N3.frac (6373732321997527156673523757669536717961583298349541293432022516721816964992451431960552617485883) (((9 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d392e92fe98ad617
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-10831509273620021781025 : Int) * (6373732321997527156673523757669536717961583298349541293432022516721816964992451431960552617485883 : Int) * (((9 * 2 ^ 400 : Nat) : Int) : Int) = (-69037140753287890146640111988109914244907791813092156099276942420762662753310217859391534059027757102529881735454770075 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P06AtanDown ^ 2)) * q11EdgeS001G035082P06AtanH1) = N3.frac (-69037140753287890146640111988109914244907791813092156099276942420762662753310217859391534059027757102529881735454770075) (((9 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 400 : Nat) : Int) + (-69037140753287890146640111988109914244907791813092156099276942420762662753310217859391534059027757102529881735454770075 : Int) * 1) * (((9 * 2 ^ 400 : Nat) : Int) : Int) = (23171211762028889416756632436038996954722444343649919459376657266445065935398260533807416645462212725820598666019272670309 : Int) * 1 * ((9 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082P06AtanDown ^ 2)) * q11EdgeS001G035082P06AtanH1)) = N3.frac (23171211762028889416756632436038996954722444343649919459376657266445065935398260533807416645462212725820598666019272670309) (((9 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (23171211762028889416756632436038996954722444343649919459376657266445065935398260533807416645462212725820598666019272670309 : Int) * ((9 * 2 ^ 400 : Nat) : Int) = (23171211762028889416756632436038996954722444343649919459376657266445065935398260533807416645462212725820598666019272670309 : Int) * ((9 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082P06AtanDown ^ 2)) * q11EdgeS001G035082P06AtanH1)) = q11EdgeS001G035082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P06AtanDown ^ 2) 0 5 q11EdgeS001G035082P06AtanH1 q11EdgeS001G035082P06AtanH0 q11EdgeS001G035082P06AtanH1_exact hBridge33
theorem q11EdgeS001G035082P06AtanP0_exact : (q11EdgeS001G035082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G035082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G035082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c9087ff5f634d6e5 : q11EdgeS001G035082P06AtanP1 = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G035082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P06AtanP1_exact : (q11EdgeS001G035082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G035082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G035082P06AtanP1 = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c9087ff5f634d6e5
  have hBridge2 : q11EdgeS001G035082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082P06AtanDown = N3.frac (104074537105) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104074537105 : Int) * (104074537105 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10831509273620021781025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanDown) = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P06AtanDown ^ 2) = (q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanDown) := pow_two q11EdgeS001G035082P06AtanDown
  have hBridge10 : (q11EdgeS001G035082P06AtanDown ^ 2) = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10831509273620021781025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10831509273620021781025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P06AtanP0 * (q11EdgeS001G035082P06AtanDown ^ 2)) = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10831509273620021781025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10831509273620021781025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P06AtanP0 * (q11EdgeS001G035082P06AtanDown ^ 2)) = q11EdgeS001G035082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P06AtanDown ^ 2) 0 q11EdgeS001G035082P06AtanP0 q11EdgeS001G035082P06AtanP1 q11EdgeS001G035082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_83debab11325a693 : q11EdgeS001G035082P06AtanP2 = N3.frac (117321593144516531870652952898595413050050625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G035082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P06AtanP2_exact : (q11EdgeS001G035082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G035082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G035082P06AtanP2 = N3.frac (117321593144516531870652952898595413050050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_83debab11325a693
  have hBridge2 : q11EdgeS001G035082P06AtanP1 = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c9087ff5f634d6e5
  have hBridge3 : q11EdgeS001G035082P06AtanDown = N3.frac (104074537105) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104074537105 : Int) * (104074537105 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10831509273620021781025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanDown) = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P06AtanDown ^ 2) = (q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanDown) := pow_two q11EdgeS001G035082P06AtanDown
  have hBridge10 : (q11EdgeS001G035082P06AtanDown ^ 2) = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10831509273620021781025 : Int) * (10831509273620021781025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (117321593144516531870652952898595413050050625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P06AtanP1 * (q11EdgeS001G035082P06AtanDown ^ 2)) = N3.frac (117321593144516531870652952898595413050050625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (117321593144516531870652952898595413050050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (117321593144516531870652952898595413050050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P06AtanP1 * (q11EdgeS001G035082P06AtanDown ^ 2)) = q11EdgeS001G035082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P06AtanDown ^ 2) 1 q11EdgeS001G035082P06AtanP1 q11EdgeS001G035082P06AtanP2 q11EdgeS001G035082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5101c4714a935577 : q11EdgeS001G035082P06AtanP3 = N3.frac (1270769924140705987192931066188966863912751122027133540978914390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G035082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P06AtanP3_exact : (q11EdgeS001G035082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G035082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G035082P06AtanP3 = N3.frac (1270769924140705987192931066188966863912751122027133540978914390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5101c4714a935577
  have hBridge2 : q11EdgeS001G035082P06AtanP2 = N3.frac (117321593144516531870652952898595413050050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_83debab11325a693
  have hBridge3 : q11EdgeS001G035082P06AtanDown = N3.frac (104074537105) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104074537105 : Int) * (104074537105 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10831509273620021781025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanDown) = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P06AtanDown ^ 2) = (q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanDown) := pow_two q11EdgeS001G035082P06AtanDown
  have hBridge10 : (q11EdgeS001G035082P06AtanDown ^ 2) = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (117321593144516531870652952898595413050050625 : Int) * (10831509273620021781025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1270769924140705987192931066188966863912751122027133540978914390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P06AtanP2 * (q11EdgeS001G035082P06AtanDown ^ 2)) = N3.frac (1270769924140705987192931066188966863912751122027133540978914390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1270769924140705987192931066188966863912751122027133540978914390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1270769924140705987192931066188966863912751122027133540978914390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P06AtanP2 * (q11EdgeS001G035082P06AtanDown ^ 2)) = q11EdgeS001G035082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P06AtanDown ^ 2) 2 q11EdgeS001G035082P06AtanP2 q11EdgeS001G035082P06AtanP3 q11EdgeS001G035082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b2edf2aab627806e : q11EdgeS001G035082P06AtanP4 = N3.frac (13764356217967468488685576752355813316709228235345944257609267165981093088071315062890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G035082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P06AtanP4_exact : (q11EdgeS001G035082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G035082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G035082P06AtanP4 = N3.frac (13764356217967468488685576752355813316709228235345944257609267165981093088071315062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b2edf2aab627806e
  have hBridge2 : q11EdgeS001G035082P06AtanP3 = N3.frac (1270769924140705987192931066188966863912751122027133540978914390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5101c4714a935577
  have hBridge3 : q11EdgeS001G035082P06AtanDown = N3.frac (104074537105) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104074537105 : Int) * (104074537105 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10831509273620021781025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanDown) = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P06AtanDown ^ 2) = (q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanDown) := pow_two q11EdgeS001G035082P06AtanDown
  have hBridge10 : (q11EdgeS001G035082P06AtanDown ^ 2) = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1270769924140705987192931066188966863912751122027133540978914390625 : Int) * (10831509273620021781025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (13764356217967468488685576752355813316709228235345944257609267165981093088071315062890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P06AtanP3 * (q11EdgeS001G035082P06AtanDown ^ 2)) = N3.frac (13764356217967468488685576752355813316709228235345944257609267165981093088071315062890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13764356217967468488685576752355813316709228235345944257609267165981093088071315062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (13764356217967468488685576752355813316709228235345944257609267165981093088071315062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P06AtanP3 * (q11EdgeS001G035082P06AtanDown ^ 2)) = q11EdgeS001G035082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P06AtanDown ^ 2) 3 q11EdgeS001G035082P06AtanP3 q11EdgeS001G035082P06AtanP4 q11EdgeS001G035082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7fa5311720c5e884 : q11EdgeS001G035082P06AtanP5 = N3.frac (149088752020324044804459843092360612894617878212961489671768288334671909162917306416946676819772980197275390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G035082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P06AtanP5_exact : (q11EdgeS001G035082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G035082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G035082P06AtanP5 = N3.frac (149088752020324044804459843092360612894617878212961489671768288334671909162917306416946676819772980197275390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7fa5311720c5e884
  have hBridge2 : q11EdgeS001G035082P06AtanP4 = N3.frac (13764356217967468488685576752355813316709228235345944257609267165981093088071315062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b2edf2aab627806e
  have hBridge3 : q11EdgeS001G035082P06AtanDown = N3.frac (104074537105) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104074537105 : Int) * (104074537105 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10831509273620021781025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanDown) = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P06AtanDown ^ 2) = (q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanDown) := pow_two q11EdgeS001G035082P06AtanDown
  have hBridge10 : (q11EdgeS001G035082P06AtanDown ^ 2) = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13764356217967468488685576752355813316709228235345944257609267165981093088071315062890625 : Int) * (10831509273620021781025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (149088752020324044804459843092360612894617878212961489671768288334671909162917306416946676819772980197275390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P06AtanP4 * (q11EdgeS001G035082P06AtanDown ^ 2)) = N3.frac (149088752020324044804459843092360612894617878212961489671768288334671909162917306416946676819772980197275390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (149088752020324044804459843092360612894617878212961489671768288334671909162917306416946676819772980197275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (149088752020324044804459843092360612894617878212961489671768288334671909162917306416946676819772980197275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P06AtanP4 * (q11EdgeS001G035082P06AtanDown ^ 2)) = q11EdgeS001G035082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P06AtanDown ^ 2) 4 q11EdgeS001G035082P06AtanP4 q11EdgeS001G035082P06AtanP5 q11EdgeS001G035082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_abf2973480a47996 : q11EdgeS001G035082P06AtanP6 = N3.frac (1614856200100575649322810143468322063805234390433758601658058868470363428305131480565569339529336124565884489007471509172715087890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G035082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P06AtanP6_exact : (q11EdgeS001G035082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G035082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G035082P06AtanP6 = N3.frac (1614856200100575649322810143468322063805234390433758601658058868470363428305131480565569339529336124565884489007471509172715087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_abf2973480a47996
  have hBridge2 : q11EdgeS001G035082P06AtanP5 = N3.frac (149088752020324044804459843092360612894617878212961489671768288334671909162917306416946676819772980197275390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7fa5311720c5e884
  have hBridge3 : q11EdgeS001G035082P06AtanDown = N3.frac (104074537105) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104074537105 : Int) * (104074537105 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10831509273620021781025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanDown) = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P06AtanDown ^ 2) = (q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanDown) := pow_two q11EdgeS001G035082P06AtanDown
  have hBridge10 : (q11EdgeS001G035082P06AtanDown ^ 2) = N3.frac (10831509273620021781025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (149088752020324044804459843092360612894617878212961489671768288334671909162917306416946676819772980197275390625 : Int) * (10831509273620021781025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1614856200100575649322810143468322063805234390433758601658058868470363428305131480565569339529336124565884489007471509172715087890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P06AtanP5 * (q11EdgeS001G035082P06AtanDown ^ 2)) = N3.frac (1614856200100575649322810143468322063805234390433758601658058868470363428305131480565569339529336124565884489007471509172715087890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1614856200100575649322810143468322063805234390433758601658058868470363428305131480565569339529336124565884489007471509172715087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1614856200100575649322810143468322063805234390433758601658058868470363428305131480565569339529336124565884489007471509172715087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P06AtanP5 * (q11EdgeS001G035082P06AtanDown ^ 2)) = q11EdgeS001G035082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P06AtanDown ^ 2) 5 q11EdgeS001G035082P06AtanP5 q11EdgeS001G035082P06AtanP6 q11EdgeS001G035082P06AtanP5_exact hBridge19
def q11EdgeS001G035082P06AtanSeries : QI := ⟨((37899740784634454601450962078479298074888502807052788719523291022604078312068075579025444669631848383964589659195134753625607757213068567640510059565944682535 : Rat) / (117 * 2 ^ 520)), ((37899740785002724359245232089523596463677490021469763287008180212053991418464364149225172840629572646810039552064013187417642669139501250311815580326175164377 : Rat) / (117 * 2 ^ 520))⟩
def q11EdgeS001G035082P06AtanShifted : QI := ⟨((37899740784634454601450962078479298074888502807052788719523291022604078312068075579025444669631848383964589659195134753625607757213068567640510059565944682535 : Rat) / (117 * 2 ^ 520)), ((37899740785002724359245232089523596463677490021469763287008180212053991418464364149225172840629572646810039552064013187417642669139501250311815580326175164377 : Rat) / (117 * 2 ^ 520))⟩
def q11EdgeS001G035082P06AtanPositive : QI := ⟨((56545009395152473799005469078177735931895995639144347391039177790081934583231689899842280687235840964801112377471577777141029226793644009717952046985602440379958569397999991 : Rat) / (11157989501953125 * 2 ^ 520)), ((56545009395187594740148716999800250821653265803457499902973095695387971526538056737535638112176096955601140090080139664035531302275863785265662818760862183131764628594009737 : Rat) / (11157989501953125 * 2 ^ 520))⟩
def q11EdgeS001G035082P06AtanValue : QI := ⟨((811671725679 : Rat) / 549755813888), ((50729482855 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_5b11d3a5d0dfb7a3 : q11EdgeS001G035082P06AtanSeries.lo = N3.frac (37899740784634454601450962078479298074888502807052788719523291022604078312068075579025444669631848383964589659195134753625607757213068567640510059565944682535) (((117 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_96ec6435ce76c651 : q11EdgeS001G035082P06AtanSeries.hi = N3.frac (37899740785002724359245232089523596463677490021469763287008180212053991418464364149225172840629572646810039552064013187417642669139501250311815580326175164377) (((117 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P06AtanSeries_exact : atser q11EdgeS001G035082P06AtanRatio = q11EdgeS001G035082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G035082P06AtanRatio q11EdgeS001G035082P06AtanDown q11EdgeS001G035082P06AtanUp q11EdgeS001G035082P06AtanH0 q11EdgeS001G035082P06AtanP6 q11EdgeS001G035082P06AtanSeries
    q11EdgeS001G035082P06AtanDown_exact q11EdgeS001G035082P06AtanUp_exact q11EdgeS001G035082P06AtanH0_exact q11EdgeS001G035082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P06AtanDown = N3.frac (104074537105) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G035082P06AtanUp = N3.frac (52037268553) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G035082P06AtanH0 = N3.frac (23171211762028889416756632436038996954722444343649919459376657266445065935398260533807416645462212725820598666019272670309) (((9 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cd801601f6c2f0c3
  have hBridge7 : q11EdgeS001G035082P06AtanP6 = N3.frac (1614856200100575649322810143468322063805234390433758601658058868470363428305131480565569339529336124565884489007471509172715087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_abf2973480a47996
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (104074537105 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104074537105 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G035082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt14 : (((9 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt15 : (104074537105 : Int) * (23171211762028889416756632436038996954722444343649919459376657266445065935398260533807416645462212725820598666019272670309 : Int) * (((9 * 2 ^ 440 : Nat) : Int) : Int) = (2411533138295088081686179951219387127791243038819490913905157456847504886137777798878197090592351688208819087439936296171186452315445 : Int) * 1099511627776 * ((9 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanH0) = N3.frac (2411533138295088081686179951219387127791243038819490913905157456847504886137777798878197090592351688208819087439936296171186452315445) (((9 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (104074537105 : Int) * (1614856200100575649322810143468322063805234390433758601658058868470363428305131480565569339529336124565884489007471509172715087890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (168065411516606665147306272399264258021588044060420266632874562228893153211977413536024932612296235732149047268352058203626084268266187744140625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanP6) = N3.frac (168065411516606665147306272399264258021588044060420266632874562228893153211977413536024932612296235732149047268352058203626084268266187744140625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (168065411516606665147306272399264258021588044060420266632874562228893153211977413536024932612296235732149047268352058203626084268266187744140625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (168065411516606665147306272399264258021588044060420266632874562228893153211977413536024932612296235732149047268352058203626084268266187744140625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanP6) / (13 : Rat)) = N3.frac (168065411516606665147306272399264258021588044060420266632874562228893153211977413536024932612296235732149047268352058203626084268266187744140625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((9 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt32 : ((2411533138295088081686179951219387127791243038819490913905157456847504886137777798878197090592351688208819087439936296171186452315445 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (168065411516606665147306272399264258021588044060420266632874562228893153211977413536024932612296235732149047268352058203626084268266187744140625 : Int) * ((9 * 2 ^ 440 : Nat) : Int)) * (((117 * 2 ^ 520 : Nat) : Int) : Int) = (37899740784634454601450962078479298074888502807052788719523291022604078312068075579025444669631848383964589659195134753625607757213068567640510059565944682535 : Int) * ((9 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanH0) - ((q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanP6) / (13 : Rat))) = N3.frac (37899740784634454601450962078479298074888502807052788719523291022604078312068075579025444669631848383964589659195134753625607757213068567640510059565944682535) (((117 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((9 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt37 : ((2411533138295088081686179951219387127791243038819490913905157456847504886137777798878197090592351688208819087439936296171186452315445 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (168065411516606665147306272399264258021588044060420266632874562228893153211977413536024932612296235732149047268352058203626084268266187744140625 : Int) * ((9 * 2 ^ 440 : Nat) : Int)) * (((117 * 2 ^ 520 : Nat) : Int) : Int) = (37899740784637479778858260998451949587791689563697177304316378587403470054188195655783260263075496832751610991438313436476438094260733837157338850945339213785 : Int) * ((9 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanH0) + ((q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanP6) / (13 : Rat))) = N3.frac (37899740784637479778858260998451949587791689563697177304316378587403470054188195655783260263075496832751610991438313436476438094260733837157338850945339213785) (((117 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((52037268553 : Int) * 1099511627776 - (104074537105 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G035082P06AtanUp - q11EdgeS001G035082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt47 : ((37899740784637479778858260998451949587791689563697177304316378587403470054188195655783260263075496832751610991438313436476438094260733837157338850945339213785 : Int) * 1099511627776 + (1 : Int) * ((117 * 2 ^ 520 : Nat) : Int)) * (((117 * 2 ^ 520 : Nat) : Int) : Int) = (37899740785002724359245232089523596463677490021469763287008180212053991418464364149225172840629572646810039552064013187417642669139501250311815580326175164377 : Int) * ((117 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanH0) + ((q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G035082P06AtanUp - q11EdgeS001G035082P06AtanDown)) = N3.frac (37899740785002724359245232089523596463677490021469763287008180212053991418464364149225172840629572646810039552064013187417642669139501250311815580326175164377) (((117 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G035082P06AtanSeries.lo = N3.frac (37899740784634454601450962078479298074888502807052788719523291022604078312068075579025444669631848383964589659195134753625607757213068567640510059565944682535) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b11d3a5d0dfb7a3
  have hBridge52 : q11EdgeS001G035082P06AtanSeries.hi = N3.frac (37899740785002724359245232089523596463677490021469763287008180212053991418464364149225172840629572646810039552064013187417642669139501250311815580326175164377) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96ec6435ce76c651
  have hInt53 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt54 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt55 : (37899740784634454601450962078479298074888502807052788719523291022604078312068075579025444669631848383964589659195134753625607757213068567640510059565944682535 : Int) * ((117 * 2 ^ 520 : Nat) : Int) = (37899740784634454601450962078479298074888502807052788719523291022604078312068075579025444669631848383964589659195134753625607757213068567640510059565944682535 : Int) * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanH0) - ((q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanP6) / (13 : Rat))) = q11EdgeS001G035082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt58 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt59 : (37899740785002724359245232089523596463677490021469763287008180212053991418464364149225172840629572646810039552064013187417642669139501250311815580326175164377 : Int) * ((117 * 2 ^ 520 : Nat) : Int) = (37899740785002724359245232089523596463677490021469763287008180212053991418464364149225172840629572646810039552064013187417642669139501250311815580326175164377 : Int) * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanH0) + ((q11EdgeS001G035082P06AtanDown * q11EdgeS001G035082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G035082P06AtanUp - q11EdgeS001G035082P06AtanDown)) = q11EdgeS001G035082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9e02eaddfeaeb9f3 : q11EdgeS001G035082P06AtanShifted.lo = N3.frac (37899740784634454601450962078479298074888502807052788719523291022604078312068075579025444669631848383964589659195134753625607757213068567640510059565944682535) (((117 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff7d3f3d44049bb9 : q11EdgeS001G035082P06AtanShifted.hi = N3.frac (37899740785002724359245232089523596463677490021469763287008180212053991418464364149225172840629572646810039552064013187417642669139501250311815580326175164377) (((117 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P06AtanShifted_exact : atanS q11EdgeS001G035082P06AtanReduced = q11EdgeS001G035082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G035082P06AtanReduced q11EdgeS001G035082P06AtanRatio q11EdgeS001G035082P06AtanIndex q11EdgeS001G035082P06AtanSeries q11EdgeS001G035082P06AtanShifted
    q11EdgeS001G035082P06AtanIndex_exact q11EdgeS001G035082P06AtanRatio_exact q11EdgeS001G035082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P06AtanSeries.lo = N3.frac (37899740784634454601450962078479298074888502807052788719523291022604078312068075579025444669631848383964589659195134753625607757213068567640510059565944682535) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b11d3a5d0dfb7a3
  have hBridge5 : q11EdgeS001G035082P06AtanSeries.hi = N3.frac (37899740785002724359245232089523596463677490021469763287008180212053991418464364149225172840629572646810039552064013187417642669139501250311815580326175164377) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96ec6435ce76c651
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt8 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt9 : ((0 : Int) * ((117 * 2 ^ 520 : Nat) : Int) + (37899740784634454601450962078479298074888502807052788719523291022604078312068075579025444669631848383964589659195134753625607757213068567640510059565944682535 : Int) * 1) * (((117 * 2 ^ 520 : Nat) : Int) : Int) = (37899740784634454601450962078479298074888502807052788719523291022604078312068075579025444669631848383964589659195134753625607757213068567640510059565944682535 : Int) * 1 * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G035082P06AtanSeries.lo) = N3.frac (37899740784634454601450962078479298074888502807052788719523291022604078312068075579025444669631848383964589659195134753625607757213068567640510059565944682535) (((117 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt13 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt14 : ((0 : Int) * ((117 * 2 ^ 520 : Nat) : Int) + (37899740785002724359245232089523596463677490021469763287008180212053991418464364149225172840629572646810039552064013187417642669139501250311815580326175164377 : Int) * 1) * (((117 * 2 ^ 520 : Nat) : Int) : Int) = (37899740785002724359245232089523596463677490021469763287008180212053991418464364149225172840629572646810039552064013187417642669139501250311815580326175164377 : Int) * 1 * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G035082P06AtanSeries.hi) = N3.frac (37899740785002724359245232089523596463677490021469763287008180212053991418464364149225172840629572646810039552064013187417642669139501250311815580326175164377) (((117 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G035082P06AtanShifted.lo = N3.frac (37899740784634454601450962078479298074888502807052788719523291022604078312068075579025444669631848383964589659195134753625607757213068567640510059565944682535) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e02eaddfeaeb9f3
  have hBridge17 : q11EdgeS001G035082P06AtanShifted.hi = N3.frac (37899740785002724359245232089523596463677490021469763287008180212053991418464364149225172840629572646810039552064013187417642669139501250311815580326175164377) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff7d3f3d44049bb9
  have hInt18 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt19 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt20 : (37899740784634454601450962078479298074888502807052788719523291022604078312068075579025444669631848383964589659195134753625607757213068567640510059565944682535 : Int) * ((117 * 2 ^ 520 : Nat) : Int) = (37899740784634454601450962078479298074888502807052788719523291022604078312068075579025444669631848383964589659195134753625607757213068567640510059565944682535 : Int) * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G035082P06AtanSeries.lo) = q11EdgeS001G035082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt23 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt24 : (37899740785002724359245232089523596463677490021469763287008180212053991418464364149225172840629572646810039552064013187417642669139501250311815580326175164377 : Int) * ((117 * 2 ^ 520 : Nat) : Int) = (37899740785002724359245232089523596463677490021469763287008180212053991418464364149225172840629572646810039552064013187417642669139501250311815580326175164377 : Int) * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G035082P06AtanSeries.hi) = q11EdgeS001G035082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G035082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0b65eeb05babfeaf : q11EdgeS001G035082P06AtanPositive.lo = N3.frac (56545009395152473799005469078177735931895995639144347391039177790081934583231689899842280687235840964801112377471577777141029226793644009717952046985602440379958569397999991) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd5d00183bd01219 : q11EdgeS001G035082P06AtanPositive.hi = N3.frac (56545009395187594740148716999800250821653265803457499902973095695387971526538056737535638112176096955601140090080139664035531302275863785265662818760862183131764628594009737) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P06AtanPositive_exact : atanP q11EdgeS001G035082P06AtanMagnitude = q11EdgeS001G035082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G035082P06AtanMagnitude q11EdgeS001G035082P06AtanReduced q11EdgeS001G035082P06AtanShifted q11EdgeS001G035082P06AtanPositive
    q11EdgeS001G035082P06AtanReduced_exact q11EdgeS001G035082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P06AtanMagnitude = N3.frac (7012671917995587841329) (663786144050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt7 : (1 : Int) * 663786144050000000000 < (7012671917995587841329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6348885773945587841328 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G035082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G035082P06AtanShifted.lo = N3.frac (37899740784634454601450962078479298074888502807052788719523291022604078312068075579025444669631848383964589659195134753625607757213068567640510059565944682535) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e02eaddfeaeb9f3
  have hBridge24 : q11EdgeS001G035082P06AtanShifted.hi = N3.frac (37899740785002724359245232089523596463677490021469763287008180212053991418464364149225172840629572646810039552064013187417642669139501250311815580326175164377) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff7d3f3d44049bb9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt32 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt33 : ((157079632679489661923 : Int) * ((117 * 2 ^ 520 : Nat) : Int) - (37899740785002724359245232089523596463677490021469763287008180212053991418464364149225172840629572646810039552064013187417642669139501250311815580326175164377 : Int) * 100000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (56545009395152473799005469078177735931895995639144347391039177790081934583231689899842280687235840964801112377471577777141029226793644009717952046985602440379958569397999991 : Int) * 100000000000000000000 * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082P06AtanShifted.hi) = N3.frac (56545009395152473799005469078177735931895995639144347391039177790081934583231689899842280687235840964801112377471577777141029226793644009717952046985602440379958569397999991) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt42 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt43 : ((314159265358979323847 : Int) * ((117 * 2 ^ 520 : Nat) : Int) - (37899740784634454601450962078479298074888502807052788719523291022604078312068075579025444669631848383964589659195134753625607757213068567640510059565944682535 : Int) * 200000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (56545009395187594740148716999800250821653265803457499902973095695387971526538056737535638112176096955601140090080139664035531302275863785265662818760862183131764628594009737 : Int) * 200000000000000000000 * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082P06AtanShifted.lo) = N3.frac (56545009395187594740148716999800250821653265803457499902973095695387971526538056737535638112176096955601140090080139664035531302275863785265662818760862183131764628594009737) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G035082P06AtanPositive.lo = N3.frac (56545009395152473799005469078177735931895995639144347391039177790081934583231689899842280687235840964801112377471577777141029226793644009717952046985602440379958569397999991) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b65eeb05babfeaf
  have hBridge46 : q11EdgeS001G035082P06AtanPositive.hi = N3.frac (56545009395187594740148716999800250821653265803457499902973095695387971526538056737535638112176096955601140090080139664035531302275863785265662818760862183131764628594009737) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd5d00183bd01219
  have hInt47 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt48 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt49 : (56545009395152473799005469078177735931895995639144347391039177790081934583231689899842280687235840964801112377471577777141029226793644009717952046985602440379958569397999991 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (56545009395152473799005469078177735931895995639144347391039177790081934583231689899842280687235840964801112377471577777141029226793644009717952046985602440379958569397999991 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082P06AtanShifted.hi) = q11EdgeS001G035082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt52 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt53 : (56545009395187594740148716999800250821653265803457499902973095695387971526538056737535638112176096955601140090080139664035531302275863785265662818760862183131764628594009737 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (56545009395187594740148716999800250821653265803457499902973095695387971526538056737535638112176096955601140090080139664035531302275863785265662818760862183131764628594009737 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082P06AtanShifted.lo) = q11EdgeS001G035082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G035082P06AtanValue_exact : atanI q11EdgeS001G035082P06AtanArgument = q11EdgeS001G035082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G035082P06AtanArgument q11EdgeS001G035082P06AtanMagnitude q11EdgeS001G035082P06AtanPositive q11EdgeS001G035082P06AtanValue
    q11EdgeS001G035082P06AtanMagnitude_exact q11EdgeS001G035082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P06AtanArgument = N3.frac (7012671917995587841329) (663786144050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt7 : (0 : Int) * 663786144050000000000 ≤ (7012671917995587841329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7012671917995587841329 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G035082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082P06AtanPositive.lo = N3.frac (56545009395152473799005469078177735931895995639144347391039177790081934583231689899842280687235840964801112377471577777141029226793644009717952046985602440379958569397999991) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b65eeb05babfeaf
  have hBridge10 : q11EdgeS001G035082P06AtanPositive.hi = N3.frac (56545009395187594740148716999800250821653265803457499902973095695387971526538056737535638112176096955601140090080139664035531302275863785265662818760862183131764628594009737) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd5d00183bd01219
  have hInt11 : 0 < ((11157989501953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt12 : (1623343451358 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) ≤ (56545009395152473799005469078177735931895995639144347391039177790081934583231689899842280687235840964801112377471577777141029226793644009717952046985602440379958569397999991 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12989493846098217137015120481924049890750656970905809944777196897196818565894689562266443875020642604582476164301504854248572034284880026948845311366724966235230503243350016 rfl
  have hInt13 : (56545009395152473799005469078177735931895995639144347391039177790081934583231689899842280687235840964801112377471577777141029226793644009717952046985602440379958569397999991 : Int) * 1099511627776 < ((1623343451358 : Int)+1) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25309176266286642742139198970958860190184054967798048092177312109527946852040002729867816205192436034082898039990947976559269867301979071775098461428974233764769496756649983 rfl
  have hBridge14 : (rdn q11EdgeS001G035082P06AtanPositive.lo) = N3.frac (1623343451358) 1099511627776 := root129_rdn_cert (1623343451358 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((11157989501953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt16 : ((1623343451360 : Int)-1) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) < (56545009395187594740148716999800250821653265803457499902973095695387971526538056737535638112176096955601140090080139664035531302275863785265662818760862183131764628594009737 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13306706899150969952561014476854447703969248434807293716015594864846882324769012708768787789481714762066901333817030621906615690938853553289978536812323476699720171663654911 rfl
  have hInt17 : (56545009395187594740148716999800250821653265803457499902973095695387971526538056737535638112176096955601140090080139664035531302275863785265662818760862183131764628594009737 : Int) * 1099511627776 ≤ (1623343451360 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24991963213233889926593304976028462376965463503896564320938914141877883093165679583365472290731363876598472870475422208901226210648005545433965235983375723300279828336345088 rfl
  have hBridge18 : (rup q11EdgeS001G035082P06AtanPositive.hi) = N3.frac (1623343451360) 1099511627776 := root129_rup_cert (1623343451360 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G035082P06AtanValue.lo = N3.frac (811671725679) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G035082P06AtanValue.hi = N3.frac (50729482855) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1623343451358 : Int) * 549755813888 = (811671725679 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G035082P06AtanPositive.lo) = q11EdgeS001G035082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1623343451360 : Int) * 34359738368 = (50729482855 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G035082P06AtanPositive.hi) = q11EdgeS001G035082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G035082P06 : EV := ⟨⟨((-800534410703 : Rat) / 1099511627776), ((-800534410701 : Rat) / 1099511627776)⟩, ⟨((373158353629 : Rat) / 1099511627776), ((186579176815 : Rat) / 549755813888)⟩, ⟨((811671725679 : Rat) / 549755813888), ((50729482855 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS001G035082P06AtU_exact : edge q11EdgeS001G035082P06U q11EdgeS001G035082Y = q11EdgeS001G035082P06 := by
  refine q11Edge082_exact q11EdgeS001G035082P06U q11EdgeS001G035082Y q11EdgeS001G035082P06LogArgument q11EdgeS001G035082P06AtanArgument q11EdgeS001G035082P06LogValue q11EdgeS001G035082P06AtanValue q11EdgeS001G035082P06
    q11EdgeS001G035082P06LogArgument_exact q11EdgeS001G035082P06AtanArgument_exact q11EdgeS001G035082P06LogValue_exact q11EdgeS001G035082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P06U = N3.frac (7012671917995587841329) (5016804105376814605000) := rfl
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
  have hInt18 : (0 : Int) * 5016804105376814605000 ≤ (7012671917995587841329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7012671917995587841329 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G035082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003360821075362921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003360821075362920 rfl
  have hInt22 : (0 : Int) * 1003360821075362921 ≤ (132757228810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132757228810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G035082P06LogValue.lo = N3.frac (373158353629) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G035082P06LogValue.hi = N3.frac (186579176815) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (373158353629 : Int) * (1099511627776 : Int) = (373158353629 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P06LogValue.lo) = N3.frac (373158353629) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (186579176815 : Int) * (549755813888 : Int) = (186579176815 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P06LogValue.hi) = N3.frac (186579176815) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G035082P06AtanValue.lo = N3.frac (811671725679) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G035082P06AtanValue.hi = N3.frac (50729482855) (34359738368) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((373158353629 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-726353274147 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P06LogValue.lo) - (1 : Rat)) = N3.frac (-726353274147) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5516034448136180860193320468480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7012671917995587841329 : Int) * (-726353274147 : Int) * (5516034448136180860193320468480000 : Int) = (-5093677208154817518049263073821363 : Int) * 5016804105376814605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P06LogValue.lo) - (1 : Rat))) = N3.frac (-5093677208154817518049263073821363) (5516034448136180860193320468480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4309401912606391297026031616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (132757228810000000 : Int) * (811671725679 : Int) * (4309401912606391297026031616 : Int) = (841838195348238715718671875 : Int) * 1003360821075362921 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G035082Y * q11EdgeS001G035082P06AtanValue.lo) = N3.frac (841838195348238715718671875) (4309401912606391297026031616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5516034448136180860193320468480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4309401912606391297026031616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5516034448136180860193320468480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5093677208154817518049263073821363 : Int) * 4309401912606391297026031616 + (841838195348238715718671875 : Int) * 5516034448136180860193320468480000) * (5516034448136180860193320468480000 : Int) = (-4016124318109071961929363073821363 : Int) * 5516034448136180860193320468480000 * 4309401912606391297026031616 := rfl
  have hBridge57 : ((q11EdgeS001G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P06AtanValue.lo)) = N3.frac (-4016124318109071961929363073821363) (5516034448136180860193320468480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((186579176815 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-363176637073 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P06LogValue.hi) - (1 : Rat)) = N3.frac (-363176637073) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2758017224068090430096660234240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7012671917995587841329 : Int) * (-363176637073 : Int) * (2758017224068090430096660234240000 : Int) = (-2546838604073902423065633742990017 : Int) * 5016804105376814605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P06LogValue.hi) - (1 : Rat))) = N3.frac (-2546838604073902423065633742990017) (2758017224068090430096660234240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269337619537899456064126976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (132757228810000000 : Int) * (50729482855 : Int) * (269337619537899456064126976 : Int) = (52614887209329742598046875 : Int) * 1003360821075362921 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS001G035082Y * q11EdgeS001G035082P06AtanValue.hi) = N3.frac (52614887209329742598046875) (269337619537899456064126976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2758017224068090430096660234240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269337619537899456064126976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2758017224068090430096660234240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2546838604073902423065633742990017 : Int) * 269337619537899456064126976 + (52614887209329742598046875 : Int) * 2758017224068090430096660234240000) * (2758017224068090430096660234240000 : Int) = (-2008062159050365858861633742990017 : Int) * 2758017224068090430096660234240000 * 269337619537899456064126976 := rfl
  have hBridge77 : ((q11EdgeS001G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P06AtanValue.hi)) = N3.frac (-2008062159050365858861633742990017) (2758017224068090430096660234240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5516034448136180860193320468480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-800534410703 : Int) * 5516034448136180860193320468480000 ≤ (-4016124318109071961929363073821363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1261614434211537063231001368461312 rfl
  have hInt80 : (-4016124318109071961929363073821363 : Int) * 1099511627776 < ((-800534410703 : Int)+1) * 5516034448136180860193320468480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4254420013924643796962319100018687 rfl
  have hBridge81 : (rdn ((q11EdgeS001G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P06AtanValue.lo))) = N3.frac (-800534410703) 1099511627776 := root129_rdn_cert (-800534410703 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2758017224068090430096660234240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-800534410701 : Int)-1) * 2758017224068090430096660234240000 < (-2008062159050365858861633742990017 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2457887734584434405954461848567807 rfl
  have hInt84 : (-2008062159050365858861633742990017 : Int) * 1099511627776 ≤ (-800534410701 : Int) * 2758017224068090430096660234240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300129489483656024142198385672192 rfl
  have hBridge85 : (rup ((q11EdgeS001G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P06AtanValue.hi))) = N3.frac (-800534410701) 1099511627776 := root129_rup_cert (-800534410701 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G035082P06.g.lo = N3.frac (-800534410703) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-800534410703 : Int) * 1099511627776 = (-800534410703 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P06AtanValue.lo))) = q11EdgeS001G035082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G035082P06.g.hi = N3.frac (-800534410701) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-800534410701 : Int) * 1099511627776 = (-800534410701 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P06AtanValue.hi))) = q11EdgeS001G035082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G035082P06.l.lo = N3.frac (373158353629) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (373158353629 : Int) * 1099511627776 = (373158353629 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P06LogValue.lo) = q11EdgeS001G035082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G035082P06.l.hi = N3.frac (186579176815) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (186579176815 : Int) * 549755813888 = (186579176815 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P06LogValue.hi) = q11EdgeS001G035082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G035082P06.a.lo = N3.frac (811671725679) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (811671725679 : Int) * 549755813888 = (811671725679 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G035082P06AtanValue.lo = q11EdgeS001G035082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G035082P06.a.hi = N3.frac (50729482855) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (50729482855 : Int) * 34359738368 = (50729482855 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS001G035082P06AtanValue.hi = q11EdgeS001G035082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G035082P06_exact : edge (q11EdgeS001G035082X - pinnedEdge 6) q11EdgeS001G035082Y = q11EdgeS001G035082P06 := by
  rw [q11EdgeS001G035082P06U_exact]
  exact q11EdgeS001G035082P06AtU_exact

end Li2Lean.P0.Q11Data
end
