/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G032.Coordinates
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
def q11EdgeS001G032082F04U : Rat := ((34599389318628415904029 : Rat) / 5015492509685138605000)
def q11EdgeS001G032082F04LogArgument : Rat := ((1197523962572217294951041998072880585338432841 : Rat) / 25155165114707730163477834798061346025000000)
def q11EdgeS001G032082F04AtanArgument : Rat := ((34599389318628415904029 : Rat) / 637354964050000000000)
theorem q11EdgeS001G032082F04U_exact : q11EdgeS001G032082X + frequencyEdge 4 = q11EdgeS001G032082F04U := by
  have hBridge1 : q11EdgeS001G032082X = N3.frac (12029673025045292181529) (5015492509685138605000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029673025045292181529 : Int) * 2 + (9 : Int) * 5015492509685138605000) * (5015492509685138605000 : Int) = (34599389318628415904029 : Int) * 5015492509685138605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G032082X + frequencyEdge 4) = N3.frac (34599389318628415904029) (5015492509685138605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G032082F04U = N3.frac (34599389318628415904029) (5015492509685138605000) := rfl
  have hInt9 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34599389318628415904029 : Int) * 5015492509685138605000 = (34599389318628415904029 : Int) * 5015492509685138605000 := rfl
  have hBridge12 : (q11EdgeS001G032082X + frequencyEdge 4) = q11EdgeS001G032082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G032082F04LogArgument_exact : q11EdgeS001G032082F04U ^ 2 + q11EdgeS001G032082Y ^ 2 = q11EdgeS001G032082F04LogArgument := by
  have hBridge1 : q11EdgeS001G032082F04U = N3.frac (34599389318628415904029) (5015492509685138605000) := rfl
  have hInt2 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34599389318628415904029 : Int) * (34599389318628415904029 : Int) * (25155165114707730163477834798061346025000000 : Int) = (1197117741222018118158639498072880585338432841 : Int) * 5015492509685138605000 * 5015492509685138605000 := rfl
  have hBridge6 : (q11EdgeS001G032082F04U * q11EdgeS001G032082F04U) = N3.frac (1197117741222018118158639498072880585338432841) (25155165114707730163477834798061346025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F04U ^ 2) = (q11EdgeS001G032082F04U * q11EdgeS001G032082F04U) := pow_two q11EdgeS001G032082F04U
  have hBridge8 : (q11EdgeS001G032082F04U ^ 2) = N3.frac (1197117741222018118158639498072880585338432841) (25155165114707730163477834798061346025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
  have hInt10 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006206604588309206539113391922453841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127470992810000000 : Int) * (127470992810000000 : Int) * (1006206604588309206539113391922453841 : Int) = (16248854007967071696100000000000000 : Int) * 1003098501937027721 * 1003098501937027721 := rfl
  have hBridge14 : (q11EdgeS001G032082Y * q11EdgeS001G032082Y) = N3.frac (16248854007967071696100000000000000) (1006206604588309206539113391922453841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G032082Y ^ 2) = (q11EdgeS001G032082Y * q11EdgeS001G032082Y) := pow_two q11EdgeS001G032082Y
  have hBridge16 : (q11EdgeS001G032082Y ^ 2) = N3.frac (16248854007967071696100000000000000) (1006206604588309206539113391922453841) := hBridge15.trans hBridge14
  have hInt17 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006206604588309206539113391922453841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1197117741222018118158639498072880585338432841 : Int) * 1006206604588309206539113391922453841 + (16248854007967071696100000000000000 : Int) * 25155165114707730163477834798061346025000000) * (25155165114707730163477834798061346025000000 : Int) = (1197523962572217294951041998072880585338432841 : Int) * 25155165114707730163477834798061346025000000 * 1006206604588309206539113391922453841 := rfl
  have hBridge21 : ((q11EdgeS001G032082F04U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = N3.frac (1197523962572217294951041998072880585338432841) (25155165114707730163477834798061346025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G032082F04LogArgument = N3.frac (1197523962572217294951041998072880585338432841) (25155165114707730163477834798061346025000000) := rfl
  have hInt23 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1197523962572217294951041998072880585338432841 : Int) * 25155165114707730163477834798061346025000000 = (1197523962572217294951041998072880585338432841 : Int) * 25155165114707730163477834798061346025000000 := rfl
  have hBridge26 : ((q11EdgeS001G032082F04U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = q11EdgeS001G032082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G032082F04AtanArgument_exact : q11EdgeS001G032082F04U / q11EdgeS001G032082Y = q11EdgeS001G032082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G032082F04U = N3.frac (34599389318628415904029) (5015492509685138605000) := rfl
  have hBridge2 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (127470992810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34599389318628415904029 : Int) * 1003098501937027721 * (637354964050000000000 : Int) = (34599389318628415904029 : Int) * 5015492509685138605000 * (127470992810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G032082F04U / q11EdgeS001G032082Y) = N3.frac (34599389318628415904029) (637354964050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G032082F04AtanArgument = N3.frac (34599389318628415904029) (637354964050000000000) := rfl
  have hInt10 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34599389318628415904029 : Int) * 637354964050000000000 = (34599389318628415904029 : Int) * 637354964050000000000 := rfl
  have hBridge13 : (q11EdgeS001G032082F04U / q11EdgeS001G032082Y) = q11EdgeS001G032082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G032082F04LogK : Int := 6
def q11EdgeS001G032082F04LogDown : Rat := ((817856091497 : Rat) / 1099511627776)
def q11EdgeS001G032082F04LogUp : Rat := ((408928045749 : Rat) / 549755813888)
def q11EdgeS001G032082F04LogY : Rat := ((-281655536279 : Rat) / 1917367719273)
theorem q11EdgeS001G032082F04LogK_exact : logRed q11EdgeS001G032082F04LogArgument = q11EdgeS001G032082F04LogK := by
  have hBridge1 : q11EdgeS001G032082F04LogArgument = N3.frac (1197523962572217294951041998072880585338432841) (25155165114707730163477834798061346025000000) := rfl
  have hInt2 : (25155165114707730163477834798061346025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2439980537688986255100329693497753538688761 : Int) * 1197523962572217294951041998072880585338432841 + (-116156469208942150855270172403636007923905352 : Int) * 25155165114707730163477834798061346025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G032082F04LogArgument.num = (1197523962572217294951041998072880585338432841 : Int) ∧ q11EdgeS001G032082F04LogArgument.den = (25155165114707730163477834798061346025000000 : Nat) := N3.canonical hInt2 (2439980537688986255100329693497753538688761) (-116156469208942150855270172403636007923905352) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1197523962572217294951041998072880585338432841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1197523962572217294951041998072880585338432841 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1197523962572217294951041998072880585338432841 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25155165114707730163477834798061346025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25155165114707730163477834798061346025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25155165114707730163477834798061346025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (804965283670647365231290713537963072800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1197523962572217294951041998072880585338432841 : Int) * 1 * (804965283670647365231290713537963072800000000 : Int) = (1197523962572217294951041998072880585338432841 : Int) * 25155165114707730163477834798061346025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G032082F04LogArgument / pow2z (5 : Int)) = N3.frac (1197523962572217294951041998072880585338432841) (804965283670647365231290713537963072800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (804965283670647365231290713537963072800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 804965283670647365231290713537963072799999999 rfl
  have hInt41 : (4 : Int) * 804965283670647365231290713537963072800000000 < (1197523962572217294951041998072880585338432841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372710753034062423927963140066789464815298522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G032082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G032082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G032082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1197523962572217294951041998072880585338432841 : Int) - (Nat.log2 25155165114707730163477834798061346025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G032082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G032082F04LogDown_exact : rdn (q11EdgeS001G032082F04LogArgument / pow2z q11EdgeS001G032082F04LogK) = q11EdgeS001G032082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G032082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G032082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F04LogArgument = N3.frac (1197523962572217294951041998072880585338432841) (25155165114707730163477834798061346025000000) := rfl
  have hInt10 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1609930567341294730462581427075926145600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1197523962572217294951041998072880585338432841 : Int) * 1 * (1609930567341294730462581427075926145600000000 : Int) = (1197523962572217294951041998072880585338432841 : Int) * 25155165114707730163477834798061346025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F04LogArgument / pow2z q11EdgeS001G032082F04LogK) = N3.frac (1197523962572217294951041998072880585338432841) (1609930567341294730462581427075926145600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1609930567341294730462581427075926145600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (817856091497 : Int) * 1609930567341294730462581427075926145600000000 ≤ (1197523962572217294951041998072880585338432841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1245274821550744771030900564879828897566191616 rfl
  have hInt18 : (1197523962572217294951041998072880585338432841 : Int) * 1099511627776 < ((817856091497 : Int)+1) * 1609930567341294730462581427075926145600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364655745790549959431680862196097248033808383 rfl
  have hBridge19 : (rdn (q11EdgeS001G032082F04LogArgument / pow2z q11EdgeS001G032082F04LogK)) = N3.frac (817856091497) 1099511627776 := root129_rdn_cert (817856091497 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082F04LogDown = N3.frac (817856091497) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817856091497 : Int) * 1099511627776 = (817856091497 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G032082F04LogArgument / pow2z q11EdgeS001G032082F04LogK)) = q11EdgeS001G032082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082F04LogUp_exact : rup (q11EdgeS001G032082F04LogArgument / pow2z q11EdgeS001G032082F04LogK) = q11EdgeS001G032082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G032082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G032082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F04LogArgument = N3.frac (1197523962572217294951041998072880585338432841) (25155165114707730163477834798061346025000000) := rfl
  have hInt10 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1609930567341294730462581427075926145600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1197523962572217294951041998072880585338432841 : Int) * 1 * (1609930567341294730462581427075926145600000000 : Int) = (1197523962572217294951041998072880585338432841 : Int) * 25155165114707730163477834798061346025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F04LogArgument / pow2z q11EdgeS001G032082F04LogK) = N3.frac (1197523962572217294951041998072880585338432841) (1609930567341294730462581427075926145600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1609930567341294730462581427075926145600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((817856091498 : Int)-1) * 1609930567341294730462581427075926145600000000 < (1197523962572217294951041998072880585338432841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1245274821550744771030900564879828897566191615 rfl
  have hInt18 : (1197523962572217294951041998072880585338432841 : Int) * 1099511627776 ≤ (817856091498 : Int) * 1609930567341294730462581427075926145600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 364655745790549959431680862196097248033808384 rfl
  have hBridge19 : (rup (q11EdgeS001G032082F04LogArgument / pow2z q11EdgeS001G032082F04LogK)) = N3.frac (817856091498) 1099511627776 := root129_rup_cert (817856091498 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082F04LogUp = N3.frac (408928045749) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817856091498 : Int) * 549755813888 = (408928045749 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G032082F04LogArgument / pow2z q11EdgeS001G032082F04LogK)) = q11EdgeS001G032082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082F04LogY_exact : logCoordinate q11EdgeS001G032082F04LogDown = q11EdgeS001G032082F04LogY := by
  have hBridge1 : q11EdgeS001G032082F04LogDown = N3.frac (817856091497) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((817856091497 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-281655536279 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G032082F04LogDown - (1 : Rat)) = N3.frac (-281655536279) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((817856091497 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1917367719273 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G032082F04LogDown + (1 : Rat)) = N3.frac (1917367719273) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-281655536279 : Int) * 1099511627776 * (1917367719273 : Int) = (-281655536279 : Int) * 1099511627776 * (1917367719273 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G032082F04LogDown - (1 : Rat)) / (q11EdgeS001G032082F04LogDown + (1 : Rat))) = N3.frac (-281655536279) (1917367719273) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G032082F04LogDown = ((q11EdgeS001G032082F04LogDown - (1 : Rat)) / (q11EdgeS001G032082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G032082F04LogDown = N3.frac (-281655536279) (1917367719273) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G032082F04LogY = N3.frac (-281655536279) (1917367719273) := rfl
  have hInt23 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-281655536279 : Int) * 1917367719273 = (-281655536279 : Int) * 1917367719273 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G032082F04LogDown = q11EdgeS001G032082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G032082F04LogH0 : Rat := ((260416372937410760879188086051416330666604243860457692096176710567796244956875039241540083105510410773057049963188243810126028 : Rat) / 258532319632855965231333681075417025704503654513226598200868778365418877625071801425153533424641940339519530344690451811654865)
def q11EdgeS001G032082F04LogH1 : Rat := ((23749616512975578685500529552956389992937039050408821090839175994880390091900238352675563809254740043 : Rat) / 70324073661737801883580210244714775170235081678016685144045252075123190539129630872579653563020213185)
def q11EdgeS001G032082F04LogH2 : Rat := ((3885783979782831503527276590177501131507952951497310213995779458423022188128 : Rat) / 19129040977950600902965327647387831492412126095518918241294168276361596857265)
def q11EdgeS001G032082F04LogH3 : Rat := ((151206111971281472581842411185360639299896982022935 : Rat) / 1040668407510654735263029359515308576476952929515757)
def q11EdgeS001G032082F04LogH4 : Rat := ((4572584138895678095402932 : Rat) / 40439288680011603092133819)
def q11EdgeS001G032082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082F04LogP1 : Rat := ((79329841116611085165841 : Rat) / 3676298970910145735648529)
def q11EdgeS001G032082F04LogP2 : Rat := ((6293223691586758703685395506117022922473237281 : Rat) / 13515174123514996561857524149549462032168219863841)
def q11EdgeS001G032082F04LogP3 : Rat := ((499240435564870249536040353828765074633477096346430602285744028918321 : Rat) / 49685820721949612734974877006202159720550976871477709717647190328211939889)
def q11EdgeS001G032082F04LogP4 : Rat := ((39604664432348871031211045795951733914089539212735990866759593925722295675067863688128272961 : Rat) / 182659931588929355541766779856402013429182030332510870504013641753566728673063976292414684579273281)
def q11EdgeS001G032082F04LogP5 : Rat := ((3141831736894934092520666404036327530016722150709320789231203757454391669230285414185071751954398312061253601125201 : Rat) / 671512518526898610990477093702381884946762738995393761560698125624464617207978705000398788115953091790959819077118056653649)
def q11EdgeS001G032082F04LogP6 : Rat := ((249241012503001363512941067656961680315593665359357087470956541358550910891488647195819352480749228518607372545440355780958267917289459041 : Rat) / 2468680780813717536050582215084797891911903713230413750786235020802169942493935066698257754400135943797528055796251995799721481302601305700549332321)
theorem q11EdgeS001G032082F04LogH6_exact : hsum (q11EdgeS001G032082F04LogY ^ 2) 6 0 = q11EdgeS001G032082F04LogH6 := by
  have hBridge1 : q11EdgeS001G032082F04LogY = N3.frac (-281655536279) (1917367719273) := rfl
  have hInt2 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281655536279 : Int) * (-281655536279 : Int) * (3676298970910145735648529 : Int) = (79329841116611085165841 : Int) * 1917367719273 * 1917367719273 := rfl
  have hBridge6 : (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogY) = N3.frac (79329841116611085165841) (3676298970910145735648529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F04LogY ^ 2) = (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogY) := pow_two q11EdgeS001G032082F04LogY
  have hBridge8 : (q11EdgeS001G032082F04LogY ^ 2) = N3.frac (79329841116611085165841) (3676298970910145735648529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G032082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G032082F04LogH5_exact : hsum (q11EdgeS001G032082F04LogY ^ 2) 5 1 = q11EdgeS001G032082F04LogH5 := by
  have hBridge1 : q11EdgeS001G032082F04LogY = N3.frac (-281655536279) (1917367719273) := rfl
  have hInt2 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281655536279 : Int) * (-281655536279 : Int) * (3676298970910145735648529 : Int) = (79329841116611085165841 : Int) * 1917367719273 * 1917367719273 := rfl
  have hBridge6 : (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogY) = N3.frac (79329841116611085165841) (3676298970910145735648529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F04LogY ^ 2) = (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogY) := pow_two q11EdgeS001G032082F04LogY
  have hBridge8 : (q11EdgeS001G032082F04LogY ^ 2) = N3.frac (79329841116611085165841) (3676298970910145735648529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79329841116611085165841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3676298970910145735648529 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G032082F04LogY ^ 2) * q11EdgeS001G032082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082F04LogY ^ 2) * q11EdgeS001G032082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082F04LogY ^ 2) * q11EdgeS001G032082F04LogH6)) = q11EdgeS001G032082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F04LogY ^ 2) 5 0 q11EdgeS001G032082F04LogH6 q11EdgeS001G032082F04LogH5 q11EdgeS001G032082F04LogH6_exact hBridge32
theorem q11EdgeS001G032082F04LogH4_exact : hsum (q11EdgeS001G032082F04LogY ^ 2) 4 2 = q11EdgeS001G032082F04LogH4 := by
  have hBridge1 : q11EdgeS001G032082F04LogY = N3.frac (-281655536279) (1917367719273) := rfl
  have hInt2 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281655536279 : Int) * (-281655536279 : Int) * (3676298970910145735648529 : Int) = (79329841116611085165841 : Int) * 1917367719273 * 1917367719273 := rfl
  have hBridge6 : (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogY) = N3.frac (79329841116611085165841) (3676298970910145735648529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F04LogY ^ 2) = (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogY) := pow_two q11EdgeS001G032082F04LogY
  have hBridge8 : (q11EdgeS001G032082F04LogY ^ 2) = N3.frac (79329841116611085165841) (3676298970910145735648529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F04LogH4 = N3.frac (4572584138895678095402932) (40439288680011603092133819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40439288680011603092133819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79329841116611085165841 : Int) * (1 : Int) * (40439288680011603092133819 : Int) = (79329841116611085165841 : Int) * 3676298970910145735648529 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G032082F04LogY ^ 2) * q11EdgeS001G032082F04LogH5) = N3.frac (79329841116611085165841) (40439288680011603092133819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40439288680011603092133819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40439288680011603092133819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40439288680011603092133819 + (79329841116611085165841 : Int) * 9) * (40439288680011603092133819 : Int) = (4572584138895678095402932 : Int) * 9 * 40439288680011603092133819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082F04LogY ^ 2) * q11EdgeS001G032082F04LogH5)) = N3.frac (4572584138895678095402932) (40439288680011603092133819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40439288680011603092133819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40439288680011603092133819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4572584138895678095402932 : Int) * 40439288680011603092133819 = (4572584138895678095402932 : Int) * 40439288680011603092133819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082F04LogY ^ 2) * q11EdgeS001G032082F04LogH5)) = q11EdgeS001G032082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F04LogY ^ 2) 4 1 q11EdgeS001G032082F04LogH5 q11EdgeS001G032082F04LogH4 q11EdgeS001G032082F04LogH5_exact hBridge32
theorem q11EdgeS001G032082F04LogH3_exact : hsum (q11EdgeS001G032082F04LogY ^ 2) 3 3 = q11EdgeS001G032082F04LogH3 := by
  have hBridge1 : q11EdgeS001G032082F04LogY = N3.frac (-281655536279) (1917367719273) := rfl
  have hInt2 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281655536279 : Int) * (-281655536279 : Int) * (3676298970910145735648529 : Int) = (79329841116611085165841 : Int) * 1917367719273 * 1917367719273 := rfl
  have hBridge6 : (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogY) = N3.frac (79329841116611085165841) (3676298970910145735648529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F04LogY ^ 2) = (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogY) := pow_two q11EdgeS001G032082F04LogY
  have hBridge8 : (q11EdgeS001G032082F04LogY ^ 2) = N3.frac (79329841116611085165841) (3676298970910145735648529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F04LogH3 = N3.frac (151206111971281472581842411185360639299896982022935) (1040668407510654735263029359515308576476952929515757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F04LogH4 = N3.frac (4572584138895678095402932) (40439288680011603092133819) := rfl
  have hInt19 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40439288680011603092133819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148666915358664962180432765645044082353850418502251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79329841116611085165841 : Int) * (4572584138895678095402932 : Int) * (148666915358664962180432765645044082353850418502251 : Int) = (362742373230930057344235077188079563720937645812 : Int) * 3676298970910145735648529 * 40439288680011603092133819 := rfl
  have hBridge23 : ((q11EdgeS001G032082F04LogY ^ 2) * q11EdgeS001G032082F04LogH4) = N3.frac (362742373230930057344235077188079563720937645812) (148666915358664962180432765645044082353850418502251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148666915358664962180432765645044082353850418502251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1040668407510654735263029359515308576476952929515757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148666915358664962180432765645044082353850418502251 + (362742373230930057344235077188079563720937645812 : Int) * 7) * (1040668407510654735263029359515308576476952929515757 : Int) = (151206111971281472581842411185360639299896982022935 : Int) * 7 * 148666915358664962180432765645044082353850418502251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082F04LogY ^ 2) * q11EdgeS001G032082F04LogH4)) = N3.frac (151206111971281472581842411185360639299896982022935) (1040668407510654735263029359515308576476952929515757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1040668407510654735263029359515308576476952929515757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1040668407510654735263029359515308576476952929515757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151206111971281472581842411185360639299896982022935 : Int) * 1040668407510654735263029359515308576476952929515757 = (151206111971281472581842411185360639299896982022935 : Int) * 1040668407510654735263029359515308576476952929515757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082F04LogY ^ 2) * q11EdgeS001G032082F04LogH4)) = q11EdgeS001G032082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F04LogY ^ 2) 3 2 q11EdgeS001G032082F04LogH4 q11EdgeS001G032082F04LogH3 q11EdgeS001G032082F04LogH4_exact hBridge32
theorem q11EdgeS001G032082F04LogH2_exact : hsum (q11EdgeS001G032082F04LogY ^ 2) 2 4 = q11EdgeS001G032082F04LogH2 := by
  have hBridge1 : q11EdgeS001G032082F04LogY = N3.frac (-281655536279) (1917367719273) := rfl
  have hInt2 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281655536279 : Int) * (-281655536279 : Int) * (3676298970910145735648529 : Int) = (79329841116611085165841 : Int) * 1917367719273 * 1917367719273 := rfl
  have hBridge6 : (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogY) = N3.frac (79329841116611085165841) (3676298970910145735648529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F04LogY ^ 2) = (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogY) := pow_two q11EdgeS001G032082F04LogY
  have hBridge8 : (q11EdgeS001G032082F04LogY ^ 2) = N3.frac (79329841116611085165841) (3676298970910145735648529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F04LogH2 = N3.frac (3885783979782831503527276590177501131507952951497310213995779458423022188128) (19129040977950600902965327647387831492412126095518918241294168276361596857265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F04LogH3 = N3.frac (151206111971281472581842411185360639299896982022935) (1040668407510654735263029359515308576476952929515757) := rfl
  have hInt19 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1040668407510654735263029359515308576476952929515757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3825808195590120180593065529477566298482425219103783648258833655272319371453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79329841116611085165841 : Int) * (151206111971281472581842411185360639299896982022935 : Int) * (3825808195590120180593065529477566298482425219103783648258833655272319371453 : Int) = (11995156838542264586842212139986966605105546478705313147389160630140563335 : Int) * 3676298970910145735648529 * 1040668407510654735263029359515308576476952929515757 := rfl
  have hBridge23 : ((q11EdgeS001G032082F04LogY ^ 2) * q11EdgeS001G032082F04LogH3) = N3.frac (11995156838542264586842212139986966605105546478705313147389160630140563335) (3825808195590120180593065529477566298482425219103783648258833655272319371453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3825808195590120180593065529477566298482425219103783648258833655272319371453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19129040977950600902965327647387831492412126095518918241294168276361596857265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3825808195590120180593065529477566298482425219103783648258833655272319371453 + (11995156838542264586842212139986966605105546478705313147389160630140563335 : Int) * 5) * (19129040977950600902965327647387831492412126095518918241294168276361596857265 : Int) = (3885783979782831503527276590177501131507952951497310213995779458423022188128 : Int) * 5 * 3825808195590120180593065529477566298482425219103783648258833655272319371453 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082F04LogY ^ 2) * q11EdgeS001G032082F04LogH3)) = N3.frac (3885783979782831503527276590177501131507952951497310213995779458423022188128) (19129040977950600902965327647387831492412126095518918241294168276361596857265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19129040977950600902965327647387831492412126095518918241294168276361596857265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19129040977950600902965327647387831492412126095518918241294168276361596857265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3885783979782831503527276590177501131507952951497310213995779458423022188128 : Int) * 19129040977950600902965327647387831492412126095518918241294168276361596857265 = (3885783979782831503527276590177501131507952951497310213995779458423022188128 : Int) * 19129040977950600902965327647387831492412126095518918241294168276361596857265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082F04LogY ^ 2) * q11EdgeS001G032082F04LogH3)) = q11EdgeS001G032082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F04LogY ^ 2) 2 3 q11EdgeS001G032082F04LogH3 q11EdgeS001G032082F04LogH2 q11EdgeS001G032082F04LogH3_exact hBridge32
theorem q11EdgeS001G032082F04LogH1_exact : hsum (q11EdgeS001G032082F04LogY ^ 2) 1 5 = q11EdgeS001G032082F04LogH1 := by
  have hBridge1 : q11EdgeS001G032082F04LogY = N3.frac (-281655536279) (1917367719273) := rfl
  have hInt2 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281655536279 : Int) * (-281655536279 : Int) * (3676298970910145735648529 : Int) = (79329841116611085165841 : Int) * 1917367719273 * 1917367719273 := rfl
  have hBridge6 : (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogY) = N3.frac (79329841116611085165841) (3676298970910145735648529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F04LogY ^ 2) = (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogY) := pow_two q11EdgeS001G032082F04LogY
  have hBridge8 : (q11EdgeS001G032082F04LogY ^ 2) = N3.frac (79329841116611085165841) (3676298970910145735648529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F04LogH1 = N3.frac (23749616512975578685500529552956389992937039050408821090839175994880390091900238352675563809254740043) (70324073661737801883580210244714775170235081678016685144045252075123190539129630872579653563020213185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F04LogH2 = N3.frac (3885783979782831503527276590177501131507952951497310213995779458423022188128) (19129040977950600902965327647387831492412126095518918241294168276361596857265) := rfl
  have hInt19 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19129040977950600902965327647387831492412126095518918241294168276361596857265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70324073661737801883580210244714775170235081678016685144045252075123190539129630872579653563020213185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79329841116611085165841 : Int) * (3885783979782831503527276590177501131507952951497310213995779458423022188128 : Int) * (70324073661737801883580210244714775170235081678016685144045252075123190539129630872579653563020213185 : Int) = (308258625729644724307126138051464936192011824403259376157425303172659912190361395149012621581335648 : Int) * 3676298970910145735648529 * 19129040977950600902965327647387831492412126095518918241294168276361596857265 := rfl
  have hBridge23 : ((q11EdgeS001G032082F04LogY ^ 2) * q11EdgeS001G032082F04LogH2) = N3.frac (308258625729644724307126138051464936192011824403259376157425303172659912190361395149012621581335648) (70324073661737801883580210244714775170235081678016685144045252075123190539129630872579653563020213185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70324073661737801883580210244714775170235081678016685144045252075123190539129630872579653563020213185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70324073661737801883580210244714775170235081678016685144045252075123190539129630872579653563020213185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70324073661737801883580210244714775170235081678016685144045252075123190539129630872579653563020213185 + (308258625729644724307126138051464936192011824403259376157425303172659912190361395149012621581335648 : Int) * 3) * (70324073661737801883580210244714775170235081678016685144045252075123190539129630872579653563020213185 : Int) = (23749616512975578685500529552956389992937039050408821090839175994880390091900238352675563809254740043 : Int) * 3 * 70324073661737801883580210244714775170235081678016685144045252075123190539129630872579653563020213185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082F04LogY ^ 2) * q11EdgeS001G032082F04LogH2)) = N3.frac (23749616512975578685500529552956389992937039050408821090839175994880390091900238352675563809254740043) (70324073661737801883580210244714775170235081678016685144045252075123190539129630872579653563020213185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70324073661737801883580210244714775170235081678016685144045252075123190539129630872579653563020213185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70324073661737801883580210244714775170235081678016685144045252075123190539129630872579653563020213185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23749616512975578685500529552956389992937039050408821090839175994880390091900238352675563809254740043 : Int) * 70324073661737801883580210244714775170235081678016685144045252075123190539129630872579653563020213185 = (23749616512975578685500529552956389992937039050408821090839175994880390091900238352675563809254740043 : Int) * 70324073661737801883580210244714775170235081678016685144045252075123190539129630872579653563020213185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082F04LogY ^ 2) * q11EdgeS001G032082F04LogH2)) = q11EdgeS001G032082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F04LogY ^ 2) 1 4 q11EdgeS001G032082F04LogH2 q11EdgeS001G032082F04LogH1 q11EdgeS001G032082F04LogH2_exact hBridge32
theorem q11EdgeS001G032082F04LogH0_exact : hsum (q11EdgeS001G032082F04LogY ^ 2) 0 6 = q11EdgeS001G032082F04LogH0 := by
  have hBridge1 : q11EdgeS001G032082F04LogY = N3.frac (-281655536279) (1917367719273) := rfl
  have hInt2 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281655536279 : Int) * (-281655536279 : Int) * (3676298970910145735648529 : Int) = (79329841116611085165841 : Int) * 1917367719273 * 1917367719273 := rfl
  have hBridge6 : (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogY) = N3.frac (79329841116611085165841) (3676298970910145735648529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F04LogY ^ 2) = (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogY) := pow_two q11EdgeS001G032082F04LogY
  have hBridge8 : (q11EdgeS001G032082F04LogY ^ 2) = N3.frac (79329841116611085165841) (3676298970910145735648529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F04LogH0 = N3.frac (260416372937410760879188086051416330666604243860457692096176710567796244956875039241540083105510410773057049963188243810126028) (258532319632855965231333681075417025704503654513226598200868778365418877625071801425153533424641940339519530344690451811654865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F04LogH1 = N3.frac (23749616512975578685500529552956389992937039050408821090839175994880390091900238352675563809254740043) (70324073661737801883580210244714775170235081678016685144045252075123190539129630872579653563020213185) := rfl
  have hInt19 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70324073661737801883580210244714775170235081678016685144045252075123190539129630872579653563020213185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (258532319632855965231333681075417025704503654513226598200868778365418877625071801425153533424641940339519530344690451811654865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79329841116611085165841 : Int) * (23749616512975578685500529552956389992937039050408821090839175994880390091900238352675563809254740043 : Int) * (258532319632855965231333681075417025704503654513226598200868778365418877625071801425153533424641940339519530344690451811654865 : Int) = (1884053304554795647854404975999304962100589347231093895307932202377367331803237816386549680868470433537519618497791998471163 : Int) * 3676298970910145735648529 * 70324073661737801883580210244714775170235081678016685144045252075123190539129630872579653563020213185 := rfl
  have hBridge23 : ((q11EdgeS001G032082F04LogY ^ 2) * q11EdgeS001G032082F04LogH1) = N3.frac (1884053304554795647854404975999304962100589347231093895307932202377367331803237816386549680868470433537519618497791998471163) (258532319632855965231333681075417025704503654513226598200868778365418877625071801425153533424641940339519530344690451811654865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (258532319632855965231333681075417025704503654513226598200868778365418877625071801425153533424641940339519530344690451811654865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (258532319632855965231333681075417025704503654513226598200868778365418877625071801425153533424641940339519530344690451811654865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 258532319632855965231333681075417025704503654513226598200868778365418877625071801425153533424641940339519530344690451811654865 + (1884053304554795647854404975999304962100589347231093895307932202377367331803237816386549680868470433537519618497791998471163 : Int) * 1) * (258532319632855965231333681075417025704503654513226598200868778365418877625071801425153533424641940339519530344690451811654865 : Int) = (260416372937410760879188086051416330666604243860457692096176710567796244956875039241540083105510410773057049963188243810126028 : Int) * 1 * 258532319632855965231333681075417025704503654513226598200868778365418877625071801425153533424641940339519530344690451811654865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082F04LogY ^ 2) * q11EdgeS001G032082F04LogH1)) = N3.frac (260416372937410760879188086051416330666604243860457692096176710567796244956875039241540083105510410773057049963188243810126028) (258532319632855965231333681075417025704503654513226598200868778365418877625071801425153533424641940339519530344690451811654865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (258532319632855965231333681075417025704503654513226598200868778365418877625071801425153533424641940339519530344690451811654865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (258532319632855965231333681075417025704503654513226598200868778365418877625071801425153533424641940339519530344690451811654865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (260416372937410760879188086051416330666604243860457692096176710567796244956875039241540083105510410773057049963188243810126028 : Int) * 258532319632855965231333681075417025704503654513226598200868778365418877625071801425153533424641940339519530344690451811654865 = (260416372937410760879188086051416330666604243860457692096176710567796244956875039241540083105510410773057049963188243810126028 : Int) * 258532319632855965231333681075417025704503654513226598200868778365418877625071801425153533424641940339519530344690451811654865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082F04LogY ^ 2) * q11EdgeS001G032082F04LogH1)) = q11EdgeS001G032082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F04LogY ^ 2) 0 5 q11EdgeS001G032082F04LogH1 q11EdgeS001G032082F04LogH0 q11EdgeS001G032082F04LogH1_exact hBridge32
theorem q11EdgeS001G032082F04LogP0_exact : (q11EdgeS001G032082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G032082F04LogP0 := by
  have hBridge1 : q11EdgeS001G032082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G032082F04LogP1_exact : (q11EdgeS001G032082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G032082F04LogP1 := by
  have hBridge1 : q11EdgeS001G032082F04LogP1 = N3.frac (79329841116611085165841) (3676298970910145735648529) := rfl
  have hBridge2 : q11EdgeS001G032082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082F04LogY = N3.frac (-281655536279) (1917367719273) := rfl
  have hInt4 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281655536279 : Int) * (-281655536279 : Int) * (3676298970910145735648529 : Int) = (79329841116611085165841 : Int) * 1917367719273 * 1917367719273 := rfl
  have hBridge8 : (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogY) = N3.frac (79329841116611085165841) (3676298970910145735648529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F04LogY ^ 2) = (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogY) := pow_two q11EdgeS001G032082F04LogY
  have hBridge10 : (q11EdgeS001G032082F04LogY ^ 2) = N3.frac (79329841116611085165841) (3676298970910145735648529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (79329841116611085165841 : Int) * (3676298970910145735648529 : Int) = (79329841116611085165841 : Int) * 1 * 3676298970910145735648529 := rfl
  have hBridge15 : (q11EdgeS001G032082F04LogP0 * (q11EdgeS001G032082F04LogY ^ 2)) = N3.frac (79329841116611085165841) (3676298970910145735648529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79329841116611085165841 : Int) * 3676298970910145735648529 = (79329841116611085165841 : Int) * 3676298970910145735648529 := rfl
  have hBridge19 : (q11EdgeS001G032082F04LogP0 * (q11EdgeS001G032082F04LogY ^ 2)) = q11EdgeS001G032082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F04LogY ^ 2) 0 q11EdgeS001G032082F04LogP0 q11EdgeS001G032082F04LogP1 q11EdgeS001G032082F04LogP0_exact hBridge19
theorem q11EdgeS001G032082F04LogP2_exact : (q11EdgeS001G032082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G032082F04LogP2 := by
  have hBridge1 : q11EdgeS001G032082F04LogP2 = N3.frac (6293223691586758703685395506117022922473237281) (13515174123514996561857524149549462032168219863841) := rfl
  have hBridge2 : q11EdgeS001G032082F04LogP1 = N3.frac (79329841116611085165841) (3676298970910145735648529) := rfl
  have hBridge3 : q11EdgeS001G032082F04LogY = N3.frac (-281655536279) (1917367719273) := rfl
  have hInt4 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281655536279 : Int) * (-281655536279 : Int) * (3676298970910145735648529 : Int) = (79329841116611085165841 : Int) * 1917367719273 * 1917367719273 := rfl
  have hBridge8 : (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogY) = N3.frac (79329841116611085165841) (3676298970910145735648529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F04LogY ^ 2) = (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogY) := pow_two q11EdgeS001G032082F04LogY
  have hBridge10 : (q11EdgeS001G032082F04LogY ^ 2) = N3.frac (79329841116611085165841) (3676298970910145735648529) := hBridge9.trans hBridge8
  have hInt11 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13515174123514996561857524149549462032168219863841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79329841116611085165841 : Int) * (79329841116611085165841 : Int) * (13515174123514996561857524149549462032168219863841 : Int) = (6293223691586758703685395506117022922473237281 : Int) * 3676298970910145735648529 * 3676298970910145735648529 := rfl
  have hBridge15 : (q11EdgeS001G032082F04LogP1 * (q11EdgeS001G032082F04LogY ^ 2)) = N3.frac (6293223691586758703685395506117022922473237281) (13515174123514996561857524149549462032168219863841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13515174123514996561857524149549462032168219863841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13515174123514996561857524149549462032168219863841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6293223691586758703685395506117022922473237281 : Int) * 13515174123514996561857524149549462032168219863841 = (6293223691586758703685395506117022922473237281 : Int) * 13515174123514996561857524149549462032168219863841 := rfl
  have hBridge19 : (q11EdgeS001G032082F04LogP1 * (q11EdgeS001G032082F04LogY ^ 2)) = q11EdgeS001G032082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F04LogY ^ 2) 1 q11EdgeS001G032082F04LogP1 q11EdgeS001G032082F04LogP2 q11EdgeS001G032082F04LogP1_exact hBridge19
theorem q11EdgeS001G032082F04LogP3_exact : (q11EdgeS001G032082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G032082F04LogP3 := by
  have hBridge1 : q11EdgeS001G032082F04LogP3 = N3.frac (499240435564870249536040353828765074633477096346430602285744028918321) (49685820721949612734974877006202159720550976871477709717647190328211939889) := rfl
  have hBridge2 : q11EdgeS001G032082F04LogP2 = N3.frac (6293223691586758703685395506117022922473237281) (13515174123514996561857524149549462032168219863841) := rfl
  have hBridge3 : q11EdgeS001G032082F04LogY = N3.frac (-281655536279) (1917367719273) := rfl
  have hInt4 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281655536279 : Int) * (-281655536279 : Int) * (3676298970910145735648529 : Int) = (79329841116611085165841 : Int) * 1917367719273 * 1917367719273 := rfl
  have hBridge8 : (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogY) = N3.frac (79329841116611085165841) (3676298970910145735648529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F04LogY ^ 2) = (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogY) := pow_two q11EdgeS001G032082F04LogY
  have hBridge10 : (q11EdgeS001G032082F04LogY ^ 2) = N3.frac (79329841116611085165841) (3676298970910145735648529) := hBridge9.trans hBridge8
  have hInt11 : (13515174123514996561857524149549462032168219863841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49685820721949612734974877006202159720550976871477709717647190328211939889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6293223691586758703685395506117022922473237281 : Int) * (79329841116611085165841 : Int) * (49685820721949612734974877006202159720550976871477709717647190328211939889 : Int) = (499240435564870249536040353828765074633477096346430602285744028918321 : Int) * 13515174123514996561857524149549462032168219863841 * 3676298970910145735648529 := rfl
  have hBridge15 : (q11EdgeS001G032082F04LogP2 * (q11EdgeS001G032082F04LogY ^ 2)) = N3.frac (499240435564870249536040353828765074633477096346430602285744028918321) (49685820721949612734974877006202159720550976871477709717647190328211939889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49685820721949612734974877006202159720550976871477709717647190328211939889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49685820721949612734974877006202159720550976871477709717647190328211939889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (499240435564870249536040353828765074633477096346430602285744028918321 : Int) * 49685820721949612734974877006202159720550976871477709717647190328211939889 = (499240435564870249536040353828765074633477096346430602285744028918321 : Int) * 49685820721949612734974877006202159720550976871477709717647190328211939889 := rfl
  have hBridge19 : (q11EdgeS001G032082F04LogP2 * (q11EdgeS001G032082F04LogY ^ 2)) = q11EdgeS001G032082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F04LogY ^ 2) 2 q11EdgeS001G032082F04LogP2 q11EdgeS001G032082F04LogP3 q11EdgeS001G032082F04LogP2_exact hBridge19
theorem q11EdgeS001G032082F04LogP4_exact : (q11EdgeS001G032082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G032082F04LogP4 := by
  have hBridge1 : q11EdgeS001G032082F04LogP4 = N3.frac (39604664432348871031211045795951733914089539212735990866759593925722295675067863688128272961) (182659931588929355541766779856402013429182030332510870504013641753566728673063976292414684579273281) := rfl
  have hBridge2 : q11EdgeS001G032082F04LogP3 = N3.frac (499240435564870249536040353828765074633477096346430602285744028918321) (49685820721949612734974877006202159720550976871477709717647190328211939889) := rfl
  have hBridge3 : q11EdgeS001G032082F04LogY = N3.frac (-281655536279) (1917367719273) := rfl
  have hInt4 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281655536279 : Int) * (-281655536279 : Int) * (3676298970910145735648529 : Int) = (79329841116611085165841 : Int) * 1917367719273 * 1917367719273 := rfl
  have hBridge8 : (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogY) = N3.frac (79329841116611085165841) (3676298970910145735648529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F04LogY ^ 2) = (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogY) := pow_two q11EdgeS001G032082F04LogY
  have hBridge10 : (q11EdgeS001G032082F04LogY ^ 2) = N3.frac (79329841116611085165841) (3676298970910145735648529) := hBridge9.trans hBridge8
  have hInt11 : (49685820721949612734974877006202159720550976871477709717647190328211939889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182659931588929355541766779856402013429182030332510870504013641753566728673063976292414684579273281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (499240435564870249536040353828765074633477096346430602285744028918321 : Int) * (79329841116611085165841 : Int) * (182659931588929355541766779856402013429182030332510870504013641753566728673063976292414684579273281 : Int) = (39604664432348871031211045795951733914089539212735990866759593925722295675067863688128272961 : Int) * 49685820721949612734974877006202159720550976871477709717647190328211939889 * 3676298970910145735648529 := rfl
  have hBridge15 : (q11EdgeS001G032082F04LogP3 * (q11EdgeS001G032082F04LogY ^ 2)) = N3.frac (39604664432348871031211045795951733914089539212735990866759593925722295675067863688128272961) (182659931588929355541766779856402013429182030332510870504013641753566728673063976292414684579273281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (182659931588929355541766779856402013429182030332510870504013641753566728673063976292414684579273281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (182659931588929355541766779856402013429182030332510870504013641753566728673063976292414684579273281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39604664432348871031211045795951733914089539212735990866759593925722295675067863688128272961 : Int) * 182659931588929355541766779856402013429182030332510870504013641753566728673063976292414684579273281 = (39604664432348871031211045795951733914089539212735990866759593925722295675067863688128272961 : Int) * 182659931588929355541766779856402013429182030332510870504013641753566728673063976292414684579273281 := rfl
  have hBridge19 : (q11EdgeS001G032082F04LogP3 * (q11EdgeS001G032082F04LogY ^ 2)) = q11EdgeS001G032082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F04LogY ^ 2) 3 q11EdgeS001G032082F04LogP3 q11EdgeS001G032082F04LogP4 q11EdgeS001G032082F04LogP3_exact hBridge19
theorem q11EdgeS001G032082F04LogP5_exact : (q11EdgeS001G032082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G032082F04LogP5 := by
  have hBridge1 : q11EdgeS001G032082F04LogP5 = N3.frac (3141831736894934092520666404036327530016722150709320789231203757454391669230285414185071751954398312061253601125201) (671512518526898610990477093702381884946762738995393761560698125624464617207978705000398788115953091790959819077118056653649) := rfl
  have hBridge2 : q11EdgeS001G032082F04LogP4 = N3.frac (39604664432348871031211045795951733914089539212735990866759593925722295675067863688128272961) (182659931588929355541766779856402013429182030332510870504013641753566728673063976292414684579273281) := rfl
  have hBridge3 : q11EdgeS001G032082F04LogY = N3.frac (-281655536279) (1917367719273) := rfl
  have hInt4 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281655536279 : Int) * (-281655536279 : Int) * (3676298970910145735648529 : Int) = (79329841116611085165841 : Int) * 1917367719273 * 1917367719273 := rfl
  have hBridge8 : (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogY) = N3.frac (79329841116611085165841) (3676298970910145735648529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F04LogY ^ 2) = (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogY) := pow_two q11EdgeS001G032082F04LogY
  have hBridge10 : (q11EdgeS001G032082F04LogY ^ 2) = N3.frac (79329841116611085165841) (3676298970910145735648529) := hBridge9.trans hBridge8
  have hInt11 : (182659931588929355541766779856402013429182030332510870504013641753566728673063976292414684579273281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (671512518526898610990477093702381884946762738995393761560698125624464617207978705000398788115953091790959819077118056653649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39604664432348871031211045795951733914089539212735990866759593925722295675067863688128272961 : Int) * (79329841116611085165841 : Int) * (671512518526898610990477093702381884946762738995393761560698125624464617207978705000398788115953091790959819077118056653649 : Int) = (3141831736894934092520666404036327530016722150709320789231203757454391669230285414185071751954398312061253601125201 : Int) * 182659931588929355541766779856402013429182030332510870504013641753566728673063976292414684579273281 * 3676298970910145735648529 := rfl
  have hBridge15 : (q11EdgeS001G032082F04LogP4 * (q11EdgeS001G032082F04LogY ^ 2)) = N3.frac (3141831736894934092520666404036327530016722150709320789231203757454391669230285414185071751954398312061253601125201) (671512518526898610990477093702381884946762738995393761560698125624464617207978705000398788115953091790959819077118056653649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (671512518526898610990477093702381884946762738995393761560698125624464617207978705000398788115953091790959819077118056653649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (671512518526898610990477093702381884946762738995393761560698125624464617207978705000398788115953091790959819077118056653649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3141831736894934092520666404036327530016722150709320789231203757454391669230285414185071751954398312061253601125201 : Int) * 671512518526898610990477093702381884946762738995393761560698125624464617207978705000398788115953091790959819077118056653649 = (3141831736894934092520666404036327530016722150709320789231203757454391669230285414185071751954398312061253601125201 : Int) * 671512518526898610990477093702381884946762738995393761560698125624464617207978705000398788115953091790959819077118056653649 := rfl
  have hBridge19 : (q11EdgeS001G032082F04LogP4 * (q11EdgeS001G032082F04LogY ^ 2)) = q11EdgeS001G032082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F04LogY ^ 2) 4 q11EdgeS001G032082F04LogP4 q11EdgeS001G032082F04LogP5 q11EdgeS001G032082F04LogP4_exact hBridge19
theorem q11EdgeS001G032082F04LogP6_exact : (q11EdgeS001G032082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G032082F04LogP6 := by
  have hBridge1 : q11EdgeS001G032082F04LogP6 = N3.frac (249241012503001363512941067656961680315593665359357087470956541358550910891488647195819352480749228518607372545440355780958267917289459041) (2468680780813717536050582215084797891911903713230413750786235020802169942493935066698257754400135943797528055796251995799721481302601305700549332321) := rfl
  have hBridge2 : q11EdgeS001G032082F04LogP5 = N3.frac (3141831736894934092520666404036327530016722150709320789231203757454391669230285414185071751954398312061253601125201) (671512518526898610990477093702381884946762738995393761560698125624464617207978705000398788115953091790959819077118056653649) := rfl
  have hBridge3 : q11EdgeS001G032082F04LogY = N3.frac (-281655536279) (1917367719273) := rfl
  have hInt4 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281655536279 : Int) * (-281655536279 : Int) * (3676298970910145735648529 : Int) = (79329841116611085165841 : Int) * 1917367719273 * 1917367719273 := rfl
  have hBridge8 : (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogY) = N3.frac (79329841116611085165841) (3676298970910145735648529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F04LogY ^ 2) = (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogY) := pow_two q11EdgeS001G032082F04LogY
  have hBridge10 : (q11EdgeS001G032082F04LogY ^ 2) = N3.frac (79329841116611085165841) (3676298970910145735648529) := hBridge9.trans hBridge8
  have hInt11 : (671512518526898610990477093702381884946762738995393761560698125624464617207978705000398788115953091790959819077118056653649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2468680780813717536050582215084797891911903713230413750786235020802169942493935066698257754400135943797528055796251995799721481302601305700549332321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3141831736894934092520666404036327530016722150709320789231203757454391669230285414185071751954398312061253601125201 : Int) * (79329841116611085165841 : Int) * (2468680780813717536050582215084797891911903713230413750786235020802169942493935066698257754400135943797528055796251995799721481302601305700549332321 : Int) = (249241012503001363512941067656961680315593665359357087470956541358550910891488647195819352480749228518607372545440355780958267917289459041 : Int) * 671512518526898610990477093702381884946762738995393761560698125624464617207978705000398788115953091790959819077118056653649 * 3676298970910145735648529 := rfl
  have hBridge15 : (q11EdgeS001G032082F04LogP5 * (q11EdgeS001G032082F04LogY ^ 2)) = N3.frac (249241012503001363512941067656961680315593665359357087470956541358550910891488647195819352480749228518607372545440355780958267917289459041) (2468680780813717536050582215084797891911903713230413750786235020802169942493935066698257754400135943797528055796251995799721481302601305700549332321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2468680780813717536050582215084797891911903713230413750786235020802169942493935066698257754400135943797528055796251995799721481302601305700549332321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2468680780813717536050582215084797891911903713230413750786235020802169942493935066698257754400135943797528055796251995799721481302601305700549332321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (249241012503001363512941067656961680315593665359357087470956541358550910891488647195819352480749228518607372545440355780958267917289459041 : Int) * 2468680780813717536050582215084797891911903713230413750786235020802169942493935066698257754400135943797528055796251995799721481302601305700549332321 = (249241012503001363512941067656961680315593665359357087470956541358550910891488647195819352480749228518607372545440355780958267917289459041 : Int) * 2468680780813717536050582215084797891911903713230413750786235020802169942493935066698257754400135943797528055796251995799721481302601305700549332321 := rfl
  have hBridge19 : (q11EdgeS001G032082F04LogP5 * (q11EdgeS001G032082F04LogY ^ 2)) = q11EdgeS001G032082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F04LogY ^ 2) 5 q11EdgeS001G032082F04LogP5 q11EdgeS001G032082F04LogP6 q11EdgeS001G032082F04LogP5_exact hBridge19
def q11EdgeS001G032082F04LogPositive : QI := ⟨((1061839086091 : Rat) / 274877906944), ((4247356344433 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G032082F04LogPositive_exact : logPos q11EdgeS001G032082F04LogArgument q11EdgeS001G032082F04LogK = q11EdgeS001G032082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G032082F04LogArgument q11EdgeS001G032082F04LogK q11EdgeS001G032082F04LogDown q11EdgeS001G032082F04LogUp q11EdgeS001G032082F04LogY q11EdgeS001G032082F04LogH0 q11EdgeS001G032082F04LogP6 q11EdgeS001G032082F04LogPositive
    q11EdgeS001G032082F04LogDown_exact q11EdgeS001G032082F04LogUp_exact q11EdgeS001G032082F04LogY_exact q11EdgeS001G032082F04LogH0_exact q11EdgeS001G032082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F04LogDown = N3.frac (817856091497) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G032082F04LogUp = N3.frac (408928045749) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G032082F04LogY = N3.frac (-281655536279) (1917367719273) := rfl
  have hBridge7 : q11EdgeS001G032082F04LogH0 = N3.frac (260416372937410760879188086051416330666604243860457692096176710567796244956875039241540083105510410773057049963188243810126028) (258532319632855965231333681075417025704503654513226598200868778365418877625071801425153533424641940339519530344690451811654865) := rfl
  have hBridge8 : q11EdgeS001G032082F04LogP6 = N3.frac (249241012503001363512941067656961680315593665359357087470956541358550910891488647195819352480749228518607372545440355780958267917289459041) (2468680780813717536050582215084797891911903713230413750786235020802169942493935066698257754400135943797528055796251995799721481302601305700549332321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (817856091497 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 817856091496 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G032082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1917367719273 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1917367719272 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-281655536279 : Int) * 1 < (0 : Int) * 1917367719273 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281655536278 rfl
  have hBridge16 : q11EdgeS001G032082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G032082F04LogY) = N3.frac (281655536279) (1917367719273) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-281655536279) (1917367719273))
  have hInt18 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (258532319632855965231333681075417025704503654513226598200868778365418877625071801425153533424641940339519530344690451811654865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (495701524052807282770915245919599904482397388098518835604640134701656918365283410701412181396262890165445897165639247135292599464884713145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-281655536279 : Int) * (260416372937410760879188086051416330666604243860457692096176710567796244956875039241540083105510410773057049963188243810126028 : Int) * (495701524052807282770915245919599904482397388098518835604640134701656918365283410701412181396262890165445897165639247135292599464884713145 : Int) = (-73347713175518490357133153906919266181400811860374504509739311060522817960531088405565141520956762486302962371643482018969248666916169812 : Int) * 1917367719273 * 258532319632855965231333681075417025704503654513226598200868778365418877625071801425153533424641940339519530344690451811654865 := rfl
  have hBridge22 : (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogH0) = N3.frac (-73347713175518490357133153906919266181400811860374504509739311060522817960531088405565141520956762486302962371643482018969248666916169812) (495701524052807282770915245919599904482397388098518835604640134701656918365283410701412181396262890165445897165639247135292599464884713145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (495701524052807282770915245919599904482397388098518835604640134701656918365283410701412181396262890165445897165639247135292599464884713145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (495701524052807282770915245919599904482397388098518835604640134701656918365283410701412181396262890165445897165639247135292599464884713145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-73347713175518490357133153906919266181400811860374504509739311060522817960531088405565141520956762486302962371643482018969248666916169812 : Int) * (495701524052807282770915245919599904482397388098518835604640134701656918365283410701412181396262890165445897165639247135292599464884713145 : Int) = (-146695426351036980714266307813838532362801623720749009019478622121045635921062176811130283041913524972605924743286964037938497333832339624 : Int) * 1 * 495701524052807282770915245919599904482397388098518835604640134701656918365283410701412181396262890165445897165639247135292599464884713145 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogH0)) = N3.frac (-146695426351036980714266307813838532362801623720749009019478622121045635921062176811130283041913524972605924743286964037938497333832339624) (495701524052807282770915245919599904482397388098518835604640134701656918365283410701412181396262890165445897165639247135292599464884713145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2468680780813717536050582215084797891911903713230413750786235020802169942493935066698257754400135943797528055796251995799721481302601305700549332321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4733368838321886409169749977700915270309285196076178248483140852398016293568949844470195605036875234800215678837289577168086352293793778673094126815538713522633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (281655536279 : Int) * (249241012503001363512941067656961680315593665359357087470956541358550910891488647195819352480749228518607372545440355780958267917289459041 : Int) * (4733368838321886409169749977700915270309285196076178248483140852398016293568949844470195605036875234800215678837289577168086352293793778673094126815538713522633 : Int) = (70200111039253793137305639767444364077041491783044985722291776493445700029466176902578729249771952982123880244529144703694358806763123002266660048439 : Int) * 1917367719273 * 2468680780813717536050582215084797891911903713230413750786235020802169942493935066698257754400135943797528055796251995799721481302601305700549332321 := rfl
  have hBridge32 : ((-q11EdgeS001G032082F04LogY) * q11EdgeS001G032082F04LogP6) = N3.frac (70200111039253793137305639767444364077041491783044985722291776493445700029466176902578729249771952982123880244529144703694358806763123002266660048439) (4733368838321886409169749977700915270309285196076178248483140852398016293568949844470195605036875234800215678837289577168086352293793778673094126815538713522633) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1917367719273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-281655536279 : Int) * (-281655536279 : Int) * (3676298970910145735648529 : Int) = (79329841116611085165841 : Int) * 1917367719273 * 1917367719273 := rfl
  have hBridge37 : (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogY) = N3.frac (79329841116611085165841) (3676298970910145735648529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G032082F04LogY ^ 2) = (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogY) := pow_two q11EdgeS001G032082F04LogY
  have hBridge39 : (q11EdgeS001G032082F04LogY ^ 2) = N3.frac (79329841116611085165841) (3676298970910145735648529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3676298970910145735648529 - (79329841116611085165841 : Int) * 1) * (3676298970910145735648529 : Int) = (3596969129793534650482688 : Int) * 1 * 3676298970910145735648529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G032082F04LogY ^ 2)) = N3.frac (3596969129793534650482688) (3676298970910145735648529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4733368838321886409169749977700915270309285196076178248483140852398016293568949844470195605036875234800215678837289577168086352293793778673094126815538713522633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3676298970910145735648529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4631228778206636617003469881925492919509437157055887645494515204864143033496005943124038886391062391449583951931786663703634929533008377173462579458114926411776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3596969129793534650482688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (70200111039253793137305639767444364077041491783044985722291776493445700029466176902578729249771952982123880244529144703694358806763123002266660048439 : Int) * 3676298970910145735648529 * (4631228778206636617003469881925492919509437157055887645494515204864143033496005943124038886391062391449583951931786663703634929533008377173462579458114926411776 : Int) = (70200111039253793137305639767444364077041491783044985722291776493445700029466176902578729249771952982123880244529144703694358806763123002266660048439 : Int) * 4733368838321886409169749977700915270309285196076178248483140852398016293568949844470195605036875234800215678837289577168086352293793778673094126815538713522633 * (3596969129793534650482688 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G032082F04LogY) * q11EdgeS001G032082F04LogP6) / ((1 : Rat) - (q11EdgeS001G032082F04LogY ^ 2))) = N3.frac (70200111039253793137305639767444364077041491783044985722291776493445700029466176902578729249771952982123880244529144703694358806763123002266660048439) (4631228778206636617003469881925492919509437157055887645494515204864143033496005943124038886391062391449583951931786663703634929533008377173462579458114926411776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4631228778206636617003469881925492919509437157055887645494515204864143033496005943124038886391062391449583951931786663703634929533008377173462579458114926411776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2315614389103318308501734940962746459754718578527943822747257602432071516748002971562019443195531195724791975965893331851817464766504188586731289729057463205888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (70200111039253793137305639767444364077041491783044985722291776493445700029466176902578729249771952982123880244529144703694358806763123002266660048439 : Int) * (2315614389103318308501734940962746459754718578527943822747257602432071516748002971562019443195531195724791975965893331851817464766504188586731289729057463205888 : Int) = (70200111039253793137305639767444364077041491783044985722291776493445700029466176902578729249771952982123880244529144703694358806763123002266660048439 : Int) * 1 * 4631228778206636617003469881925492919509437157055887645494515204864143033496005943124038886391062391449583951931786663703634929533008377173462579458114926411776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G032082F04LogY) * q11EdgeS001G032082F04LogP6) / ((1 : Rat) - (q11EdgeS001G032082F04LogY ^ 2)))) = N3.frac (70200111039253793137305639767444364077041491783044985722291776493445700029466176902578729249771952982123880244529144703694358806763123002266660048439) (2315614389103318308501734940962746459754718578527943822747257602432071516748002971562019443195531195724791975965893331851817464766504188586731289729057463205888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G032082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G032082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G032082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G032082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((408928045749 : Int) * 1099511627776 - (817856091497 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G032082F04LogUp - q11EdgeS001G032082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (817856091497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (817856091497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (817856091497 : Int) = (1 : Int) * 1099511627776 * (817856091497 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G032082F04LogUp - q11EdgeS001G032082F04LogDown) / q11EdgeS001G032082F04LogDown) = N3.frac (1) (817856091497) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (495701524052807282770915245919599904482397388098518835604640134701656918365283410701412181396262890165445897165639247135292599464884713145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2315614389103318308501734940962746459754718578527943822747257602432071516748002971562019443195531195724791975965893331851817464766504188586731289729057463205888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (891511539804777548773167952270657387005566652733258371757694176936347533947981144051377485630279510354044910746868932762949723935104112605891546545687123334266880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-146695426351036980714266307813838532362801623720749009019478622121045635921062176811130283041913524972605924743286964037938497333832339624 : Int) * 2315614389103318308501734940962746459754718578527943822747257602432071516748002971562019443195531195724791975965893331851817464766504188586731289729057463205888 - (70200111039253793137305639767444364077041491783044985722291776493445700029466176902578729249771952982123880244529144703694358806763123002266660048439 : Int) * 495701524052807282770915245919599904482397388098518835604640134701656918365283410701412181396262890165445897165639247135292599464884713145) * (891511539804777548773167952270657387005566652733258371757694176936347533947981144051377485630279510354044910746868932762949723935104112605891546545687123334266880 : Int) = (-263829460060317563071844364694797712622725714667502901940582027605831015380543811695437512964652414597517562105337052520976585296092099735726054195515082092863671 : Int) * 495701524052807282770915245919599904482397388098518835604640134701656918365283410701412181396262890165445897165639247135292599464884713145 * 2315614389103318308501734940962746459754718578527943822747257602432071516748002971562019443195531195724791975965893331851817464766504188586731289729057463205888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082F04LogY) * q11EdgeS001G032082F04LogP6) / ((1 : Rat) - (q11EdgeS001G032082F04LogY ^ 2))))) = N3.frac (-263829460060317563071844364694797712622725714667502901940582027605831015380543811695437512964652414597517562105337052520976585296092099735726054195515082092863671) (891511539804777548773167952270657387005566652733258371757694176936347533947981144051377485630279510354044910746868932762949723935104112605891546545687123334266880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G032082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (891511539804777548773167952270657387005566652733258371757694176936347533947981144051377485630279510354044910746868932762949723935104112605891546545687123334266880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (85021165829160456540409846522393931103283562920881116081017892545351746935651888280046223223712874446300974917113202358527157205114756832684664396828377088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-263829460060317563071844364694797712622725714667502901940582027605831015380543811695437512964652414597517562105337052520976585296092099735726054195515082092863671 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 891511539804777548773167952270657387005566652733258371757694176936347533947981144051377485630279510354044910746868932762949723935104112605891546545687123334266880) * (85021165829160456540409846522393931103283562920881116081017892545351746935651888280046223223712874446300974917113202358527157205114756832684664396828377088000000000000000000000 : Int) = (328432350297327472468722557824875345359873441026501989405411742316444116676896491863342499012569567442177831353785697128155776137127888060957968331877370392027725529676690391801 : Int) * 891511539804777548773167952270657387005566652733258371757694176936347533947981144051377485630279510354044910746868932762949723935104112605891546545687123334266880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082F04LogY) * q11EdgeS001G032082F04LogP6) / ((1 : Rat) - (q11EdgeS001G032082F04LogY ^ 2))))) + ((q11EdgeS001G032082F04LogK : Rat) * L2.lo)) = N3.frac (328432350297327472468722557824875345359873441026501989405411742316444116676896491863342499012569567442177831353785697128155776137127888060957968331877370392027725529676690391801) (85021165829160456540409846522393931103283562920881116081017892545351746935651888280046223223712874446300974917113202358527157205114756832684664396828377088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (495701524052807282770915245919599904482397388098518835604640134701656918365283410701412181396262890165445897165639247135292599464884713145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2315614389103318308501734940962746459754718578527943822747257602432071516748002971562019443195531195724791975965893331851817464766504188586731289729057463205888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (297170513268259182924389317423552462335188884244419457252564725645449177982660381350459161876759836784681636915622977587649907978368037535297182181895707778088960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-146695426351036980714266307813838532362801623720749009019478622121045635921062176811130283041913524972605924743286964037938497333832339624 : Int) * 2315614389103318308501734940962746459754718578527943822747257602432071516748002971562019443195531195724791975965893331851817464766504188586731289729057463205888 + (70200111039253793137305639767444364077041491783044985722291776493445700029466176902578729249771952982123880244529144703694358806763123002266660048439 : Int) * 495701524052807282770915245919599904482397388098518835604640134701656918365283410701412181396262890165445897165639247135292599464884713145) * (297170513268259182924389317423552462335188884244419457252564725645449177982660381350459161876759836784681636915622977587649907978368037535297182181895707778088960 : Int) = (-87943153335421159190539647993024123333931184776060317755879129533222115826863540890916185583222264358397719436367221577563047958082481151506149827923251285188547 : Int) * 495701524052807282770915245919599904482397388098518835604640134701656918365283410701412181396262890165445897165639247135292599464884713145 * 2315614389103318308501734940962746459754718578527943822747257602432071516748002971562019443195531195724791975965893331851817464766504188586731289729057463205888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082F04LogY) * q11EdgeS001G032082F04LogP6) / ((1 : Rat) - (q11EdgeS001G032082F04LogY ^ 2))))) = N3.frac (-87943153335421159190539647993024123333931184776060317755879129533222115826863540890916185583222264358397719436367221577563047958082481151506149827923251285188547) (297170513268259182924389317423552462335188884244419457252564725645449177982660381350459161876759836784681636915622977587649907978368037535297182181895707778088960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (297170513268259182924389317423552462335188884244419457252564725645449177982660381350459161876759836784681636915622977587649907978368037535297182181895707778088960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (817856091497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (297170513268259182924389317423552462335188884244419457252564725645449177982660381350459161876759836784681636915622977587649907978368037535297182181895707778088960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-87943153335421159190539647993024123333931184776060317755879129533222115826863540890916185583222264358397719436367221577563047958082481151506149827923251285188547 : Int) * 817856091497 + (1 : Int) * 297170513268259182924389317423552462335188884244419457252564725645449177982660381350459161876759836784681636915622977587649907978368037535297182181895707778088960) * (297170513268259182924389317423552462335188884244419457252564725645449177982660381350459161876759836784681636915622977587649907978368037535297182181895707778088960 : Int) = (-87943153335057806130804750558316205639430921687393587841927734030295279813740528422625449108643678461418439439801200430668746149206936677549028642921759435644867 : Int) * 297170513268259182924389317423552462335188884244419457252564725645449177982660381350459161876759836784681636915622977587649907978368037535297182181895707778088960 * 817856091497 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082F04LogY) * q11EdgeS001G032082F04LogP6) / ((1 : Rat) - (q11EdgeS001G032082F04LogY ^ 2))))) + ((q11EdgeS001G032082F04LogUp - q11EdgeS001G032082F04LogDown) / q11EdgeS001G032082F04LogDown)) = N3.frac (-87943153335057806130804750558316205639430921687393587841927734030295279813740528422625449108643678461418439439801200430668746149206936677549028642921759435644867) (297170513268259182924389317423552462335188884244419457252564725645449177982660381350459161876759836784681636915622977587649907978368037535297182181895707778088960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G032082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (297170513268259182924389317423552462335188884244419457252564725645449177982660381350459161876759836784681636915622977587649907978368037535297182181895707778088960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (28340388609720152180136615507464643701094520973627038693672630848450582311883962760015407741237624815433658305704400786175719068371585610894888132276125696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-87943153335057806130804750558316205639430921687393587841927734030295279813740528422625449108643678461418439439801200430668746149206936677549028642921759435644867 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 297170513268259182924389317423552462335188884244419457252564725645449177982660381350459161876759836784681636915622977587649907978368037535297182181895707778088960) * (28340388609720152180136615507464643701094520973627038693672630848450582311883962760015407741237624815433658305704400786175719068371585610894888132276125696000000000000000000000 : Int) = (109477450100862142639109656975950961505820544252300249200328904995709158168023508390113242253890060856503204523594762160289297978102449633716815078291158161909518640179213707693 : Int) * 297170513268259182924389317423552462335188884244419457252564725645449177982660381350459161876759836784681636915622977587649907978368037535297182181895707778088960 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082F04LogY) * q11EdgeS001G032082F04LogP6) / ((1 : Rat) - (q11EdgeS001G032082F04LogY ^ 2))))) + ((q11EdgeS001G032082F04LogUp - q11EdgeS001G032082F04LogDown) / q11EdgeS001G032082F04LogDown)) + ((q11EdgeS001G032082F04LogK : Rat) * L2.hi)) = N3.frac (109477450100862142639109656975950961505820544252300249200328904995709158168023508390113242253890060856503204523594762160289297978102449633716815078291158161909518640179213707693) (28340388609720152180136615507464643701094520973627038693672630848450582311883962760015407741237624815433658305704400786175719068371585610894888132276125696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (85021165829160456540409846522393931103283562920881116081017892545351746935651888280046223223712874446300974917113202358527157205114756832684664396828377088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4247356344364 : Int) * 85021165829160456540409846522393931103283562920881116081017892545351746935651888280046223223712874446300974917113202358527157205114756832684664396828377088000000000000000000000 ≤ (328432350297327472468722557824875345359873441026501989405411742316444116676896491863342499012569567442177831353785697128155776137127888060957968331877370392027725529676690391801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3577193948504633693591448142864531876747366734081044357168674421286274116788277096204015385740664223332515770196591496784687406684710023188165370296218425769647693496714264576 rfl
  have hInt115 : (328432350297327472468722557824875345359873441026501989405411742316444116676896491863342499012569567442177831353785697128155776137127888060957968331877370392027725529676690391801 : Int) * 1099511627776 < ((4247356344364 : Int)+1) * 85021165829160456540409846522393931103283562920881116081017892545351746935651888280046223223712874446300974917113202358527157205114756832684664396828377088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81443971880655822846818398379529399226536196186800071723849218124065472818863611183842207837972210222968459146916610861742469798430046809496499026532158662230352306503285735423 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082F04LogY) * q11EdgeS001G032082F04LogP6) / ((1 : Rat) - (q11EdgeS001G032082F04LogY ^ 2))))) + ((q11EdgeS001G032082F04LogK : Rat) * L2.lo))) = N3.frac (4247356344364) 1099511627776 := root129_rdn_cert (4247356344364 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (28340388609720152180136615507464643701094520973627038693672630848450582311883962760015407741237624815433658305704400786175719068371585610894888132276125696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4247356344433 : Int)-1) * 28340388609720152180136615507464643701094520973627038693672630848450582311883962760015407741237624815433658305704400786175719068371585610894888132276125696000000000000000000000 < (109477450100862142639109656975950961505820544252300249200328904995709158168023508390113242253890060856503204523594762160289297978102449633716815078291158161909518640179213707693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1473527754765056851083692048883229540195284433274637412574913388986443302740695728691564942907524968705085900927223537995469150986710054386883279101275820061300105302683680767 rfl
  have hInt119 : (109477450100862142639109656975950961505820544252300249200328904995709158168023508390113242253890060856503204523594762160289297978102449633716815078291158161909518640179213707693 : Int) * 1099511627776 ≤ (4247356344433 : Int) * 28340388609720152180136615507464643701094520973627038693672630848450582311883962760015407741237624815433658305704400786175719068371585610894888132276125696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26866860854955095329052923458581414160899236540352401281097717459464139009143267031323842798330099846728572404777177248180249917384875556508004853174849875938699894697316319232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082F04LogY) * q11EdgeS001G032082F04LogP6) / ((1 : Rat) - (q11EdgeS001G032082F04LogY ^ 2))))) + ((q11EdgeS001G032082F04LogUp - q11EdgeS001G032082F04LogDown) / q11EdgeS001G032082F04LogDown)) + ((q11EdgeS001G032082F04LogK : Rat) * L2.hi))) = N3.frac (4247356344433) 1099511627776 := root129_rup_cert (4247356344433 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G032082F04LogPositive.lo = N3.frac (1061839086091) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G032082F04LogPositive.hi = N3.frac (4247356344433) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4247356344364 : Int) * 274877906944 = (1061839086091 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082F04LogY) * q11EdgeS001G032082F04LogP6) / ((1 : Rat) - (q11EdgeS001G032082F04LogY ^ 2))))) + ((q11EdgeS001G032082F04LogK : Rat) * L2.lo))) = q11EdgeS001G032082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4247356344433 : Int) * 1099511627776 = (4247356344433 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G032082F04LogY * q11EdgeS001G032082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082F04LogY) * q11EdgeS001G032082F04LogP6) / ((1 : Rat) - (q11EdgeS001G032082F04LogY ^ 2))))) + ((q11EdgeS001G032082F04LogUp - q11EdgeS001G032082F04LogDown) / q11EdgeS001G032082F04LogDown)) + ((q11EdgeS001G032082F04LogK : Rat) * L2.hi))) = q11EdgeS001G032082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G032082F04LogValue : QI := ⟨((1061839086091 : Rat) / 274877906944), ((4247356344433 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G032082F04LogValue_exact : logI q11EdgeS001G032082F04LogArgument = q11EdgeS001G032082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G032082F04LogArgument q11EdgeS001G032082F04LogK q11EdgeS001G032082F04LogPositive q11EdgeS001G032082F04LogValue q11EdgeS001G032082F04LogK_exact q11EdgeS001G032082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F04LogArgument = N3.frac (1197523962572217294951041998072880585338432841) (25155165114707730163477834798061346025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25155165114707730163477834798061346025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25155165114707730163477834798061346024999999 rfl
  have hInt7 : (0 : Int) * 25155165114707730163477834798061346025000000 < (1197523962572217294951041998072880585338432841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197523962572217294951041998072880585338432840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G032082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082F04LogPositive.lo = N3.frac (1061839086091) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G032082F04LogPositive.hi = N3.frac (4247356344433) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G032082F04LogValue.lo = N3.frac (1061839086091) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G032082F04LogValue.hi = N3.frac (4247356344433) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1061839086091 : Int) * 274877906944 = (1061839086091 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G032082F04LogPositive.lo = q11EdgeS001G032082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4247356344433 : Int) * 1099511627776 = (4247356344433 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G032082F04LogPositive.hi = q11EdgeS001G032082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G032082F04AtanMagnitude : Rat := ((34599389318628415904029 : Rat) / 637354964050000000000)
def q11EdgeS001G032082F04AtanReduced : Rat := ((637354964050000000000 : Rat) / 34599389318628415904029)
def q11EdgeS001G032082F04AtanRatio : Rat := ((637354964050000000000 : Rat) / 34599389318628415904029)
def q11EdgeS001G032082F04AtanDown : Rat := ((10127045705 : Rat) / 549755813888)
def q11EdgeS001G032082F04AtanUp : Rat := ((20254091411 : Rat) / 1099511627776)
def q11EdgeS001G032082F04AtanIndex : Nat := 0
theorem q11EdgeS001G032082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G032082F04AtanArgument = q11EdgeS001G032082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G032082F04AtanArgument = N3.frac (34599389318628415904029) (637354964050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt5 : (0 : Int) * 637354964050000000000 ≤ (34599389318628415904029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34599389318628415904029 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G032082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G032082F04AtanMagnitude = N3.frac (34599389318628415904029) (637354964050000000000) := rfl
  have hInt8 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34599389318628415904029 : Int) * 637354964050000000000 = (34599389318628415904029 : Int) * 637354964050000000000 := rfl
  have hBridge11 : q11EdgeS001G032082F04AtanArgument = q11EdgeS001G032082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G032082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G032082F04AtanMagnitude = q11EdgeS001G032082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G032082F04AtanMagnitude = N3.frac (34599389318628415904029) (637354964050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt5 : (1 : Int) * 637354964050000000000 < (34599389318628415904029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33962034354578415904028 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G032082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34599389318628415904029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34599389318628415904029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 637354964050000000000 * (34599389318628415904029 : Int) = (637354964050000000000 : Int) * 1 * (34599389318628415904029 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G032082F04AtanMagnitude) = N3.frac (637354964050000000000) (34599389318628415904029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G032082F04AtanReduced = N3.frac (637354964050000000000) (34599389318628415904029) := rfl
  have hInt14 : (34599389318628415904029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34599389318628415904029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (637354964050000000000 : Int) * 34599389318628415904029 = (637354964050000000000 : Int) * 34599389318628415904029 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G032082F04AtanMagnitude) = q11EdgeS001G032082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G032082F04AtanIndex_exact : atIdx q11EdgeS001G032082F04AtanReduced = q11EdgeS001G032082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G032082F04AtanReduced = N3.frac (637354964050000000000) (34599389318628415904029) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34599389318628415904029 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34599389318628415904028 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (637354964050000000000 : Int) * 8 < (1 : Int) * 34599389318628415904029 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29500549606228415904028 rfl
  have hBridge13 : q11EdgeS001G032082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G032082F04AtanIndex]
theorem q11EdgeS001G032082F04AtanRatio_exact : (q11EdgeS001G032082F04AtanReduced - (q11EdgeS001G032082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G032082F04AtanReduced * ((q11EdgeS001G032082F04AtanIndex : Rat) / 4)) = q11EdgeS001G032082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G032082F04AtanReduced = N3.frac (637354964050000000000) (34599389318628415904029) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G032082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G032082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G032082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G032082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34599389318628415904029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34599389318628415904029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((637354964050000000000 : Int) * 1 - (0 : Int) * 34599389318628415904029) * (34599389318628415904029 : Int) = (637354964050000000000 : Int) * 34599389318628415904029 * 1 := rfl
  have hBridge16 : (q11EdgeS001G032082F04AtanReduced - ((q11EdgeS001G032082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (637354964050000000000) (34599389318628415904029) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34599389318628415904029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (637354964050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34599389318628415904029 * 1 := rfl
  have hBridge22 : (q11EdgeS001G032082F04AtanReduced * ((q11EdgeS001G032082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G032082F04AtanReduced * ((q11EdgeS001G032082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34599389318628415904029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34599389318628415904029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (637354964050000000000 : Int) * 1 * (34599389318628415904029 : Int) = (637354964050000000000 : Int) * 34599389318628415904029 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082F04AtanReduced - ((q11EdgeS001G032082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082F04AtanReduced * ((q11EdgeS001G032082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (637354964050000000000) (34599389318628415904029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G032082F04AtanRatio = N3.frac (637354964050000000000) (34599389318628415904029) := rfl
  have hInt35 : (34599389318628415904029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34599389318628415904029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (637354964050000000000 : Int) * 34599389318628415904029 = (637354964050000000000 : Int) * 34599389318628415904029 := rfl
  have hBridge38 : ((q11EdgeS001G032082F04AtanReduced - ((q11EdgeS001G032082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082F04AtanReduced * ((q11EdgeS001G032082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G032082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G032082F04AtanDown_exact : rdn q11EdgeS001G032082F04AtanRatio = q11EdgeS001G032082F04AtanDown := by
  have hBridge1 : q11EdgeS001G032082F04AtanRatio = N3.frac (637354964050000000000) (34599389318628415904029) := rfl
  have hInt2 : 0 < (34599389318628415904029 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (20254091410 : Int) * 34599389318628415904029 ≤ (637354964050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4051909909098846709110 rfl
  have hInt4 : (637354964050000000000 : Int) * 1099511627776 < ((20254091410 : Int)+1) * 34599389318628415904029 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30547479409529569194918 rfl
  have hBridge5 : (rdn q11EdgeS001G032082F04AtanRatio) = N3.frac (20254091410) 1099511627776 := root129_rdn_cert (20254091410 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082F04AtanDown = N3.frac (10127045705) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20254091410 : Int) * 549755813888 = (10127045705 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G032082F04AtanRatio) = q11EdgeS001G032082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G032082F04AtanUp_exact : rup q11EdgeS001G032082F04AtanRatio = q11EdgeS001G032082F04AtanUp := by
  have hBridge1 : q11EdgeS001G032082F04AtanRatio = N3.frac (637354964050000000000) (34599389318628415904029) := rfl
  have hInt2 : 0 < (34599389318628415904029 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((20254091411 : Int)-1) * 34599389318628415904029 < (637354964050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4051909909098846709109 rfl
  have hInt4 : (637354964050000000000 : Int) * 1099511627776 ≤ (20254091411 : Int) * 34599389318628415904029 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30547479409529569194919 rfl
  have hBridge5 : (rup q11EdgeS001G032082F04AtanRatio) = N3.frac (20254091411) 1099511627776 := root129_rup_cert (20254091411 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082F04AtanUp = N3.frac (20254091411) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20254091411 : Int) * 1099511627776 = (20254091411 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G032082F04AtanRatio) = q11EdgeS001G032082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G032082F04AtanH0 : Rat := ((249622878735621220264789802460962184718806098108634506343616120367215233682749011590823123076294319635946670909324117351 : Rat) / (99 * 2 ^ 390))
def q11EdgeS001G032082F04AtanH1 : Rat := ((275286032869351911611440873603771687552818342909831952557892080099036136709790302651531848938313 : Rat) / (99 * 2 ^ 312))
def q11EdgeS001G032082F04AtanH2 : Rat := ((2732429279767795953284901583586360631211709497643713169396090690412429091 : Rat) / (495 * 2 ^ 234))
def q11EdgeS001G032082F04AtanH3 : Rat := ((9040655354090867439847123638979422794554189415839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G032082F04AtanH4 : Rat := ((3323622990447829799918759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G032082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082F04AtanP1 : Rat := ((102557054711158947025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G032082F04AtanP2 : Rat := ((10517949471027649570999176633706756350625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G032082F04AtanP3 : Rat := ((1078689919349387963224218405551069463184772027688706700640625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G032082F04AtanP4 : Rat := ((110627261075090813422329098130639515963914651122474666513537214430398767937890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G032082F04AtanP5 : Rat := ((11345606066623753105479082452429593942848550989312016176490145981353139007413740431786377474619140625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G032082F04AtanP6 : Rat := ((1163571942105989108621886210290352332227776438977119416467328885130015646640470998995508145114767879101045459785400390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G032082F04AtanH6_exact : hsum (-q11EdgeS001G032082F04AtanDown ^ 2) 6 0 = q11EdgeS001G032082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G032082F04AtanDown = N3.frac (10127045705) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10127045705 : Int) * (10127045705 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (102557054711158947025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanDown) = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F04AtanDown ^ 2) = (q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanDown) := pow_two q11EdgeS001G032082F04AtanDown
  have hBridge8 : (q11EdgeS001G032082F04AtanDown ^ 2) = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F04AtanDown ^ 2)) = N3.frac (-102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G032082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G032082F04AtanH5_exact : hsum (-q11EdgeS001G032082F04AtanDown ^ 2) 5 1 = q11EdgeS001G032082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G032082F04AtanDown = N3.frac (10127045705) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10127045705 : Int) * (10127045705 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (102557054711158947025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanDown) = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F04AtanDown ^ 2) = (q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanDown) := pow_two q11EdgeS001G032082F04AtanDown
  have hBridge8 : (q11EdgeS001G032082F04AtanDown ^ 2) = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F04AtanDown ^ 2)) = N3.frac (-102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-102557054711158947025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F04AtanDown ^ 2)) * q11EdgeS001G032082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082F04AtanDown ^ 2)) * q11EdgeS001G032082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082F04AtanDown ^ 2)) * q11EdgeS001G032082F04AtanH6)) = q11EdgeS001G032082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F04AtanDown ^ 2) 5 0 q11EdgeS001G032082F04AtanH6 q11EdgeS001G032082F04AtanH5 q11EdgeS001G032082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ba68e261cf084681 : q11EdgeS001G032082F04AtanH4 = N3.frac (3323622990447829799918759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G032082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F04AtanH4_exact : hsum (-q11EdgeS001G032082F04AtanDown ^ 2) 4 2 = q11EdgeS001G032082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G032082F04AtanDown = N3.frac (10127045705) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10127045705 : Int) * (10127045705 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (102557054711158947025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanDown) = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F04AtanDown ^ 2) = (q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanDown) := pow_two q11EdgeS001G032082F04AtanDown
  have hBridge8 : (q11EdgeS001G032082F04AtanDown ^ 2) = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F04AtanDown ^ 2)) = N3.frac (-102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F04AtanH4 = N3.frac (3323622990447829799918759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ba68e261cf084681
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-102557054711158947025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-102557054711158947025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F04AtanDown ^ 2)) * q11EdgeS001G032082F04AtanH5) = N3.frac (-102557054711158947025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-102557054711158947025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323622990447829799918759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082F04AtanDown ^ 2)) * q11EdgeS001G032082F04AtanH5)) = N3.frac (3323622990447829799918759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323622990447829799918759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323622990447829799918759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082F04AtanDown ^ 2)) * q11EdgeS001G032082F04AtanH5)) = q11EdgeS001G032082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F04AtanDown ^ 2) 4 1 q11EdgeS001G032082F04AtanH5 q11EdgeS001G032082F04AtanH4 q11EdgeS001G032082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ca9e08344770fdba : q11EdgeS001G032082F04AtanH3 = N3.frac (9040655354090867439847123638979422794554189415839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G032082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F04AtanH3_exact : hsum (-q11EdgeS001G032082F04AtanDown ^ 2) 3 3 = q11EdgeS001G032082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G032082F04AtanDown = N3.frac (10127045705) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10127045705 : Int) * (10127045705 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (102557054711158947025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanDown) = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F04AtanDown ^ 2) = (q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanDown) := pow_two q11EdgeS001G032082F04AtanDown
  have hBridge8 : (q11EdgeS001G032082F04AtanDown ^ 2) = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F04AtanDown ^ 2)) = N3.frac (-102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F04AtanH3 = N3.frac (9040655354090867439847123638979422794554189415839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ca9e08344770fdba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F04AtanH4 = N3.frac (3323622990447829799918759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ba68e261cf084681
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-102557054711158947025 : Int) * (3323622990447829799918759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-340860984870623791168037636082627080984741975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F04AtanDown ^ 2)) * q11EdgeS001G032082F04AtanH4) = N3.frac (-340860984870623791168037636082627080984741975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-340860984870623791168037636082627080984741975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9040655354090867439847123638979422794554189415839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082F04AtanDown ^ 2)) * q11EdgeS001G032082F04AtanH4)) = N3.frac (9040655354090867439847123638979422794554189415839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9040655354090867439847123638979422794554189415839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9040655354090867439847123638979422794554189415839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082F04AtanDown ^ 2)) * q11EdgeS001G032082F04AtanH4)) = q11EdgeS001G032082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F04AtanDown ^ 2) 3 2 q11EdgeS001G032082F04AtanH4 q11EdgeS001G032082F04AtanH3 q11EdgeS001G032082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_67960365417d1409 : q11EdgeS001G032082F04AtanH2 = N3.frac (2732429279767795953284901583586360631211709497643713169396090690412429091) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G032082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F04AtanH2_exact : hsum (-q11EdgeS001G032082F04AtanDown ^ 2) 2 4 = q11EdgeS001G032082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G032082F04AtanDown = N3.frac (10127045705) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10127045705 : Int) * (10127045705 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (102557054711158947025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanDown) = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F04AtanDown ^ 2) = (q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanDown) := pow_two q11EdgeS001G032082F04AtanDown
  have hBridge8 : (q11EdgeS001G032082F04AtanDown ^ 2) = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F04AtanDown ^ 2)) = N3.frac (-102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F04AtanH2 = N3.frac (2732429279767795953284901583586360631211709497643713169396090690412429091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_67960365417d1409
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F04AtanH3 = N3.frac (9040655354090867439847123638979422794554189415839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ca9e08344770fdba
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-102557054711158947025 : Int) * (9040655354090867439847123638979422794554189415839 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-132454712253461307852347575068289591785931067151981289653780442418425 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F04AtanDown ^ 2)) * q11EdgeS001G032082F04AtanH3) = N3.frac (-132454712253461307852347575068289591785931067151981289653780442418425) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-132454712253461307852347575068289591785931067151981289653780442418425 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2732429279767795953284901583586360631211709497643713169396090690412429091 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082F04AtanDown ^ 2)) * q11EdgeS001G032082F04AtanH3)) = N3.frac (2732429279767795953284901583586360631211709497643713169396090690412429091) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2732429279767795953284901583586360631211709497643713169396090690412429091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2732429279767795953284901583586360631211709497643713169396090690412429091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082F04AtanDown ^ 2)) * q11EdgeS001G032082F04AtanH3)) = q11EdgeS001G032082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F04AtanDown ^ 2) 2 3 q11EdgeS001G032082F04AtanH3 q11EdgeS001G032082F04AtanH2 q11EdgeS001G032082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_49bd5aaeeec35730 : q11EdgeS001G032082F04AtanH1 = N3.frac (275286032869351911611440873603771687552818342909831952557892080099036136709790302651531848938313) (((99 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G032082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F04AtanH1_exact : hsum (-q11EdgeS001G032082F04AtanDown ^ 2) 1 5 = q11EdgeS001G032082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G032082F04AtanDown = N3.frac (10127045705) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10127045705 : Int) * (10127045705 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (102557054711158947025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanDown) = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F04AtanDown ^ 2) = (q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanDown) := pow_two q11EdgeS001G032082F04AtanDown
  have hBridge8 : (q11EdgeS001G032082F04AtanDown ^ 2) = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F04AtanDown ^ 2)) = N3.frac (-102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F04AtanH1 = N3.frac (275286032869351911611440873603771687552818342909831952557892080099036136709790302651531848938313) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_49bd5aaeeec35730
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F04AtanH2 = N3.frac (2732429279767795953284901583586360631211709497643713169396090690412429091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_67960365417d1409
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-102557054711158947025 : Int) * (2732429279767795953284901583586360631211709497643713169396090690412429091 : Int) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (-56045979827903697292393207147139720186536925205318568093752159296874816620393249865607580855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F04AtanDown ^ 2)) * q11EdgeS001G032082F04AtanH2) = N3.frac (-56045979827903697292393207147139720186536925205318568093752159296874816620393249865607580855) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 312 : Nat) : Int) + (-56045979827903697292393207147139720186536925205318568093752159296874816620393249865607580855 : Int) * 3) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (275286032869351911611440873603771687552818342909831952557892080099036136709790302651531848938313 : Int) * 3 * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082F04AtanDown ^ 2)) * q11EdgeS001G032082F04AtanH2)) = N3.frac (275286032869351911611440873603771687552818342909831952557892080099036136709790302651531848938313) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (275286032869351911611440873603771687552818342909831952557892080099036136709790302651531848938313 : Int) * ((99 * 2 ^ 312 : Nat) : Int) = (275286032869351911611440873603771687552818342909831952557892080099036136709790302651531848938313 : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082F04AtanDown ^ 2)) * q11EdgeS001G032082F04AtanH2)) = q11EdgeS001G032082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F04AtanDown ^ 2) 1 4 q11EdgeS001G032082F04AtanH2 q11EdgeS001G032082F04AtanH1 q11EdgeS001G032082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6ff16aa5bff41e72 : q11EdgeS001G032082F04AtanH0 = N3.frac (249622878735621220264789802460962184718806098108634506343616120367215233682749011590823123076294319635946670909324117351) (((99 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G032082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F04AtanH0_exact : hsum (-q11EdgeS001G032082F04AtanDown ^ 2) 0 6 = q11EdgeS001G032082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G032082F04AtanDown = N3.frac (10127045705) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10127045705 : Int) * (10127045705 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (102557054711158947025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanDown) = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F04AtanDown ^ 2) = (q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanDown) := pow_two q11EdgeS001G032082F04AtanDown
  have hBridge8 : (q11EdgeS001G032082F04AtanDown ^ 2) = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F04AtanDown ^ 2)) = N3.frac (-102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F04AtanH0 = N3.frac (249622878735621220264789802460962184718806098108634506343616120367215233682749011590823123076294319635946670909324117351) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6ff16aa5bff41e72
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F04AtanH1 = N3.frac (275286032869351911611440873603771687552818342909831952557892080099036136709790302651531848938313) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_49bd5aaeeec35730
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-102557054711158947025 : Int) * (275286032869351911611440873603771687552818342909831952557892080099036136709790302651531848938313 : Int) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (-28232524734200024210195613547752350179129909034563744504266642085659461457314843097667914656505864204124037259868825 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F04AtanDown ^ 2)) * q11EdgeS001G032082F04AtanH1) = N3.frac (-28232524734200024210195613547752350179129909034563744504266642085659461457314843097667914656505864204124037259868825) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 390 : Nat) : Int) + (-28232524734200024210195613547752350179129909034563744504266642085659461457314843097667914656505864204124037259868825 : Int) * 1) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (249622878735621220264789802460962184718806098108634506343616120367215233682749011590823123076294319635946670909324117351 : Int) * 1 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082F04AtanDown ^ 2)) * q11EdgeS001G032082F04AtanH1)) = N3.frac (249622878735621220264789802460962184718806098108634506343616120367215233682749011590823123076294319635946670909324117351) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (249622878735621220264789802460962184718806098108634506343616120367215233682749011590823123076294319635946670909324117351 : Int) * ((99 * 2 ^ 390 : Nat) : Int) = (249622878735621220264789802460962184718806098108634506343616120367215233682749011590823123076294319635946670909324117351 : Int) * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082F04AtanDown ^ 2)) * q11EdgeS001G032082F04AtanH1)) = q11EdgeS001G032082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F04AtanDown ^ 2) 0 5 q11EdgeS001G032082F04AtanH1 q11EdgeS001G032082F04AtanH0 q11EdgeS001G032082F04AtanH1_exact hBridge33
theorem q11EdgeS001G032082F04AtanP0_exact : (q11EdgeS001G032082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G032082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G032082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_257cb24b34132031 : q11EdgeS001G032082F04AtanP1 = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G032082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F04AtanP1_exact : (q11EdgeS001G032082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G032082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G032082F04AtanP1 = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_257cb24b34132031
  have hBridge2 : q11EdgeS001G032082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082F04AtanDown = N3.frac (10127045705) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10127045705 : Int) * (10127045705 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (102557054711158947025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanDown) = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F04AtanDown ^ 2) = (q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanDown) := pow_two q11EdgeS001G032082F04AtanDown
  have hBridge10 : (q11EdgeS001G032082F04AtanDown ^ 2) = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (102557054711158947025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (102557054711158947025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F04AtanP0 * (q11EdgeS001G032082F04AtanDown ^ 2)) = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102557054711158947025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (102557054711158947025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F04AtanP0 * (q11EdgeS001G032082F04AtanDown ^ 2)) = q11EdgeS001G032082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F04AtanDown ^ 2) 0 q11EdgeS001G032082F04AtanP0 q11EdgeS001G032082F04AtanP1 q11EdgeS001G032082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_480a5b257e6b7c88 : q11EdgeS001G032082F04AtanP2 = N3.frac (10517949471027649570999176633706756350625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G032082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F04AtanP2_exact : (q11EdgeS001G032082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G032082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G032082F04AtanP2 = N3.frac (10517949471027649570999176633706756350625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_480a5b257e6b7c88
  have hBridge2 : q11EdgeS001G032082F04AtanP1 = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_257cb24b34132031
  have hBridge3 : q11EdgeS001G032082F04AtanDown = N3.frac (10127045705) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10127045705 : Int) * (10127045705 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (102557054711158947025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanDown) = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F04AtanDown ^ 2) = (q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanDown) := pow_two q11EdgeS001G032082F04AtanDown
  have hBridge10 : (q11EdgeS001G032082F04AtanDown ^ 2) = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102557054711158947025 : Int) * (102557054711158947025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10517949471027649570999176633706756350625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F04AtanP1 * (q11EdgeS001G032082F04AtanDown ^ 2)) = N3.frac (10517949471027649570999176633706756350625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10517949471027649570999176633706756350625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10517949471027649570999176633706756350625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F04AtanP1 * (q11EdgeS001G032082F04AtanDown ^ 2)) = q11EdgeS001G032082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F04AtanDown ^ 2) 1 q11EdgeS001G032082F04AtanP1 q11EdgeS001G032082F04AtanP2 q11EdgeS001G032082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_803b4bb5b8d7e916 : q11EdgeS001G032082F04AtanP3 = N3.frac (1078689919349387963224218405551069463184772027688706700640625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G032082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F04AtanP3_exact : (q11EdgeS001G032082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G032082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G032082F04AtanP3 = N3.frac (1078689919349387963224218405551069463184772027688706700640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_803b4bb5b8d7e916
  have hBridge2 : q11EdgeS001G032082F04AtanP2 = N3.frac (10517949471027649570999176633706756350625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_480a5b257e6b7c88
  have hBridge3 : q11EdgeS001G032082F04AtanDown = N3.frac (10127045705) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10127045705 : Int) * (10127045705 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (102557054711158947025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanDown) = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F04AtanDown ^ 2) = (q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanDown) := pow_two q11EdgeS001G032082F04AtanDown
  have hBridge10 : (q11EdgeS001G032082F04AtanDown ^ 2) = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10517949471027649570999176633706756350625 : Int) * (102557054711158947025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1078689919349387963224218405551069463184772027688706700640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F04AtanP2 * (q11EdgeS001G032082F04AtanDown ^ 2)) = N3.frac (1078689919349387963224218405551069463184772027688706700640625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1078689919349387963224218405551069463184772027688706700640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1078689919349387963224218405551069463184772027688706700640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F04AtanP2 * (q11EdgeS001G032082F04AtanDown ^ 2)) = q11EdgeS001G032082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F04AtanDown ^ 2) 2 q11EdgeS001G032082F04AtanP2 q11EdgeS001G032082F04AtanP3 q11EdgeS001G032082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_75846dcde6a51a74 : q11EdgeS001G032082F04AtanP4 = N3.frac (110627261075090813422329098130639515963914651122474666513537214430398767937890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G032082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F04AtanP4_exact : (q11EdgeS001G032082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G032082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G032082F04AtanP4 = N3.frac (110627261075090813422329098130639515963914651122474666513537214430398767937890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_75846dcde6a51a74
  have hBridge2 : q11EdgeS001G032082F04AtanP3 = N3.frac (1078689919349387963224218405551069463184772027688706700640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_803b4bb5b8d7e916
  have hBridge3 : q11EdgeS001G032082F04AtanDown = N3.frac (10127045705) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10127045705 : Int) * (10127045705 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (102557054711158947025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanDown) = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F04AtanDown ^ 2) = (q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanDown) := pow_two q11EdgeS001G032082F04AtanDown
  have hBridge10 : (q11EdgeS001G032082F04AtanDown ^ 2) = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1078689919349387963224218405551069463184772027688706700640625 : Int) * (102557054711158947025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (110627261075090813422329098130639515963914651122474666513537214430398767937890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F04AtanP3 * (q11EdgeS001G032082F04AtanDown ^ 2)) = N3.frac (110627261075090813422329098130639515963914651122474666513537214430398767937890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110627261075090813422329098130639515963914651122474666513537214430398767937890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (110627261075090813422329098130639515963914651122474666513537214430398767937890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F04AtanP3 * (q11EdgeS001G032082F04AtanDown ^ 2)) = q11EdgeS001G032082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F04AtanDown ^ 2) 3 q11EdgeS001G032082F04AtanP3 q11EdgeS001G032082F04AtanP4 q11EdgeS001G032082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2b40533cb8b1d1a9 : q11EdgeS001G032082F04AtanP5 = N3.frac (11345606066623753105479082452429593942848550989312016176490145981353139007413740431786377474619140625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G032082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F04AtanP5_exact : (q11EdgeS001G032082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G032082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G032082F04AtanP5 = N3.frac (11345606066623753105479082452429593942848550989312016176490145981353139007413740431786377474619140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2b40533cb8b1d1a9
  have hBridge2 : q11EdgeS001G032082F04AtanP4 = N3.frac (110627261075090813422329098130639515963914651122474666513537214430398767937890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_75846dcde6a51a74
  have hBridge3 : q11EdgeS001G032082F04AtanDown = N3.frac (10127045705) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10127045705 : Int) * (10127045705 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (102557054711158947025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanDown) = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F04AtanDown ^ 2) = (q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanDown) := pow_two q11EdgeS001G032082F04AtanDown
  have hBridge10 : (q11EdgeS001G032082F04AtanDown ^ 2) = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (110627261075090813422329098130639515963914651122474666513537214430398767937890625 : Int) * (102557054711158947025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (11345606066623753105479082452429593942848550989312016176490145981353139007413740431786377474619140625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F04AtanP4 * (q11EdgeS001G032082F04AtanDown ^ 2)) = N3.frac (11345606066623753105479082452429593942848550989312016176490145981353139007413740431786377474619140625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11345606066623753105479082452429593942848550989312016176490145981353139007413740431786377474619140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (11345606066623753105479082452429593942848550989312016176490145981353139007413740431786377474619140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F04AtanP4 * (q11EdgeS001G032082F04AtanDown ^ 2)) = q11EdgeS001G032082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F04AtanDown ^ 2) 4 q11EdgeS001G032082F04AtanP4 q11EdgeS001G032082F04AtanP5 q11EdgeS001G032082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4be5ce472b795a16 : q11EdgeS001G032082F04AtanP6 = N3.frac (1163571942105989108621886210290352332227776438977119416467328885130015646640470998995508145114767879101045459785400390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G032082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F04AtanP6_exact : (q11EdgeS001G032082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G032082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G032082F04AtanP6 = N3.frac (1163571942105989108621886210290352332227776438977119416467328885130015646640470998995508145114767879101045459785400390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4be5ce472b795a16
  have hBridge2 : q11EdgeS001G032082F04AtanP5 = N3.frac (11345606066623753105479082452429593942848550989312016176490145981353139007413740431786377474619140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2b40533cb8b1d1a9
  have hBridge3 : q11EdgeS001G032082F04AtanDown = N3.frac (10127045705) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10127045705 : Int) * (10127045705 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (102557054711158947025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanDown) = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F04AtanDown ^ 2) = (q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanDown) := pow_two q11EdgeS001G032082F04AtanDown
  have hBridge10 : (q11EdgeS001G032082F04AtanDown ^ 2) = N3.frac (102557054711158947025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11345606066623753105479082452429593942848550989312016176490145981353139007413740431786377474619140625 : Int) * (102557054711158947025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1163571942105989108621886210290352332227776438977119416467328885130015646640470998995508145114767879101045459785400390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F04AtanP5 * (q11EdgeS001G032082F04AtanDown ^ 2)) = N3.frac (1163571942105989108621886210290352332227776438977119416467328885130015646640470998995508145114767879101045459785400390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1163571942105989108621886210290352332227776438977119416467328885130015646640470998995508145114767879101045459785400390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1163571942105989108621886210290352332227776438977119416467328885130015646640470998995508145114767879101045459785400390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F04AtanP5 * (q11EdgeS001G032082F04AtanDown ^ 2)) = q11EdgeS001G032082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F04AtanDown ^ 2) 5 q11EdgeS001G032082F04AtanP5 q11EdgeS001G032082F04AtanP6 q11EdgeS001G032082F04AtanP5_exact hBridge19
def q11EdgeS001G032082F04AtanSeries : QI := ⟨((9932307837876901538374607025777109243132946433171462031295744126056437039299756256276995789396372967294315371299559845120397463036043499642176441396654885 : Rat) / (1287 * 2 ^ 507)), ((9932307838367342259111398420103785144652393289434384993138156855877174947268458622258466663670681539816054110474012701837472786370269003637617555067210971 : Rat) / (1287 * 2 ^ 507))⟩
def q11EdgeS001G032082F04AtanShifted : QI := ⟨((9932307837876901538374607025777109243132946433171462031295744126056437039299756256276995789396372967294315371299559845120397463036043499642176441396654885 : Rat) / (1287 * 2 ^ 507)), ((9932307838367342259111398420103785144652393289434384993138156855877174947268458622258466663670681539816054110474012701837472786370269003637617555067210971 : Rat) / (1287 * 2 ^ 507))⟩
def q11EdgeS001G032082F04AtanPositive : QI := ⟨((79833239522897390886842185153863300718053654906961338913335870710605209443779051817648667689261796013993902052227187882234796383082519713793553525939055155396218156152853 : Rat) / (122737884521484375 * 2 ^ 507)), ((79833239522944162959007962147637578408656139700218659301323028193735234307381718653438814932732647045286625769804307098474641436499383554209919453019426150588761723963371 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS001G032082F04AtanValue : QI := ⟨((426714256315 : Rat) / 274877906944), ((853428512631 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_8acaca4652d8cf9a : q11EdgeS001G032082F04AtanSeries.lo = N3.frac (9932307837876901538374607025777109243132946433171462031295744126056437039299756256276995789396372967294315371299559845120397463036043499642176441396654885) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G032082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d19583cef74bc432 : q11EdgeS001G032082F04AtanSeries.hi = N3.frac (9932307838367342259111398420103785144652393289434384993138156855877174947268458622258466663670681539816054110474012701837472786370269003637617555067210971) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G032082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F04AtanSeries_exact : atser q11EdgeS001G032082F04AtanRatio = q11EdgeS001G032082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G032082F04AtanRatio q11EdgeS001G032082F04AtanDown q11EdgeS001G032082F04AtanUp q11EdgeS001G032082F04AtanH0 q11EdgeS001G032082F04AtanP6 q11EdgeS001G032082F04AtanSeries
    q11EdgeS001G032082F04AtanDown_exact q11EdgeS001G032082F04AtanUp_exact q11EdgeS001G032082F04AtanH0_exact q11EdgeS001G032082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F04AtanDown = N3.frac (10127045705) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G032082F04AtanUp = N3.frac (20254091411) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G032082F04AtanH0 = N3.frac (249622878735621220264789802460962184718806098108634506343616120367215233682749011590823123076294319635946670909324117351) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6ff16aa5bff41e72
  have hBridge7 : q11EdgeS001G032082F04AtanP6 = N3.frac (1163571942105989108621886210290352332227776438977119416467328885130015646640470998995508145114767879101045459785400390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4be5ce472b795a16
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (10127045705 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10127045705 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G032082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (10127045705 : Int) * (249622878735621220264789802460962184718806098108634506343616120367215233682749011590823123076294319635946670909324117351 : Int) * (((99 * 2 ^ 429 : Nat) : Int) : Int) = (2527942301969308709189398531740085522924001928578855700881912885933570055077454710423840525964472776985110897241319247072360527455 : Int) * 549755813888 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanH0) = N3.frac (2527942301969308709189398531740085522924001928578855700881912885933570055077454710423840525964472776985110897241319247072360527455) (((99 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10127045705 : Int) * (1163571942105989108621886210290352332227776438977119416467328885130015646640470998995508145114767879101045459785400390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (11783546238762965657246051214919639389024036468043431779807569258978363320893179509554520075277026782122201684529489247584228515625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanP6) = N3.frac (11783546238762965657246051214919639389024036468043431779807569258978363320893179509554520075277026782122201684529489247584228515625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11783546238762965657246051214919639389024036468043431779807569258978363320893179509554520075277026782122201684529489247584228515625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (11783546238762965657246051214919639389024036468043431779807569258978363320893179509554520075277026782122201684529489247584228515625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanP6) / (13 : Rat)) = N3.frac (11783546238762965657246051214919639389024036468043431779807569258978363320893179509554520075277026782122201684529489247584228515625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((2527942301969308709189398531740085522924001928578855700881912885933570055077454710423840525964472776985110897241319247072360527455 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (11783546238762965657246051214919639389024036468043431779807569258978363320893179509554520075277026782122201684529489247584228515625 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (9932307837876901538374607025777109243132946433171462031295744126056437039299756256276995789396372967294315371299559845120397463036043499642176441396654885 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanH0) - ((q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanP6) / (13 : Rat))) = N3.frac (9932307837876901538374607025777109243132946433171462031295744126056437039299756256276995789396372967294315371299559845120397463036043499642176441396654885) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((2527942301969308709189398531740085522924001928578855700881912885933570055077454710423840525964472776985110897241319247072360527455 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (11783546238762965657246051214919639389024036468043431779807569258978363320893179509554520075277026782122201684529489247584228515625 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (9932307837876901538376940167932384310333081151312016119894770885277109638792158154990273505333909816837207166274464696423257658969580338513198118642748635 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanH0) + ((q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanP6) / (13 : Rat))) = N3.frac (9932307837876901538376940167932384310333081151312016119894770885277109638792158154990273505333909816837207166274464696423257658969580338513198118642748635) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20254091411 : Int) * 549755813888 - (10127045705 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G032082F04AtanUp - q11EdgeS001G032082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((9932307837876901538376940167932384310333081151312016119894770885277109638792158154990273505333909816837207166274464696423257658969580338513198118642748635 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 507 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (9932307838367342259111398420103785144652393289434384993138156855877174947268458622258466663670681539816054110474012701837472786370269003637617555067210971 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanH0) + ((q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G032082F04AtanUp - q11EdgeS001G032082F04AtanDown)) = N3.frac (9932307838367342259111398420103785144652393289434384993138156855877174947268458622258466663670681539816054110474012701837472786370269003637617555067210971) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G032082F04AtanSeries.lo = N3.frac (9932307837876901538374607025777109243132946433171462031295744126056437039299756256276995789396372967294315371299559845120397463036043499642176441396654885) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8acaca4652d8cf9a
  have hBridge52 : q11EdgeS001G032082F04AtanSeries.hi = N3.frac (9932307838367342259111398420103785144652393289434384993138156855877174947268458622258466663670681539816054110474012701837472786370269003637617555067210971) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d19583cef74bc432
  have hInt53 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (9932307837876901538374607025777109243132946433171462031295744126056437039299756256276995789396372967294315371299559845120397463036043499642176441396654885 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (9932307837876901538374607025777109243132946433171462031295744126056437039299756256276995789396372967294315371299559845120397463036043499642176441396654885 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanH0) - ((q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanP6) / (13 : Rat))) = q11EdgeS001G032082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (9932307838367342259111398420103785144652393289434384993138156855877174947268458622258466663670681539816054110474012701837472786370269003637617555067210971 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (9932307838367342259111398420103785144652393289434384993138156855877174947268458622258466663670681539816054110474012701837472786370269003637617555067210971 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanH0) + ((q11EdgeS001G032082F04AtanDown * q11EdgeS001G032082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G032082F04AtanUp - q11EdgeS001G032082F04AtanDown)) = q11EdgeS001G032082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e92bb90c4b512742 : q11EdgeS001G032082F04AtanShifted.lo = N3.frac (9932307837876901538374607025777109243132946433171462031295744126056437039299756256276995789396372967294315371299559845120397463036043499642176441396654885) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G032082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_23fae25f013344f9 : q11EdgeS001G032082F04AtanShifted.hi = N3.frac (9932307838367342259111398420103785144652393289434384993138156855877174947268458622258466663670681539816054110474012701837472786370269003637617555067210971) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G032082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F04AtanShifted_exact : atanS q11EdgeS001G032082F04AtanReduced = q11EdgeS001G032082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G032082F04AtanReduced q11EdgeS001G032082F04AtanRatio q11EdgeS001G032082F04AtanIndex q11EdgeS001G032082F04AtanSeries q11EdgeS001G032082F04AtanShifted
    q11EdgeS001G032082F04AtanIndex_exact q11EdgeS001G032082F04AtanRatio_exact q11EdgeS001G032082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F04AtanSeries.lo = N3.frac (9932307837876901538374607025777109243132946433171462031295744126056437039299756256276995789396372967294315371299559845120397463036043499642176441396654885) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8acaca4652d8cf9a
  have hBridge5 : q11EdgeS001G032082F04AtanSeries.hi = N3.frac (9932307838367342259111398420103785144652393289434384993138156855877174947268458622258466663670681539816054110474012701837472786370269003637617555067210971) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d19583cef74bc432
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt8 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt9 : ((0 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (9932307837876901538374607025777109243132946433171462031295744126056437039299756256276995789396372967294315371299559845120397463036043499642176441396654885 : Int) * 1) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (9932307837876901538374607025777109243132946433171462031295744126056437039299756256276995789396372967294315371299559845120397463036043499642176441396654885 : Int) * 1 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G032082F04AtanSeries.lo) = N3.frac (9932307837876901538374607025777109243132946433171462031295744126056437039299756256276995789396372967294315371299559845120397463036043499642176441396654885) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt13 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt14 : ((0 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (9932307838367342259111398420103785144652393289434384993138156855877174947268458622258466663670681539816054110474012701837472786370269003637617555067210971 : Int) * 1) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (9932307838367342259111398420103785144652393289434384993138156855877174947268458622258466663670681539816054110474012701837472786370269003637617555067210971 : Int) * 1 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G032082F04AtanSeries.hi) = N3.frac (9932307838367342259111398420103785144652393289434384993138156855877174947268458622258466663670681539816054110474012701837472786370269003637617555067210971) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G032082F04AtanShifted.lo = N3.frac (9932307837876901538374607025777109243132946433171462031295744126056437039299756256276995789396372967294315371299559845120397463036043499642176441396654885) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e92bb90c4b512742
  have hBridge17 : q11EdgeS001G032082F04AtanShifted.hi = N3.frac (9932307838367342259111398420103785144652393289434384993138156855877174947268458622258466663670681539816054110474012701837472786370269003637617555067210971) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_23fae25f013344f9
  have hInt18 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt19 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt20 : (9932307837876901538374607025777109243132946433171462031295744126056437039299756256276995789396372967294315371299559845120397463036043499642176441396654885 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (9932307837876901538374607025777109243132946433171462031295744126056437039299756256276995789396372967294315371299559845120397463036043499642176441396654885 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G032082F04AtanSeries.lo) = q11EdgeS001G032082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt23 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt24 : (9932307838367342259111398420103785144652393289434384993138156855877174947268458622258466663670681539816054110474012701837472786370269003637617555067210971 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (9932307838367342259111398420103785144652393289434384993138156855877174947268458622258466663670681539816054110474012701837472786370269003637617555067210971 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G032082F04AtanSeries.hi) = q11EdgeS001G032082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G032082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8d10a06f00e870e1 : q11EdgeS001G032082F04AtanPositive.lo = N3.frac (79833239522897390886842185153863300718053654906961338913335870710605209443779051817648667689261796013993902052227187882234796383082519713793553525939055155396218156152853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G032082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cbe4c31f186f2d47 : q11EdgeS001G032082F04AtanPositive.hi = N3.frac (79833239522944162959007962147637578408656139700218659301323028193735234307381718653438814932732647045286625769804307098474641436499383554209919453019426150588761723963371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G032082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F04AtanPositive_exact : atanP q11EdgeS001G032082F04AtanMagnitude = q11EdgeS001G032082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G032082F04AtanMagnitude q11EdgeS001G032082F04AtanReduced q11EdgeS001G032082F04AtanShifted q11EdgeS001G032082F04AtanPositive
    q11EdgeS001G032082F04AtanReduced_exact q11EdgeS001G032082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F04AtanMagnitude = N3.frac (34599389318628415904029) (637354964050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt7 : (1 : Int) * 637354964050000000000 < (34599389318628415904029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33962034354578415904028 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G032082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G032082F04AtanShifted.lo = N3.frac (9932307837876901538374607025777109243132946433171462031295744126056437039299756256276995789396372967294315371299559845120397463036043499642176441396654885) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e92bb90c4b512742
  have hBridge24 : q11EdgeS001G032082F04AtanShifted.hi = N3.frac (9932307838367342259111398420103785144652393289434384993138156855877174947268458622258466663670681539816054110474012701837472786370269003637617555067210971) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_23fae25f013344f9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) - (9932307838367342259111398420103785144652393289434384993138156855877174947268458622258466663670681539816054110474012701837472786370269003637617555067210971 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (79833239522897390886842185153863300718053654906961338913335870710605209443779051817648667689261796013993902052227187882234796383082519713793553525939055155396218156152853 : Int) * 100000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082F04AtanShifted.hi) = N3.frac (79833239522897390886842185153863300718053654906961338913335870710605209443779051817648667689261796013993902052227187882234796383082519713793553525939055155396218156152853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) - (9932307837876901538374607025777109243132946433171462031295744126056437039299756256276995789396372967294315371299559845120397463036043499642176441396654885 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (79833239522944162959007962147637578408656139700218659301323028193735234307381718653438814932732647045286625769804307098474641436499383554209919453019426150588761723963371 : Int) * 200000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082F04AtanShifted.lo) = N3.frac (79833239522944162959007962147637578408656139700218659301323028193735234307381718653438814932732647045286625769804307098474641436499383554209919453019426150588761723963371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G032082F04AtanPositive.lo = N3.frac (79833239522897390886842185153863300718053654906961338913335870710605209443779051817648667689261796013993902052227187882234796383082519713793553525939055155396218156152853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d10a06f00e870e1
  have hBridge46 : q11EdgeS001G032082F04AtanPositive.hi = N3.frac (79833239522944162959007962147637578408656139700218659301323028193735234307381718653438814932732647045286625769804307098474641436499383554209919453019426150588761723963371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cbe4c31f186f2d47
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (79833239522897390886842185153863300718053654906961338913335870710605209443779051817648667689261796013993902052227187882234796383082519713793553525939055155396218156152853 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (79833239522897390886842185153863300718053654906961338913335870710605209443779051817648667689261796013993902052227187882234796383082519713793553525939055155396218156152853 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082F04AtanShifted.hi) = q11EdgeS001G032082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (79833239522944162959007962147637578408656139700218659301323028193735234307381718653438814932732647045286625769804307098474641436499383554209919453019426150588761723963371 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (79833239522944162959007962147637578408656139700218659301323028193735234307381718653438814932732647045286625769804307098474641436499383554209919453019426150588761723963371 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082F04AtanShifted.lo) = q11EdgeS001G032082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G032082F04AtanValue_exact : atanI q11EdgeS001G032082F04AtanArgument = q11EdgeS001G032082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G032082F04AtanArgument q11EdgeS001G032082F04AtanMagnitude q11EdgeS001G032082F04AtanPositive q11EdgeS001G032082F04AtanValue
    q11EdgeS001G032082F04AtanMagnitude_exact q11EdgeS001G032082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F04AtanArgument = N3.frac (34599389318628415904029) (637354964050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt7 : (0 : Int) * 637354964050000000000 ≤ (34599389318628415904029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34599389318628415904029 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G032082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082F04AtanPositive.lo = N3.frac (79833239522897390886842185153863300718053654906961338913335870710605209443779051817648667689261796013993902052227187882234796383082519713793553525939055155396218156152853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d10a06f00e870e1
  have hBridge10 : q11EdgeS001G032082F04AtanPositive.hi = N3.frac (79833239522944162959007962147637578408656139700218659301323028193735234307381718653438814932732647045286625769804307098474641436499383554209919453019426150588761723963371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cbe4c31f186f2d47
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1706857025260 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (79833239522897390886842185153863300718053654906961338913335870710605209443779051817648667689261796013993902052227187882234796383082519713793553525939055155396218156152853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 44955681337182538760759394160504013176978106006157401768927135621652942279550315160591567727097599784454836473400392910582041712988604363450574569204455106028751896444928 rfl
  have hInt13 : (79833239522897390886842185153863300718053654906961338913335870710605209443779051817648667689261796013993902052227187882234796383082519713793553525939055155396218156152853 : Int) * 1099511627776 < ((1706857025260 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6470755581302990862128485964216691277402000356848266981866272468431581597070975759022306892329141551643688459121211232348410059161719133371127274149144893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS001G032082F04AtanPositive.lo) = N3.frac (1706857025260) 1099511627776 := root129_rdn_cert (1706857025260 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1706857025262 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (79833239522944162959007962147637578408656139700218659301323028193735234307381718653438814932732647045286625769804307098474641436499383554209919453019426150588761723963371 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 44955681620147013282439395548763461907241168666863133477686624770689006717165115052332498532341826706216763801560157480049221805991478941230904827981503887170034410192895 rfl
  have hInt17 : (79833239522944162959007962147637578408656139700218659301323028193735234307381718653438814932732647045286625769804307098474641436499383554209919453019426150588761723963371 : Int) * 1099511627776 ≤ (1706857025262 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6470755298338516340448484575957242547138937696142535273106783319395517159456175867281376087084914629881761130961446662881229966158844555590797015372096112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS001G032082F04AtanPositive.hi) = N3.frac (1706857025262) 1099511627776 := root129_rup_cert (1706857025262 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G032082F04AtanValue.lo = N3.frac (426714256315) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G032082F04AtanValue.hi = N3.frac (853428512631) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1706857025260 : Int) * 274877906944 = (426714256315 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G032082F04AtanPositive.lo) = q11EdgeS001G032082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1706857025262 : Int) * 549755813888 = (853428512631 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G032082F04AtanPositive.hi) = q11EdgeS001G032082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G032082F04 : EV := ⟨⟨((7282118500717 : Rat) / 1099511627776), ((7282118500957 : Rat) / 1099511627776)⟩, ⟨((1061839086091 : Rat) / 549755813888), ((4247356344433 : Rat) / 2199023255552)⟩, ⟨((426714256315 : Rat) / 274877906944), ((853428512631 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G032082F04AtU_exact : edge q11EdgeS001G032082F04U q11EdgeS001G032082Y = q11EdgeS001G032082F04 := by
  refine q11Edge082_exact q11EdgeS001G032082F04U q11EdgeS001G032082Y q11EdgeS001G032082F04LogArgument q11EdgeS001G032082F04AtanArgument q11EdgeS001G032082F04LogValue q11EdgeS001G032082F04AtanValue q11EdgeS001G032082F04
    q11EdgeS001G032082F04LogArgument_exact q11EdgeS001G032082F04AtanArgument_exact q11EdgeS001G032082F04LogValue_exact q11EdgeS001G032082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F04U = N3.frac (34599389318628415904029) (5015492509685138605000) := rfl
  have hBridge5 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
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
  have hInt17 : 0 < (5015492509685138605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5015492509685138604999 rfl
  have hInt18 : (0 : Int) * 5015492509685138605000 ≤ (34599389318628415904029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34599389318628415904029 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G032082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003098501937027721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003098501937027720 rfl
  have hInt22 : (0 : Int) * 1003098501937027721 ≤ (127470992810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127470992810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G032082F04LogValue.lo = N3.frac (1061839086091) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G032082F04LogValue.hi = N3.frac (4247356344433) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1061839086091 : Int) * (549755813888 : Int) = (1061839086091 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F04LogValue.lo) = N3.frac (1061839086091) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4247356344433 : Int) * (2199023255552 : Int) = (4247356344433 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F04LogValue.hi) = N3.frac (4247356344433) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G032082F04AtanValue.lo = N3.frac (426714256315) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G032082F04AtanValue.hi = N3.frac (853428512631) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1061839086091 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (512083272203 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F04LogValue.lo) - (1 : Rat)) = N3.frac (512083272203) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2757296166711121096409863946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34599389318628415904029 : Int) * (512083272203 : Int) * (2757296166711121096409863946240000 : Int) = (17717768498508765799993576731405887 : Int) * 5015492509685138605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F04LogValue.lo) - (1 : Rat))) = N3.frac (17717768498508765799993576731405887) (2757296166711121096409863946240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2154137630243063356570206208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (127470992810000000 : Int) * (426714256315 : Int) * (2154137630243063356570206208 : Int) = (424950702333233297618359375 : Int) * 1003098501937027721 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G032082Y * q11EdgeS001G032082F04AtanValue.lo) = N3.frac (424950702333233297618359375) (2154137630243063356570206208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2757296166711121096409863946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2154137630243063356570206208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2757296166711121096409863946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((17717768498508765799993576731405887 : Int) * 2154137630243063356570206208 + (424950702333233297618359375 : Int) * 2757296166711121096409863946240000) * (2757296166711121096409863946240000 : Int) = (18261705397495304420945076731405887 : Int) * 2757296166711121096409863946240000 * 2154137630243063356570206208 := rfl
  have hBridge57 : ((q11EdgeS001G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F04AtanValue.lo)) = N3.frac (18261705397495304420945076731405887) (2757296166711121096409863946240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4247356344433 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2048333088881 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F04LogValue.hi) - (1 : Rat)) = N3.frac (2048333088881) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11029184666844484385639455784960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34599389318628415904029 : Int) * (2048333088881 : Int) * (11029184666844484385639455784960000 : Int) = (70871073996422421062959667623001549 : Int) * 5015492509685138605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F04LogValue.hi) - (1 : Rat))) = N3.frac (70871073996422421062959667623001549) (11029184666844484385639455784960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4308275260486126713140412416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (127470992810000000 : Int) * (853428512631 : Int) * (4308275260486126713140412416 : Int) = (849901404667462462368046875 : Int) * 1003098501937027721 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G032082Y * q11EdgeS001G032082F04AtanValue.hi) = N3.frac (849901404667462462368046875) (4308275260486126713140412416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11029184666844484385639455784960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4308275260486126713140412416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11029184666844484385639455784960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((70871073996422421062959667623001549 : Int) * 4308275260486126713140412416 + (849901404667462462368046875 : Int) * 11029184666844484385639455784960000) * (11029184666844484385639455784960000 : Int) = (73046821592371124966621867623001549 : Int) * 11029184666844484385639455784960000 * 4308275260486126713140412416 := rfl
  have hBridge77 : ((q11EdgeS001G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F04AtanValue.hi)) = N3.frac (73046821592371124966621867623001549) (11029184666844484385639455784960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2757296166711121096409863946240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7282118500717 : Int) * 2757296166711121096409863946240000 ≤ (18261705397495304420945076731405887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2706833751542773718126466865037312 rfl
  have hInt80 : (18261705397495304420945076731405887 : Int) * 1099511627776 < ((7282118500717 : Int)+1) * 2757296166711121096409863946240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50462415168347378283397081202687 rfl
  have hBridge81 : (rdn ((q11EdgeS001G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F04AtanValue.lo))) = N3.frac (7282118500717) 1099511627776 := root129_rdn_cert (7282118500717 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11029184666844484385639455784960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7282118500957 : Int)-1) * 11029184666844484385639455784960000 < (73046821592371124966621867623001549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2583046421180963783067549537665023 rfl
  have hInt84 : (73046821592371124966621867623001549 : Int) * 1099511627776 ≤ (7282118500957 : Int) * 11029184666844484385639455784960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8446138245663520602571906247294976 rfl
  have hBridge85 : (rup ((q11EdgeS001G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F04AtanValue.hi))) = N3.frac (7282118500957) 1099511627776 := root129_rup_cert (7282118500957 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G032082F04.g.lo = N3.frac (7282118500717) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7282118500717 : Int) * 1099511627776 = (7282118500717 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F04AtanValue.lo))) = q11EdgeS001G032082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G032082F04.g.hi = N3.frac (7282118500957) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7282118500957 : Int) * 1099511627776 = (7282118500957 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F04AtanValue.hi))) = q11EdgeS001G032082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G032082F04.l.lo = N3.frac (1061839086091) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1061839086091 : Int) * 549755813888 = (1061839086091 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F04LogValue.lo) = q11EdgeS001G032082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G032082F04.l.hi = N3.frac (4247356344433) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4247356344433 : Int) * 2199023255552 = (4247356344433 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F04LogValue.hi) = q11EdgeS001G032082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G032082F04.a.lo = N3.frac (426714256315) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (426714256315 : Int) * 274877906944 = (426714256315 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G032082F04AtanValue.lo = q11EdgeS001G032082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G032082F04.a.hi = N3.frac (853428512631) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (853428512631 : Int) * 549755813888 = (853428512631 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G032082F04AtanValue.hi = q11EdgeS001G032082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G032082F04_exact : edge (q11EdgeS001G032082X + frequencyEdge 4) q11EdgeS001G032082Y = q11EdgeS001G032082F04 := by
  rw [q11EdgeS001G032082F04U_exact]
  exact q11EdgeS001G032082F04AtU_exact

end Li2Lean.P0.Q11Data
end
