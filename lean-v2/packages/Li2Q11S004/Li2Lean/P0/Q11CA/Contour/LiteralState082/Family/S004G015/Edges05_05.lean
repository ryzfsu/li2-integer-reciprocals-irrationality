/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G015.Coordinates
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
def q11EdgeS004G015082P05U : Rat := ((3424494047295965837 : Rat) / 2747956663533002500)
def q11EdgeS004G015082P05LogArgument : Rat := ((15651917838384494962330754517171110569 : Rat) / 7551265824655431111825406665006250000)
def q11EdgeS004G015082P05AtanArgument : Rat := ((3424494047295965837 : Rat) / 1981100289843750000)
theorem q11EdgeS004G015082P05U_exact : q11EdgeS004G015082X - pinnedEdge 5 = q11EdgeS004G015082P05U := by
  have hBridge1 : q11EdgeS004G015082X = N3.frac (11657912255774686049) (5495913327066005000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2747956663533002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11657912255774686049 : Int) * 32 - (28 : Int) * 5495913327066005000) * (2747956663533002500 : Int) = (3424494047295965837 : Int) * 5495913327066005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G015082X - pinnedEdge 5) = N3.frac (3424494047295965837) (2747956663533002500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G015082P05U = N3.frac (3424494047295965837) (2747956663533002500) := rfl
  have hInt9 : (2747956663533002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2747956663533002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3424494047295965837 : Int) * 2747956663533002500 = (3424494047295965837 : Int) * 2747956663533002500 := rfl
  have hBridge12 : (q11EdgeS004G015082X - pinnedEdge 5) = q11EdgeS004G015082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G015082P05LogArgument_exact : q11EdgeS004G015082P05U ^ 2 + q11EdgeS004G015082Y ^ 2 = q11EdgeS004G015082P05LogArgument := by
  have hBridge1 : q11EdgeS004G015082P05U = N3.frac (3424494047295965837) (2747956663533002500) := rfl
  have hInt2 : (2747956663533002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2747956663533002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7551265824655431111825406665006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3424494047295965837 : Int) * (3424494047295965837 : Int) * (7551265824655431111825406665006250000 : Int) = (11727159479965504702931340454671110569 : Int) * 2747956663533002500 * 2747956663533002500 := rfl
  have hBridge6 : (q11EdgeS004G015082P05U * q11EdgeS004G015082P05U) = N3.frac (11727159479965504702931340454671110569) (7551265824655431111825406665006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P05U ^ 2) = (q11EdgeS004G015082P05U * q11EdgeS004G015082P05U) := pow_two q11EdgeS004G015082P05U
  have hBridge8 : (q11EdgeS004G015082P05U ^ 2) = N3.frac (11727159479965504702931340454671110569) (7551265824655431111825406665006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt10 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1208202531944868977892065066401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (792440115937500 : Int) * (792440115937500 : Int) * (1208202531944868977892065066401 : Int) = (627961337347038441503906250000 : Int) * 1099182665413201 * 1099182665413201 := rfl
  have hBridge14 : (q11EdgeS004G015082Y * q11EdgeS004G015082Y) = N3.frac (627961337347038441503906250000) (1208202531944868977892065066401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G015082Y ^ 2) = (q11EdgeS004G015082Y * q11EdgeS004G015082Y) := pow_two q11EdgeS004G015082Y
  have hBridge16 : (q11EdgeS004G015082Y ^ 2) = N3.frac (627961337347038441503906250000) (1208202531944868977892065066401) := hBridge15.trans hBridge14
  have hInt17 : (7551265824655431111825406665006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1208202531944868977892065066401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7551265824655431111825406665006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((11727159479965504702931340454671110569 : Int) * 1208202531944868977892065066401 + (627961337347038441503906250000 : Int) * 7551265824655431111825406665006250000) * (7551265824655431111825406665006250000 : Int) = (15651917838384494962330754517171110569 : Int) * 7551265824655431111825406665006250000 * 1208202531944868977892065066401 := rfl
  have hBridge21 : ((q11EdgeS004G015082P05U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = N3.frac (15651917838384494962330754517171110569) (7551265824655431111825406665006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G015082P05LogArgument = N3.frac (15651917838384494962330754517171110569) (7551265824655431111825406665006250000) := rfl
  have hInt23 : (7551265824655431111825406665006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7551265824655431111825406665006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15651917838384494962330754517171110569 : Int) * 7551265824655431111825406665006250000 = (15651917838384494962330754517171110569 : Int) * 7551265824655431111825406665006250000 := rfl
  have hBridge26 : ((q11EdgeS004G015082P05U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = q11EdgeS004G015082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G015082P05AtanArgument_exact : q11EdgeS004G015082P05U / q11EdgeS004G015082Y = q11EdgeS004G015082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G015082P05U = N3.frac (3424494047295965837) (2747956663533002500) := rfl
  have hBridge2 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt3 : (2747956663533002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1981100289843750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (792440115937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3424494047295965837 : Int) * 1099182665413201 * (1981100289843750000 : Int) = (3424494047295965837 : Int) * 2747956663533002500 * (792440115937500 : Int) := rfl
  have hBridge8 : (q11EdgeS004G015082P05U / q11EdgeS004G015082Y) = N3.frac (3424494047295965837) (1981100289843750000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G015082P05AtanArgument = N3.frac (3424494047295965837) (1981100289843750000) := rfl
  have hInt10 : (1981100289843750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1981100289843750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3424494047295965837 : Int) * 1981100289843750000 = (3424494047295965837 : Int) * 1981100289843750000 := rfl
  have hBridge13 : (q11EdgeS004G015082P05U / q11EdgeS004G015082Y) = q11EdgeS004G015082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G015082P05LogK : Int := 1
def q11EdgeS004G015082P05LogDown : Rat := ((1139508663839 : Rat) / 1099511627776)
def q11EdgeS004G015082P05LogUp : Rat := ((35609645745 : Rat) / 34359738368)
def q11EdgeS004G015082P05LogY : Rat := ((39997036063 : Rat) / 2239020291615)
theorem q11EdgeS004G015082P05LogK_exact : logRed q11EdgeS004G015082P05LogArgument = q11EdgeS004G015082P05LogK := by
  have hBridge1 : q11EdgeS004G015082P05LogArgument = N3.frac (15651917838384494962330754517171110569) (7551265824655431111825406665006250000) := rfl
  have hInt2 : (7551265824655431111825406665006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3235644849890458238631640020452511529 : Int) * 15651917838384494962330754517171110569 + (-6706696403048200692740123680773797313 : Int) * 7551265824655431111825406665006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G015082P05LogArgument.num = (15651917838384494962330754517171110569 : Int) ∧ q11EdgeS004G015082P05LogArgument.den = (7551265824655431111825406665006250000 : Nat) := N3.canonical hInt2 (3235644849890458238631640020452511529) (-6706696403048200692740123680773797313) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 123 ≤ 15651917838384494962330754517171110569 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (15651917838384494962330754517171110569 : Nat) < 2 ^ (123 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 15651917838384494962330754517171110569 = 123 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 122 ≤ 7551265824655431111825406665006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7551265824655431111825406665006250000 : Nat) < 2 ^ (122 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7551265824655431111825406665006250000 = 122 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (7551265824655431111825406665006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (15102531649310862223650813330012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15651917838384494962330754517171110569 : Int) * 1 * (15102531649310862223650813330012500000 : Int) = (15651917838384494962330754517171110569 : Int) * 7551265824655431111825406665006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G015082P05LogArgument / pow2z (1 : Int)) = N3.frac (15651917838384494962330754517171110569) (15102531649310862223650813330012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (15102531649310862223650813330012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15102531649310862223650813330012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (15651917838384494962330754517171110569 : Int) * 3 ≤ (4 : Int) * 15102531649310862223650813330012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13454373082089964007610989768536668293 rfl
  have hBridge42 : (q11EdgeS004G015082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (15102531649310862223650813330012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15102531649310862223650813330012499999 rfl
  have hInt45 : (2 : Int) * 15102531649310862223650813330012500000 ≤ (15651917838384494962330754517171110569 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16750690216531760439690636891488331707 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G015082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (123 : Int) - 122 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G015082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G015082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 15651917838384494962330754517171110569 : Int) - (Nat.log2 7551265824655431111825406665006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G015082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G015082P05LogDown_exact : rdn (q11EdgeS004G015082P05LogArgument / pow2z q11EdgeS004G015082P05LogK) = q11EdgeS004G015082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G015082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G015082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P05LogArgument = N3.frac (15651917838384494962330754517171110569) (7551265824655431111825406665006250000) := rfl
  have hInt10 : (7551265824655431111825406665006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15102531649310862223650813330012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15651917838384494962330754517171110569 : Int) * 1 * (15102531649310862223650813330012500000 : Int) = (15651917838384494962330754517171110569 : Int) * 7551265824655431111825406665006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P05LogArgument / pow2z q11EdgeS004G015082P05LogK) = N3.frac (15651917838384494962330754517171110569) (15102531649310862223650813330012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (15102531649310862223650813330012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1139508663839 : Int) * 15102531649310862223650813330012500000 ≤ (15651917838384494962330754517171110569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5917812570601019892918692274880064544 rfl
  have hInt18 : (15651917838384494962330754517171110569 : Int) * 1099511627776 < ((1139508663839 : Int)+1) * 15102531649310862223650813330012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9184719078709842330732121055132435455 rfl
  have hBridge19 : (rdn (q11EdgeS004G015082P05LogArgument / pow2z q11EdgeS004G015082P05LogK)) = N3.frac (1139508663839) 1099511627776 := root129_rdn_cert (1139508663839 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082P05LogDown = N3.frac (1139508663839) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1139508663839 : Int) * 1099511627776 = (1139508663839 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G015082P05LogArgument / pow2z q11EdgeS004G015082P05LogK)) = q11EdgeS004G015082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082P05LogUp_exact : rup (q11EdgeS004G015082P05LogArgument / pow2z q11EdgeS004G015082P05LogK) = q11EdgeS004G015082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G015082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G015082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P05LogArgument = N3.frac (15651917838384494962330754517171110569) (7551265824655431111825406665006250000) := rfl
  have hInt10 : (7551265824655431111825406665006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15102531649310862223650813330012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15651917838384494962330754517171110569 : Int) * 1 * (15102531649310862223650813330012500000 : Int) = (15651917838384494962330754517171110569 : Int) * 7551265824655431111825406665006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P05LogArgument / pow2z q11EdgeS004G015082P05LogK) = N3.frac (15651917838384494962330754517171110569) (15102531649310862223650813330012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (15102531649310862223650813330012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1139508663840 : Int)-1) * 15102531649310862223650813330012500000 < (15651917838384494962330754517171110569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5917812570601019892918692274880064543 rfl
  have hInt18 : (15651917838384494962330754517171110569 : Int) * 1099511627776 ≤ (1139508663840 : Int) * 15102531649310862223650813330012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9184719078709842330732121055132435456 rfl
  have hBridge19 : (rup (q11EdgeS004G015082P05LogArgument / pow2z q11EdgeS004G015082P05LogK)) = N3.frac (1139508663840) 1099511627776 := root129_rup_cert (1139508663840 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082P05LogUp = N3.frac (35609645745) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1139508663840 : Int) * 34359738368 = (35609645745 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G015082P05LogArgument / pow2z q11EdgeS004G015082P05LogK)) = q11EdgeS004G015082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082P05LogY_exact : logCoordinate q11EdgeS004G015082P05LogDown = q11EdgeS004G015082P05LogY := by
  have hBridge1 : q11EdgeS004G015082P05LogDown = N3.frac (1139508663839) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1139508663839 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (39997036063 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G015082P05LogDown - (1 : Rat)) = N3.frac (39997036063) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1139508663839 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2239020291615 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G015082P05LogDown + (1 : Rat)) = N3.frac (2239020291615) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39997036063 : Int) * 1099511627776 * (2239020291615 : Int) = (39997036063 : Int) * 1099511627776 * (2239020291615 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G015082P05LogDown - (1 : Rat)) / (q11EdgeS004G015082P05LogDown + (1 : Rat))) = N3.frac (39997036063) (2239020291615) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G015082P05LogDown = ((q11EdgeS004G015082P05LogDown - (1 : Rat)) / (q11EdgeS004G015082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G015082P05LogDown = N3.frac (39997036063) (2239020291615) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G015082P05LogY = N3.frac (39997036063) (2239020291615) := rfl
  have hInt23 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39997036063 : Int) * 2239020291615 = (39997036063 : Int) * 2239020291615 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G015082P05LogDown = q11EdgeS004G015082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G015082P05LogH0 : Rat := ((27094098965374171042514701268338818637416466722133755854247953773505438846868830717649511953938605799425747517390909239518652 : Rat) / 27091216726446004843672161966517947371136771489603055308294152921101631093833682890243369127066108033937113989779550751953125)
def q11EdgeS004G015082P05LogH1 : Rat := ((1801666321485282559584320609171243564999014471444683264718602436164504979215749803222009720146104983 : Rat) / 5403964055210922017752465904304896782627204002712693408895345585391214192366092256553295991676953125)
def q11EdgeS004G015082P05LogH2 : Rat := ((215638048388380127430217711168912813077123941868368543290807711742535166432 : Rat) / 1077944479381922632761831272524464251911416469857281831352094804501529953125)
def q11EdgeS004G015082P05LogH3 : Rat := ((30724873157971940436648883275560960966947959111103 : Rat) / 215020730848405249342138797147038571391872728233125)
def q11EdgeS004G015082P05LogH4 : Rat := ((680984301172164695496916 : Rat) / 6127258947655657336932275)
def q11EdgeS004G015082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082P05LogP1 : Rat := ((1599762893824922539969 : Rat) / 5013211866263719639308225)
def q11EdgeS004G015082P05LogP2 : Rat := ((2559241316459090387763928337582906402520961 : Rat) / 25132293216047366806224015250952560292556552650625)
def q11EdgeS004G015082P05LogP3 : Rat := ((4094179294414898802044753966329883856441341894184956452882790209 : Rat) / 125993510577107840192941317567794522950685041931370603664530561565113890625)
def q11EdgeS004G015082P05LogP4 : Rat := ((6549716115871258032498576496147973363251132689247786528952574562843642608456044363521 : Rat) / 631632162297380495581457053749923000566816052265120008831923509980791269237595198817917713312890625)
def q11EdgeS004G015082P05LogP5 : Rat := ((10477992807257935419999822043431604494260802447762788833034128581927615971484545266294331300099289288070849 : Rat) / 3166505851143039527182460489593006835587414849434123347722693198570320517461079818340134053812921718252389946857350087890625)
def q11EdgeS004G015082P05LogP6 : Rat := ((16762304094815678605046214116482539254966058232669137279607383713708013245801390717298317386847765479152415486613275489106263681 : Rat) / 15874364707543785201908966860943683904498984107458200481045986926059957844845692892584350670342908760963028172253644654210216601201490627324462890625)
theorem q11EdgeS004G015082P05LogH6_exact : hsum (q11EdgeS004G015082P05LogY ^ 2) 6 0 = q11EdgeS004G015082P05LogH6 := by
  have hBridge1 : q11EdgeS004G015082P05LogY = N3.frac (39997036063) (2239020291615) := rfl
  have hInt2 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39997036063 : Int) * (39997036063 : Int) * (5013211866263719639308225 : Int) = (1599762893824922539969 : Int) * 2239020291615 * 2239020291615 := rfl
  have hBridge6 : (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogY) = N3.frac (1599762893824922539969) (5013211866263719639308225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P05LogY ^ 2) = (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogY) := pow_two q11EdgeS004G015082P05LogY
  have hBridge8 : (q11EdgeS004G015082P05LogY ^ 2) = N3.frac (1599762893824922539969) (5013211866263719639308225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G015082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G015082P05LogH5_exact : hsum (q11EdgeS004G015082P05LogY ^ 2) 5 1 = q11EdgeS004G015082P05LogH5 := by
  have hBridge1 : q11EdgeS004G015082P05LogY = N3.frac (39997036063) (2239020291615) := rfl
  have hInt2 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39997036063 : Int) * (39997036063 : Int) * (5013211866263719639308225 : Int) = (1599762893824922539969 : Int) * 2239020291615 * 2239020291615 := rfl
  have hBridge6 : (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogY) = N3.frac (1599762893824922539969) (5013211866263719639308225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P05LogY ^ 2) = (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogY) := pow_two q11EdgeS004G015082P05LogY
  have hBridge8 : (q11EdgeS004G015082P05LogY ^ 2) = N3.frac (1599762893824922539969) (5013211866263719639308225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1599762893824922539969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5013211866263719639308225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G015082P05LogY ^ 2) * q11EdgeS004G015082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082P05LogY ^ 2) * q11EdgeS004G015082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082P05LogY ^ 2) * q11EdgeS004G015082P05LogH6)) = q11EdgeS004G015082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P05LogY ^ 2) 5 0 q11EdgeS004G015082P05LogH6 q11EdgeS004G015082P05LogH5 q11EdgeS004G015082P05LogH6_exact hBridge32
theorem q11EdgeS004G015082P05LogH4_exact : hsum (q11EdgeS004G015082P05LogY ^ 2) 4 2 = q11EdgeS004G015082P05LogH4 := by
  have hBridge1 : q11EdgeS004G015082P05LogY = N3.frac (39997036063) (2239020291615) := rfl
  have hInt2 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39997036063 : Int) * (39997036063 : Int) * (5013211866263719639308225 : Int) = (1599762893824922539969 : Int) * 2239020291615 * 2239020291615 := rfl
  have hBridge6 : (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogY) = N3.frac (1599762893824922539969) (5013211866263719639308225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P05LogY ^ 2) = (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogY) := pow_two q11EdgeS004G015082P05LogY
  have hBridge8 : (q11EdgeS004G015082P05LogY ^ 2) = N3.frac (1599762893824922539969) (5013211866263719639308225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P05LogH4 = N3.frac (680984301172164695496916) (6127258947655657336932275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55145330528900916032390475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1599762893824922539969 : Int) * (1 : Int) * (55145330528900916032390475 : Int) = (1599762893824922539969 : Int) * 5013211866263719639308225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G015082P05LogY ^ 2) * q11EdgeS004G015082P05LogH5) = N3.frac (1599762893824922539969) (55145330528900916032390475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55145330528900916032390475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6127258947655657336932275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55145330528900916032390475 + (1599762893824922539969 : Int) * 9) * (6127258947655657336932275 : Int) = (680984301172164695496916 : Int) * 9 * 55145330528900916032390475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082P05LogY ^ 2) * q11EdgeS004G015082P05LogH5)) = N3.frac (680984301172164695496916) (6127258947655657336932275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6127258947655657336932275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6127258947655657336932275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (680984301172164695496916 : Int) * 6127258947655657336932275 = (680984301172164695496916 : Int) * 6127258947655657336932275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082P05LogY ^ 2) * q11EdgeS004G015082P05LogH5)) = q11EdgeS004G015082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P05LogY ^ 2) 4 1 q11EdgeS004G015082P05LogH5 q11EdgeS004G015082P05LogH4 q11EdgeS004G015082P05LogH5_exact hBridge32
theorem q11EdgeS004G015082P05LogH3_exact : hsum (q11EdgeS004G015082P05LogY ^ 2) 3 3 = q11EdgeS004G015082P05LogH3 := by
  have hBridge1 : q11EdgeS004G015082P05LogY = N3.frac (39997036063) (2239020291615) := rfl
  have hInt2 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39997036063 : Int) * (39997036063 : Int) * (5013211866263719639308225 : Int) = (1599762893824922539969 : Int) * 2239020291615 * 2239020291615 := rfl
  have hBridge6 : (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogY) = N3.frac (1599762893824922539969) (5013211866263719639308225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P05LogY ^ 2) = (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogY) := pow_two q11EdgeS004G015082P05LogY
  have hBridge8 : (q11EdgeS004G015082P05LogY ^ 2) = N3.frac (1599762893824922539969) (5013211866263719639308225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P05LogH3 = N3.frac (30724873157971940436648883275560960966947959111103) (215020730848405249342138797147038571391872728233125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P05LogH4 = N3.frac (680984301172164695496916) (6127258947655657336932275) := rfl
  have hInt19 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6127258947655657336932275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30717247264057892763162685306719795913124675461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1599762893824922539969 : Int) * (680984301172164695496916 : Int) * (30717247264057892763162685306719795913124675461875 : Int) = (1089413416292524783742566977309293403326235604 : Int) * 5013211866263719639308225 * 6127258947655657336932275 := rfl
  have hBridge23 : ((q11EdgeS004G015082P05LogY ^ 2) * q11EdgeS004G015082P05LogH4) = N3.frac (1089413416292524783742566977309293403326235604) (30717247264057892763162685306719795913124675461875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30717247264057892763162685306719795913124675461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (215020730848405249342138797147038571391872728233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30717247264057892763162685306719795913124675461875 + (1089413416292524783742566977309293403326235604 : Int) * 7) * (215020730848405249342138797147038571391872728233125 : Int) = (30724873157971940436648883275560960966947959111103 : Int) * 7 * 30717247264057892763162685306719795913124675461875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082P05LogY ^ 2) * q11EdgeS004G015082P05LogH4)) = N3.frac (30724873157971940436648883275560960966947959111103) (215020730848405249342138797147038571391872728233125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (215020730848405249342138797147038571391872728233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (215020730848405249342138797147038571391872728233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30724873157971940436648883275560960966947959111103 : Int) * 215020730848405249342138797147038571391872728233125 = (30724873157971940436648883275560960966947959111103 : Int) * 215020730848405249342138797147038571391872728233125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082P05LogY ^ 2) * q11EdgeS004G015082P05LogH4)) = q11EdgeS004G015082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P05LogY ^ 2) 3 2 q11EdgeS004G015082P05LogH4 q11EdgeS004G015082P05LogH3 q11EdgeS004G015082P05LogH4_exact hBridge32
theorem q11EdgeS004G015082P05LogH2_exact : hsum (q11EdgeS004G015082P05LogY ^ 2) 2 4 = q11EdgeS004G015082P05LogH2 := by
  have hBridge1 : q11EdgeS004G015082P05LogY = N3.frac (39997036063) (2239020291615) := rfl
  have hInt2 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39997036063 : Int) * (39997036063 : Int) * (5013211866263719639308225 : Int) = (1599762893824922539969 : Int) * 2239020291615 * 2239020291615 := rfl
  have hBridge6 : (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogY) = N3.frac (1599762893824922539969) (5013211866263719639308225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P05LogY ^ 2) = (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogY) := pow_two q11EdgeS004G015082P05LogY
  have hBridge8 : (q11EdgeS004G015082P05LogY ^ 2) = N3.frac (1599762893824922539969) (5013211866263719639308225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P05LogH2 = N3.frac (215638048388380127430217711168912813077123941868368543290807711742535166432) (1077944479381922632761831272524464251911416469857281831352094804501529953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P05LogH3 = N3.frac (30724873157971940436648883275560960966947959111103) (215020730848405249342138797147038571391872728233125) := rfl
  have hInt19 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (215020730848405249342138797147038571391872728233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1077944479381922632761831272524464251911416469857281831352094804501529953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1599762893824922539969 : Int) * (30724873157971940436648883275560960966947959111103 : Int) * (1077944479381922632761831272524464251911416469857281831352094804501529953125 : Int) = (49152511995600877851456664019962694840647896912177020388750842229175807 : Int) * 5013211866263719639308225 * 215020730848405249342138797147038571391872728233125 := rfl
  have hBridge23 : ((q11EdgeS004G015082P05LogY ^ 2) * q11EdgeS004G015082P05LogH3) = N3.frac (49152511995600877851456664019962694840647896912177020388750842229175807) (1077944479381922632761831272524464251911416469857281831352094804501529953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1077944479381922632761831272524464251911416469857281831352094804501529953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1077944479381922632761831272524464251911416469857281831352094804501529953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1077944479381922632761831272524464251911416469857281831352094804501529953125 + (49152511995600877851456664019962694840647896912177020388750842229175807 : Int) * 5) * (1077944479381922632761831272524464251911416469857281831352094804501529953125 : Int) = (215638048388380127430217711168912813077123941868368543290807711742535166432 : Int) * 5 * 1077944479381922632761831272524464251911416469857281831352094804501529953125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082P05LogY ^ 2) * q11EdgeS004G015082P05LogH3)) = N3.frac (215638048388380127430217711168912813077123941868368543290807711742535166432) (1077944479381922632761831272524464251911416469857281831352094804501529953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1077944479381922632761831272524464251911416469857281831352094804501529953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1077944479381922632761831272524464251911416469857281831352094804501529953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (215638048388380127430217711168912813077123941868368543290807711742535166432 : Int) * 1077944479381922632761831272524464251911416469857281831352094804501529953125 = (215638048388380127430217711168912813077123941868368543290807711742535166432 : Int) * 1077944479381922632761831272524464251911416469857281831352094804501529953125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082P05LogY ^ 2) * q11EdgeS004G015082P05LogH3)) = q11EdgeS004G015082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P05LogY ^ 2) 2 3 q11EdgeS004G015082P05LogH3 q11EdgeS004G015082P05LogH2 q11EdgeS004G015082P05LogH3_exact hBridge32
theorem q11EdgeS004G015082P05LogH1_exact : hsum (q11EdgeS004G015082P05LogY ^ 2) 1 5 = q11EdgeS004G015082P05LogH1 := by
  have hBridge1 : q11EdgeS004G015082P05LogY = N3.frac (39997036063) (2239020291615) := rfl
  have hInt2 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39997036063 : Int) * (39997036063 : Int) * (5013211866263719639308225 : Int) = (1599762893824922539969 : Int) * 2239020291615 * 2239020291615 := rfl
  have hBridge6 : (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogY) = N3.frac (1599762893824922539969) (5013211866263719639308225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P05LogY ^ 2) = (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogY) := pow_two q11EdgeS004G015082P05LogY
  have hBridge8 : (q11EdgeS004G015082P05LogY ^ 2) = N3.frac (1599762893824922539969) (5013211866263719639308225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P05LogH1 = N3.frac (1801666321485282559584320609171243564999014471444683264718602436164504979215749803222009720146104983) (5403964055210922017752465904304896782627204002712693408895345585391214192366092256553295991676953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P05LogH2 = N3.frac (215638048388380127430217711168912813077123941868368543290807711742535166432) (1077944479381922632761831272524464251911416469857281831352094804501529953125) := rfl
  have hInt19 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1077944479381922632761831272524464251911416469857281831352094804501529953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5403964055210922017752465904304896782627204002712693408895345585391214192366092256553295991676953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1599762893824922539969 : Int) * (215638048388380127430217711168912813077123941868368543290807711742535166432 : Int) * (5403964055210922017752465904304896782627204002712693408895345585391214192366092256553295991676953125 : Int) = (344969748308553666831974402944637456613137207118795086820574367433581760385717704244389587120608 : Int) * 5013211866263719639308225 * 1077944479381922632761831272524464251911416469857281831352094804501529953125 := rfl
  have hBridge23 : ((q11EdgeS004G015082P05LogY ^ 2) * q11EdgeS004G015082P05LogH2) = N3.frac (344969748308553666831974402944637456613137207118795086820574367433581760385717704244389587120608) (5403964055210922017752465904304896782627204002712693408895345585391214192366092256553295991676953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5403964055210922017752465904304896782627204002712693408895345585391214192366092256553295991676953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5403964055210922017752465904304896782627204002712693408895345585391214192366092256553295991676953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5403964055210922017752465904304896782627204002712693408895345585391214192366092256553295991676953125 + (344969748308553666831974402944637456613137207118795086820574367433581760385717704244389587120608 : Int) * 3) * (5403964055210922017752465904304896782627204002712693408895345585391214192366092256553295991676953125 : Int) = (1801666321485282559584320609171243564999014471444683264718602436164504979215749803222009720146104983 : Int) * 3 * 5403964055210922017752465904304896782627204002712693408895345585391214192366092256553295991676953125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082P05LogY ^ 2) * q11EdgeS004G015082P05LogH2)) = N3.frac (1801666321485282559584320609171243564999014471444683264718602436164504979215749803222009720146104983) (5403964055210922017752465904304896782627204002712693408895345585391214192366092256553295991676953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5403964055210922017752465904304896782627204002712693408895345585391214192366092256553295991676953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5403964055210922017752465904304896782627204002712693408895345585391214192366092256553295991676953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1801666321485282559584320609171243564999014471444683264718602436164504979215749803222009720146104983 : Int) * 5403964055210922017752465904304896782627204002712693408895345585391214192366092256553295991676953125 = (1801666321485282559584320609171243564999014471444683264718602436164504979215749803222009720146104983 : Int) * 5403964055210922017752465904304896782627204002712693408895345585391214192366092256553295991676953125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082P05LogY ^ 2) * q11EdgeS004G015082P05LogH2)) = q11EdgeS004G015082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P05LogY ^ 2) 1 4 q11EdgeS004G015082P05LogH2 q11EdgeS004G015082P05LogH1 q11EdgeS004G015082P05LogH2_exact hBridge32
theorem q11EdgeS004G015082P05LogH0_exact : hsum (q11EdgeS004G015082P05LogY ^ 2) 0 6 = q11EdgeS004G015082P05LogH0 := by
  have hBridge1 : q11EdgeS004G015082P05LogY = N3.frac (39997036063) (2239020291615) := rfl
  have hInt2 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39997036063 : Int) * (39997036063 : Int) * (5013211866263719639308225 : Int) = (1599762893824922539969 : Int) * 2239020291615 * 2239020291615 := rfl
  have hBridge6 : (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogY) = N3.frac (1599762893824922539969) (5013211866263719639308225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P05LogY ^ 2) = (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogY) := pow_two q11EdgeS004G015082P05LogY
  have hBridge8 : (q11EdgeS004G015082P05LogY ^ 2) = N3.frac (1599762893824922539969) (5013211866263719639308225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P05LogH0 = N3.frac (27094098965374171042514701268338818637416466722133755854247953773505438846868830717649511953938605799425747517390909239518652) (27091216726446004843672161966517947371136771489603055308294152921101631093833682890243369127066108033937113989779550751953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P05LogH1 = N3.frac (1801666321485282559584320609171243564999014471444683264718602436164504979215749803222009720146104983) (5403964055210922017752465904304896782627204002712693408895345585391214192366092256553295991676953125) := rfl
  have hInt19 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5403964055210922017752465904304896782627204002712693408895345585391214192366092256553295991676953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27091216726446004843672161966517947371136771489603055308294152921101631093833682890243369127066108033937113989779550751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1599762893824922539969 : Int) * (1801666321485282559584320609171243564999014471444683264718602436164504979215749803222009720146104983 : Int) * (27091216726446004843672161966517947371136771489603055308294152921101631093833682890243369127066108033937113989779550751953125 : Int) = (2882238928166198842539301820871266279695232530700545953800852403807753035147827406142826872497765488633527611358487565527 : Int) * 5013211866263719639308225 * 5403964055210922017752465904304896782627204002712693408895345585391214192366092256553295991676953125 := rfl
  have hBridge23 : ((q11EdgeS004G015082P05LogY ^ 2) * q11EdgeS004G015082P05LogH1) = N3.frac (2882238928166198842539301820871266279695232530700545953800852403807753035147827406142826872497765488633527611358487565527) (27091216726446004843672161966517947371136771489603055308294152921101631093833682890243369127066108033937113989779550751953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27091216726446004843672161966517947371136771489603055308294152921101631093833682890243369127066108033937113989779550751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27091216726446004843672161966517947371136771489603055308294152921101631093833682890243369127066108033937113989779550751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27091216726446004843672161966517947371136771489603055308294152921101631093833682890243369127066108033937113989779550751953125 + (2882238928166198842539301820871266279695232530700545953800852403807753035147827406142826872497765488633527611358487565527 : Int) * 1) * (27091216726446004843672161966517947371136771489603055308294152921101631093833682890243369127066108033937113989779550751953125 : Int) = (27094098965374171042514701268338818637416466722133755854247953773505438846868830717649511953938605799425747517390909239518652 : Int) * 1 * 27091216726446004843672161966517947371136771489603055308294152921101631093833682890243369127066108033937113989779550751953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082P05LogY ^ 2) * q11EdgeS004G015082P05LogH1)) = N3.frac (27094098965374171042514701268338818637416466722133755854247953773505438846868830717649511953938605799425747517390909239518652) (27091216726446004843672161966517947371136771489603055308294152921101631093833682890243369127066108033937113989779550751953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27091216726446004843672161966517947371136771489603055308294152921101631093833682890243369127066108033937113989779550751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27091216726446004843672161966517947371136771489603055308294152921101631093833682890243369127066108033937113989779550751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27094098965374171042514701268338818637416466722133755854247953773505438846868830717649511953938605799425747517390909239518652 : Int) * 27091216726446004843672161966517947371136771489603055308294152921101631093833682890243369127066108033937113989779550751953125 = (27094098965374171042514701268338818637416466722133755854247953773505438846868830717649511953938605799425747517390909239518652 : Int) * 27091216726446004843672161966517947371136771489603055308294152921101631093833682890243369127066108033937113989779550751953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082P05LogY ^ 2) * q11EdgeS004G015082P05LogH1)) = q11EdgeS004G015082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P05LogY ^ 2) 0 5 q11EdgeS004G015082P05LogH1 q11EdgeS004G015082P05LogH0 q11EdgeS004G015082P05LogH1_exact hBridge32
theorem q11EdgeS004G015082P05LogP0_exact : (q11EdgeS004G015082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G015082P05LogP0 := by
  have hBridge1 : q11EdgeS004G015082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G015082P05LogP1_exact : (q11EdgeS004G015082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G015082P05LogP1 := by
  have hBridge1 : q11EdgeS004G015082P05LogP1 = N3.frac (1599762893824922539969) (5013211866263719639308225) := rfl
  have hBridge2 : q11EdgeS004G015082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082P05LogY = N3.frac (39997036063) (2239020291615) := rfl
  have hInt4 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39997036063 : Int) * (39997036063 : Int) * (5013211866263719639308225 : Int) = (1599762893824922539969 : Int) * 2239020291615 * 2239020291615 := rfl
  have hBridge8 : (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogY) = N3.frac (1599762893824922539969) (5013211866263719639308225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P05LogY ^ 2) = (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogY) := pow_two q11EdgeS004G015082P05LogY
  have hBridge10 : (q11EdgeS004G015082P05LogY ^ 2) = N3.frac (1599762893824922539969) (5013211866263719639308225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1599762893824922539969 : Int) * (5013211866263719639308225 : Int) = (1599762893824922539969 : Int) * 1 * 5013211866263719639308225 := rfl
  have hBridge15 : (q11EdgeS004G015082P05LogP0 * (q11EdgeS004G015082P05LogY ^ 2)) = N3.frac (1599762893824922539969) (5013211866263719639308225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1599762893824922539969 : Int) * 5013211866263719639308225 = (1599762893824922539969 : Int) * 5013211866263719639308225 := rfl
  have hBridge19 : (q11EdgeS004G015082P05LogP0 * (q11EdgeS004G015082P05LogY ^ 2)) = q11EdgeS004G015082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P05LogY ^ 2) 0 q11EdgeS004G015082P05LogP0 q11EdgeS004G015082P05LogP1 q11EdgeS004G015082P05LogP0_exact hBridge19
theorem q11EdgeS004G015082P05LogP2_exact : (q11EdgeS004G015082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G015082P05LogP2 := by
  have hBridge1 : q11EdgeS004G015082P05LogP2 = N3.frac (2559241316459090387763928337582906402520961) (25132293216047366806224015250952560292556552650625) := rfl
  have hBridge2 : q11EdgeS004G015082P05LogP1 = N3.frac (1599762893824922539969) (5013211866263719639308225) := rfl
  have hBridge3 : q11EdgeS004G015082P05LogY = N3.frac (39997036063) (2239020291615) := rfl
  have hInt4 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39997036063 : Int) * (39997036063 : Int) * (5013211866263719639308225 : Int) = (1599762893824922539969 : Int) * 2239020291615 * 2239020291615 := rfl
  have hBridge8 : (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogY) = N3.frac (1599762893824922539969) (5013211866263719639308225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P05LogY ^ 2) = (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogY) := pow_two q11EdgeS004G015082P05LogY
  have hBridge10 : (q11EdgeS004G015082P05LogY ^ 2) = N3.frac (1599762893824922539969) (5013211866263719639308225) := hBridge9.trans hBridge8
  have hInt11 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25132293216047366806224015250952560292556552650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1599762893824922539969 : Int) * (1599762893824922539969 : Int) * (25132293216047366806224015250952560292556552650625 : Int) = (2559241316459090387763928337582906402520961 : Int) * 5013211866263719639308225 * 5013211866263719639308225 := rfl
  have hBridge15 : (q11EdgeS004G015082P05LogP1 * (q11EdgeS004G015082P05LogY ^ 2)) = N3.frac (2559241316459090387763928337582906402520961) (25132293216047366806224015250952560292556552650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25132293216047366806224015250952560292556552650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25132293216047366806224015250952560292556552650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2559241316459090387763928337582906402520961 : Int) * 25132293216047366806224015250952560292556552650625 = (2559241316459090387763928337582906402520961 : Int) * 25132293216047366806224015250952560292556552650625 := rfl
  have hBridge19 : (q11EdgeS004G015082P05LogP1 * (q11EdgeS004G015082P05LogY ^ 2)) = q11EdgeS004G015082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P05LogY ^ 2) 1 q11EdgeS004G015082P05LogP1 q11EdgeS004G015082P05LogP2 q11EdgeS004G015082P05LogP1_exact hBridge19
theorem q11EdgeS004G015082P05LogP3_exact : (q11EdgeS004G015082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G015082P05LogP3 := by
  have hBridge1 : q11EdgeS004G015082P05LogP3 = N3.frac (4094179294414898802044753966329883856441341894184956452882790209) (125993510577107840192941317567794522950685041931370603664530561565113890625) := rfl
  have hBridge2 : q11EdgeS004G015082P05LogP2 = N3.frac (2559241316459090387763928337582906402520961) (25132293216047366806224015250952560292556552650625) := rfl
  have hBridge3 : q11EdgeS004G015082P05LogY = N3.frac (39997036063) (2239020291615) := rfl
  have hInt4 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39997036063 : Int) * (39997036063 : Int) * (5013211866263719639308225 : Int) = (1599762893824922539969 : Int) * 2239020291615 * 2239020291615 := rfl
  have hBridge8 : (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogY) = N3.frac (1599762893824922539969) (5013211866263719639308225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P05LogY ^ 2) = (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogY) := pow_two q11EdgeS004G015082P05LogY
  have hBridge10 : (q11EdgeS004G015082P05LogY ^ 2) = N3.frac (1599762893824922539969) (5013211866263719639308225) := hBridge9.trans hBridge8
  have hInt11 : (25132293216047366806224015250952560292556552650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (125993510577107840192941317567794522950685041931370603664530561565113890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2559241316459090387763928337582906402520961 : Int) * (1599762893824922539969 : Int) * (125993510577107840192941317567794522950685041931370603664530561565113890625 : Int) = (4094179294414898802044753966329883856441341894184956452882790209 : Int) * 25132293216047366806224015250952560292556552650625 * 5013211866263719639308225 := rfl
  have hBridge15 : (q11EdgeS004G015082P05LogP2 * (q11EdgeS004G015082P05LogY ^ 2)) = N3.frac (4094179294414898802044753966329883856441341894184956452882790209) (125993510577107840192941317567794522950685041931370603664530561565113890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (125993510577107840192941317567794522950685041931370603664530561565113890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (125993510577107840192941317567794522950685041931370603664530561565113890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4094179294414898802044753966329883856441341894184956452882790209 : Int) * 125993510577107840192941317567794522950685041931370603664530561565113890625 = (4094179294414898802044753966329883856441341894184956452882790209 : Int) * 125993510577107840192941317567794522950685041931370603664530561565113890625 := rfl
  have hBridge19 : (q11EdgeS004G015082P05LogP2 * (q11EdgeS004G015082P05LogY ^ 2)) = q11EdgeS004G015082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P05LogY ^ 2) 2 q11EdgeS004G015082P05LogP2 q11EdgeS004G015082P05LogP3 q11EdgeS004G015082P05LogP2_exact hBridge19
theorem q11EdgeS004G015082P05LogP4_exact : (q11EdgeS004G015082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G015082P05LogP4 := by
  have hBridge1 : q11EdgeS004G015082P05LogP4 = N3.frac (6549716115871258032498576496147973363251132689247786528952574562843642608456044363521) (631632162297380495581457053749923000566816052265120008831923509980791269237595198817917713312890625) := rfl
  have hBridge2 : q11EdgeS004G015082P05LogP3 = N3.frac (4094179294414898802044753966329883856441341894184956452882790209) (125993510577107840192941317567794522950685041931370603664530561565113890625) := rfl
  have hBridge3 : q11EdgeS004G015082P05LogY = N3.frac (39997036063) (2239020291615) := rfl
  have hInt4 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39997036063 : Int) * (39997036063 : Int) * (5013211866263719639308225 : Int) = (1599762893824922539969 : Int) * 2239020291615 * 2239020291615 := rfl
  have hBridge8 : (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogY) = N3.frac (1599762893824922539969) (5013211866263719639308225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P05LogY ^ 2) = (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogY) := pow_two q11EdgeS004G015082P05LogY
  have hBridge10 : (q11EdgeS004G015082P05LogY ^ 2) = N3.frac (1599762893824922539969) (5013211866263719639308225) := hBridge9.trans hBridge8
  have hInt11 : (125993510577107840192941317567794522950685041931370603664530561565113890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (631632162297380495581457053749923000566816052265120008831923509980791269237595198817917713312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4094179294414898802044753966329883856441341894184956452882790209 : Int) * (1599762893824922539969 : Int) * (631632162297380495581457053749923000566816052265120008831923509980791269237595198817917713312890625 : Int) = (6549716115871258032498576496147973363251132689247786528952574562843642608456044363521 : Int) * 125993510577107840192941317567794522950685041931370603664530561565113890625 * 5013211866263719639308225 := rfl
  have hBridge15 : (q11EdgeS004G015082P05LogP3 * (q11EdgeS004G015082P05LogY ^ 2)) = N3.frac (6549716115871258032498576496147973363251132689247786528952574562843642608456044363521) (631632162297380495581457053749923000566816052265120008831923509980791269237595198817917713312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (631632162297380495581457053749923000566816052265120008831923509980791269237595198817917713312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (631632162297380495581457053749923000566816052265120008831923509980791269237595198817917713312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6549716115871258032498576496147973363251132689247786528952574562843642608456044363521 : Int) * 631632162297380495581457053749923000566816052265120008831923509980791269237595198817917713312890625 = (6549716115871258032498576496147973363251132689247786528952574562843642608456044363521 : Int) * 631632162297380495581457053749923000566816052265120008831923509980791269237595198817917713312890625 := rfl
  have hBridge19 : (q11EdgeS004G015082P05LogP3 * (q11EdgeS004G015082P05LogY ^ 2)) = q11EdgeS004G015082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P05LogY ^ 2) 3 q11EdgeS004G015082P05LogP3 q11EdgeS004G015082P05LogP4 q11EdgeS004G015082P05LogP3_exact hBridge19
theorem q11EdgeS004G015082P05LogP5_exact : (q11EdgeS004G015082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G015082P05LogP5 := by
  have hBridge1 : q11EdgeS004G015082P05LogP5 = N3.frac (10477992807257935419999822043431604494260802447762788833034128581927615971484545266294331300099289288070849) (3166505851143039527182460489593006835587414849434123347722693198570320517461079818340134053812921718252389946857350087890625) := rfl
  have hBridge2 : q11EdgeS004G015082P05LogP4 = N3.frac (6549716115871258032498576496147973363251132689247786528952574562843642608456044363521) (631632162297380495581457053749923000566816052265120008831923509980791269237595198817917713312890625) := rfl
  have hBridge3 : q11EdgeS004G015082P05LogY = N3.frac (39997036063) (2239020291615) := rfl
  have hInt4 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39997036063 : Int) * (39997036063 : Int) * (5013211866263719639308225 : Int) = (1599762893824922539969 : Int) * 2239020291615 * 2239020291615 := rfl
  have hBridge8 : (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogY) = N3.frac (1599762893824922539969) (5013211866263719639308225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P05LogY ^ 2) = (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogY) := pow_two q11EdgeS004G015082P05LogY
  have hBridge10 : (q11EdgeS004G015082P05LogY ^ 2) = N3.frac (1599762893824922539969) (5013211866263719639308225) := hBridge9.trans hBridge8
  have hInt11 : (631632162297380495581457053749923000566816052265120008831923509980791269237595198817917713312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3166505851143039527182460489593006835587414849434123347722693198570320517461079818340134053812921718252389946857350087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6549716115871258032498576496147973363251132689247786528952574562843642608456044363521 : Int) * (1599762893824922539969 : Int) * (3166505851143039527182460489593006835587414849434123347722693198570320517461079818340134053812921718252389946857350087890625 : Int) = (10477992807257935419999822043431604494260802447762788833034128581927615971484545266294331300099289288070849 : Int) * 631632162297380495581457053749923000566816052265120008831923509980791269237595198817917713312890625 * 5013211866263719639308225 := rfl
  have hBridge15 : (q11EdgeS004G015082P05LogP4 * (q11EdgeS004G015082P05LogY ^ 2)) = N3.frac (10477992807257935419999822043431604494260802447762788833034128581927615971484545266294331300099289288070849) (3166505851143039527182460489593006835587414849434123347722693198570320517461079818340134053812921718252389946857350087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3166505851143039527182460489593006835587414849434123347722693198570320517461079818340134053812921718252389946857350087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3166505851143039527182460489593006835587414849434123347722693198570320517461079818340134053812921718252389946857350087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10477992807257935419999822043431604494260802447762788833034128581927615971484545266294331300099289288070849 : Int) * 3166505851143039527182460489593006835587414849434123347722693198570320517461079818340134053812921718252389946857350087890625 = (10477992807257935419999822043431604494260802447762788833034128581927615971484545266294331300099289288070849 : Int) * 3166505851143039527182460489593006835587414849434123347722693198570320517461079818340134053812921718252389946857350087890625 := rfl
  have hBridge19 : (q11EdgeS004G015082P05LogP4 * (q11EdgeS004G015082P05LogY ^ 2)) = q11EdgeS004G015082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P05LogY ^ 2) 4 q11EdgeS004G015082P05LogP4 q11EdgeS004G015082P05LogP5 q11EdgeS004G015082P05LogP4_exact hBridge19
theorem q11EdgeS004G015082P05LogP6_exact : (q11EdgeS004G015082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G015082P05LogP6 := by
  have hBridge1 : q11EdgeS004G015082P05LogP6 = N3.frac (16762304094815678605046214116482539254966058232669137279607383713708013245801390717298317386847765479152415486613275489106263681) (15874364707543785201908966860943683904498984107458200481045986926059957844845692892584350670342908760963028172253644654210216601201490627324462890625) := rfl
  have hBridge2 : q11EdgeS004G015082P05LogP5 = N3.frac (10477992807257935419999822043431604494260802447762788833034128581927615971484545266294331300099289288070849) (3166505851143039527182460489593006835587414849434123347722693198570320517461079818340134053812921718252389946857350087890625) := rfl
  have hBridge3 : q11EdgeS004G015082P05LogY = N3.frac (39997036063) (2239020291615) := rfl
  have hInt4 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39997036063 : Int) * (39997036063 : Int) * (5013211866263719639308225 : Int) = (1599762893824922539969 : Int) * 2239020291615 * 2239020291615 := rfl
  have hBridge8 : (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogY) = N3.frac (1599762893824922539969) (5013211866263719639308225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P05LogY ^ 2) = (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogY) := pow_two q11EdgeS004G015082P05LogY
  have hBridge10 : (q11EdgeS004G015082P05LogY ^ 2) = N3.frac (1599762893824922539969) (5013211866263719639308225) := hBridge9.trans hBridge8
  have hInt11 : (3166505851143039527182460489593006835587414849434123347722693198570320517461079818340134053812921718252389946857350087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15874364707543785201908966860943683904498984107458200481045986926059957844845692892584350670342908760963028172253644654210216601201490627324462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10477992807257935419999822043431604494260802447762788833034128581927615971484545266294331300099289288070849 : Int) * (1599762893824922539969 : Int) * (15874364707543785201908966860943683904498984107458200481045986926059957844845692892584350670342908760963028172253644654210216601201490627324462890625 : Int) = (16762304094815678605046214116482539254966058232669137279607383713708013245801390717298317386847765479152415486613275489106263681 : Int) * 3166505851143039527182460489593006835587414849434123347722693198570320517461079818340134053812921718252389946857350087890625 * 5013211866263719639308225 := rfl
  have hBridge15 : (q11EdgeS004G015082P05LogP5 * (q11EdgeS004G015082P05LogY ^ 2)) = N3.frac (16762304094815678605046214116482539254966058232669137279607383713708013245801390717298317386847765479152415486613275489106263681) (15874364707543785201908966860943683904498984107458200481045986926059957844845692892584350670342908760963028172253644654210216601201490627324462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15874364707543785201908966860943683904498984107458200481045986926059957844845692892584350670342908760963028172253644654210216601201490627324462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15874364707543785201908966860943683904498984107458200481045986926059957844845692892584350670342908760963028172253644654210216601201490627324462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16762304094815678605046214116482539254966058232669137279607383713708013245801390717298317386847765479152415486613275489106263681 : Int) * 15874364707543785201908966860943683904498984107458200481045986926059957844845692892584350670342908760963028172253644654210216601201490627324462890625 = (16762304094815678605046214116482539254966058232669137279607383713708013245801390717298317386847765479152415486613275489106263681 : Int) * 15874364707543785201908966860943683904498984107458200481045986926059957844845692892584350670342908760963028172253644654210216601201490627324462890625 := rfl
  have hBridge19 : (q11EdgeS004G015082P05LogP5 * (q11EdgeS004G015082P05LogY ^ 2)) = q11EdgeS004G015082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P05LogY ^ 2) 5 q11EdgeS004G015082P05LogP5 q11EdgeS004G015082P05LogP6 q11EdgeS004G015082P05LogP5_exact hBridge19
def q11EdgeS004G015082P05LogPositive : QI := ⟨((200352526941 : Rat) / 274877906944), ((400705053883 : Rat) / 549755813888)⟩
theorem q11EdgeS004G015082P05LogPositive_exact : logPos q11EdgeS004G015082P05LogArgument q11EdgeS004G015082P05LogK = q11EdgeS004G015082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G015082P05LogArgument q11EdgeS004G015082P05LogK q11EdgeS004G015082P05LogDown q11EdgeS004G015082P05LogUp q11EdgeS004G015082P05LogY q11EdgeS004G015082P05LogH0 q11EdgeS004G015082P05LogP6 q11EdgeS004G015082P05LogPositive
    q11EdgeS004G015082P05LogDown_exact q11EdgeS004G015082P05LogUp_exact q11EdgeS004G015082P05LogY_exact q11EdgeS004G015082P05LogH0_exact q11EdgeS004G015082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P05LogDown = N3.frac (1139508663839) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G015082P05LogUp = N3.frac (35609645745) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G015082P05LogY = N3.frac (39997036063) (2239020291615) := rfl
  have hBridge7 : q11EdgeS004G015082P05LogH0 = N3.frac (27094098965374171042514701268338818637416466722133755854247953773505438846868830717649511953938605799425747517390909239518652) (27091216726446004843672161966517947371136771489603055308294152921101631093833682890243369127066108033937113989779550751953125) := rfl
  have hBridge8 : q11EdgeS004G015082P05LogP6 = N3.frac (16762304094815678605046214116482539254966058232669137279607383713708013245801390717298317386847765479152415486613275489106263681) (15874364707543785201908966860943683904498984107458200481045986926059957844845692892584350670342908760963028172253644654210216601201490627324462890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1139508663839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1139508663838 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G015082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2239020291615 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2239020291614 rfl
  have hInt15 : (0 : Int) * 2239020291615 ≤ (39997036063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39997036063 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G015082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27091216726446004843672161966517947371136771489603055308294152921101631093833682890243369127066108033937113989779550751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (60657783975052299447630546573730526389053876734700650836971748001604378138767644093222144381203645199528971281967705854201778468310546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39997036063 : Int) * (27094098965374171042514701268338818637416466722133755854247953773505438846868830717649511953938605799425747517390909239518652 : Int) * (60657783975052299447630546573730526389053876734700650836971748001604378138767644093222144381203645199528971281967705854201778468310546875 : Int) = (1083683653412561707476190812837419569143562940635223233211992778822853971484853756844469700216032011047572568143816916521387428805147076 : Int) * 2239020291615 * 27091216726446004843672161966517947371136771489603055308294152921101631093833682890243369127066108033937113989779550751953125 := rfl
  have hBridge21 : (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogH0) = N3.frac (1083683653412561707476190812837419569143562940635223233211992778822853971484853756844469700216032011047572568143816916521387428805147076) (60657783975052299447630546573730526389053876734700650836971748001604378138767644093222144381203645199528971281967705854201778468310546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (60657783975052299447630546573730526389053876734700650836971748001604378138767644093222144381203645199528971281967705854201778468310546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (60657783975052299447630546573730526389053876734700650836971748001604378138767644093222144381203645199528971281967705854201778468310546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1083683653412561707476190812837419569143562940635223233211992778822853971484853756844469700216032011047572568143816916521387428805147076 : Int) * (60657783975052299447630546573730526389053876734700650836971748001604378138767644093222144381203645199528971281967705854201778468310546875 : Int) = (2167367306825123414952381625674839138287125881270446466423985557645707942969707513688939400432064022095145136287633833042774857610294152 : Int) * 1 * 60657783975052299447630546573730526389053876734700650836971748001604378138767644093222144381203645199528971281967705854201778468310546875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogH0)) = N3.frac (2167367306825123414952381625674839138287125881270446466423985557645707942969707513688939400432064022095145136287633833042774857610294152) (60657783975052299447630546573730526389053876734700650836971748001604378138767644093222144381203645199528971281967705854201778468310546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15874364707543785201908966860943683904498984107458200481045986926059957844845692892584350670342908760963028172253644654210216601201490627324462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (35543024696687550133159136635673498289943697206752310537494718927412244256741010225030945708896600306018777666472815905416345011934475703764708188590433349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39997036063 : Int) * (16762304094815678605046214116482539254966058232669137279607383713708013245801390717298317386847765479152415486613275489106263681 : Int) * (35543024696687550133159136635673498289943697206752310537494718927412244256741010225030945708896600306018777666472815905416345011934475703764708188590433349609375 : Int) = (670442481379315268503850959798571805290690582973025528519554240878258273244399907855334238450969997760625636891630873472337192088144127903 : Int) * 2239020291615 * 15874364707543785201908966860943683904498984107458200481045986926059957844845692892584350670342908760963028172253644654210216601201490627324462890625 := rfl
  have hBridge31 : (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogP6) = N3.frac (670442481379315268503850959798571805290690582973025528519554240878258273244399907855334238450969997760625636891630873472337192088144127903) (35543024696687550133159136635673498289943697206752310537494718927412244256741010225030945708896600306018777666472815905416345011934475703764708188590433349609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2239020291615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (39997036063 : Int) * (39997036063 : Int) * (5013211866263719639308225 : Int) = (1599762893824922539969 : Int) * 2239020291615 * 2239020291615 := rfl
  have hBridge36 : (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogY) = N3.frac (1599762893824922539969) (5013211866263719639308225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G015082P05LogY ^ 2) = (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogY) := pow_two q11EdgeS004G015082P05LogY
  have hBridge38 : (q11EdgeS004G015082P05LogY ^ 2) = N3.frac (1599762893824922539969) (5013211866263719639308225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5013211866263719639308225 - (1599762893824922539969 : Int) * 1) * (5013211866263719639308225 : Int) = (5011612103369894716768256 : Int) * 1 * 5013211866263719639308225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G015082P05LogY ^ 2)) = N3.frac (5011612103369894716768256) (5013211866263719639308225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (35543024696687550133159136635673498289943697206752310537494718927412244256741010225030945708896600306018777666472815905416345011934475703764708188590433349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5013211866263719639308225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (35531682584372947144632563737746910734646399636806242767197051256943093197541547062856451770586230209332523245186671443367255142038797699601247135334400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5011612103369894716768256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (670442481379315268503850959798571805290690582973025528519554240878258273244399907855334238450969997760625636891630873472337192088144127903 : Int) * 5013211866263719639308225 * (35531682584372947144632563737746910734646399636806242767197051256943093197541547062856451770586230209332523245186671443367255142038797699601247135334400000000000 : Int) = (670442481379315268503850959798571805290690582973025528519554240878258273244399907855334238450969997760625636891630873472337192088144127903 : Int) * 35543024696687550133159136635673498289943697206752310537494718927412244256741010225030945708896600306018777666472815905416345011934475703764708188590433349609375 * (5011612103369894716768256 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogP6) / ((1 : Rat) - (q11EdgeS004G015082P05LogY ^ 2))) = N3.frac (670442481379315268503850959798571805290690582973025528519554240878258273244399907855334238450969997760625636891630873472337192088144127903) (35531682584372947144632563737746910734646399636806242767197051256943093197541547062856451770586230209332523245186671443367255142038797699601247135334400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35531682584372947144632563737746910734646399636806242767197051256943093197541547062856451770586230209332523245186671443367255142038797699601247135334400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17765841292186473572316281868873455367323199818403121383598525628471546598770773531428225885293115104666261622593335721683627571019398849800623567667200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (670442481379315268503850959798571805290690582973025528519554240878258273244399907855334238450969997760625636891630873472337192088144127903 : Int) * (17765841292186473572316281868873455367323199818403121383598525628471546598770773531428225885293115104666261622593335721683627571019398849800623567667200000000000 : Int) = (670442481379315268503850959798571805290690582973025528519554240878258273244399907855334238450969997760625636891630873472337192088144127903 : Int) * 1 * 35531682584372947144632563737746910734646399636806242767197051256943093197541547062856451770586230209332523245186671443367255142038797699601247135334400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogP6) / ((1 : Rat) - (q11EdgeS004G015082P05LogY ^ 2)))) = N3.frac (670442481379315268503850959798571805290690582973025528519554240878258273244399907855334238450969997760625636891630873472337192088144127903) (17765841292186473572316281868873455367323199818403121383598525628471546598770773531428225885293115104666261622593335721683627571019398849800623567667200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G015082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G015082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G015082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G015082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((35609645745 : Int) * 1099511627776 - (1139508663839 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G015082P05LogUp - q11EdgeS004G015082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1139508663839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1139508663839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1139508663839 : Int) = (1 : Int) * 1099511627776 * (1139508663839 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G015082P05LogUp - q11EdgeS004G015082P05LogDown) / q11EdgeS004G015082P05LogDown) = N3.frac (1) (1139508663839) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (60657783975052299447630546573730526389053876734700650836971748001604378138767644093222144381203645199528971281967705854201778468310546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17765841292186473572316281868873455367323199818403121383598525628471546598770773531428225885293115104666261622593335721683627571019398849800623567667200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (195424254214051209295479100557608009040555198002434335219583781913187012586478508845710484738224266151328877848526692938519903281213387347806859244339200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2167367306825123414952381625674839138287125881270446466423985557645707942969707513688939400432064022095145136287633833042774857610294152 : Int) * 17765841292186473572316281868873455367323199818403121383598525628471546598770773531428225885293115104666261622593335721683627571019398849800623567667200000000000 - (670442481379315268503850959798571805290690582973025528519554240878258273244399907855334238450969997760625636891630873472337192088144127903 : Int) * 60657783975052299447630546573730526389053876734700650836971748001604378138767644093222144381203645199528971281967705854201778468310546875) * (195424254214051209295479100557608009040555198002434335219583781913187012586478508845710484738224266151328877848526692938519903281213387347806859244339200000000000 : Int) = (6982717003285500467307920399802012148848820872834162002148268376097411945071596002820854038799212104523001672229292671089395763223973190719817649411944327760939 : Int) * 60657783975052299447630546573730526389053876734700650836971748001604378138767644093222144381203645199528971281967705854201778468310546875 * 17765841292186473572316281868873455367323199818403121383598525628471546598770773531428225885293115104666261622593335721683627571019398849800623567667200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogP6) / ((1 : Rat) - (q11EdgeS004G015082P05LogY ^ 2))))) = N3.frac (6982717003285500467307920399802012148848820872834162002148268376097411945071596002820854038799212104523001672229292671089395763223973190719817649411944327760939) (195424254214051209295479100557608009040555198002434335219583781913187012586478508845710484738224266151328877848526692938519903281213387347806859244339200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G015082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (195424254214051209295479100557608009040555198002434335219583781913187012586478508845710484738224266151328877848526692938519903281213387347806859244339200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1908439982559093840776163091382890713286671855492522804878747870245966919789829187946391452521721349134071072739518485727733430480599485818426359808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((6982717003285500467307920399802012148848820872834162002148268376097411945071596002820854038799212104523001672229292671089395763223973190719817649411944327760939 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 195424254214051209295479100557608009040555198002434335219583781913187012586478508845710484738224266151328877848526692938519903281213387347806859244339200000000000) * (1908439982559093840776163091382890713286671855492522804878747870245966919789829187946391452521721349134071072739518485727733430480599485818426359808000000000000000000000 : Int) = (1391020388913917061128246252326997096696394881427482111735529704460083358724103813819840954468403606297188569948668411023154847963994685643669580673368911788509952633811 : Int) * 195424254214051209295479100557608009040555198002434335219583781913187012586478508845710484738224266151328877848526692938519903281213387347806859244339200000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogP6) / ((1 : Rat) - (q11EdgeS004G015082P05LogY ^ 2))))) + ((q11EdgeS004G015082P05LogK : Rat) * L2.lo)) = N3.frac (1391020388913917061128246252326997096696394881427482111735529704460083358724103813819840954468403606297188569948668411023154847963994685643669580673368911788509952633811) (1908439982559093840776163091382890713286671855492522804878747870245966919789829187946391452521721349134071072739518485727733430480599485818426359808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (60657783975052299447630546573730526389053876734700650836971748001604378138767644093222144381203645199528971281967705854201778468310546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17765841292186473572316281868873455367323199818403121383598525628471546598770773531428225885293115104666261622593335721683627571019398849800623567667200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (39084850842810241859095820111521601808111039600486867043916756382637402517295701769142096947644853230265775569705338587703980656242677469561371848867840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2167367306825123414952381625674839138287125881270446466423985557645707942969707513688939400432064022095145136287633833042774857610294152 : Int) * 17765841292186473572316281868873455367323199818403121383598525628471546598770773531428225885293115104666261622593335721683627571019398849800623567667200000000000 + (670442481379315268503850959798571805290690582973025528519554240878258273244399907855334238450969997760625636891630873472337192088144127903 : Int) * 60657783975052299447630546573730526389053876734700650836971748001604378138767644093222144381203645199528971281967705854201778468310546875) * (39084850842810241859095820111521601808111039600486867043916756382637402517295701769142096947644853230265775569705338587703980656242677469561371848867840000000000 : Int) = (1396543400657100093464534026878471416951181118789946116372932713784563701339805239224035144162117780499163805095042802208025905447117813987241813527576699714961 : Int) * 60657783975052299447630546573730526389053876734700650836971748001604378138767644093222144381203645199528971281967705854201778468310546875 * 17765841292186473572316281868873455367323199818403121383598525628471546598770773531428225885293115104666261622593335721683627571019398849800623567667200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogP6) / ((1 : Rat) - (q11EdgeS004G015082P05LogY ^ 2))))) = N3.frac (1396543400657100093464534026878471416951181118789946116372932713784563701339805239224035144162117780499163805095042802208025905447117813987241813527576699714961) (39084850842810241859095820111521601808111039600486867043916756382637402517295701769142096947644853230265775569705338587703980656242677469561371848867840000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (39084850842810241859095820111521601808111039600486867043916756382637402517295701769142096947644853230265775569705338587703980656242677469561371848867840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1139508663839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (39084850842810241859095820111521601808111039600486867043916756382637402517295701769142096947644853230265775569705338587703980656242677469561371848867840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1396543400657100093464534026878471416951181118789946116372932713784563701339805239224035144162117780499163805095042802208025905447117813987241813527576699714961 : Int) * 1139508663839 + (1 : Int) * 39084850842810241859095820111521601808111039600486867043916756382637402517295701769142096947644853230265775569705338587703980656242677469561371848867840000000000) * (39084850842810241859095820111521601808111039600486867043916756382637402517295701769142096947644853230265775569705338587703980656242677469561371848867840000000000 : Int) = (1396543400691399833416605597956389384457803248849219805704030183198998490541514550298453531254015712105799154222089076933989541313412663001848470490136699714961 : Int) * 39084850842810241859095820111521601808111039600486867043916756382637402517295701769142096947644853230265775569705338587703980656242677469561371848867840000000000 * 1139508663839 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogP6) / ((1 : Rat) - (q11EdgeS004G015082P05LogY ^ 2))))) + ((q11EdgeS004G015082P05LogUp - q11EdgeS004G015082P05LogDown) / q11EdgeS004G015082P05LogDown)) = N3.frac (1396543400691399833416605597956389384457803248849219805704030183198998490541514550298453531254015712105799154222089076933989541313412663001848470490136699714961) (39084850842810241859095820111521601808111039600486867043916756382637402517295701769142096947644853230265775569705338587703980656242677469561371848867840000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G015082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (39084850842810241859095820111521601808111039600486867043916756382637402517295701769142096947644853230265775569705338587703980656242677469561371848867840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1908439982559093840776163091382890713286671855492522804878747870245966919789829187946391452521721349134071072739518485727733430480599485818426359808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1396543400691399833416605597956389384457803248849219805704030183198998490541514550298453531254015712105799154222089076933989541313412663001848470490136699714961 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 39084850842810241859095820111521601808111039600486867043916756382637402517295701769142096947644853230265775569705338587703980656242677469561371848867840000000000) * (1908439982559093840776163091382890713286671855492522804878747870245966919789829187946391452521721349134071072739518485727733430480599485818426359808000000000000000000000 : Int) = (1391020388915591853120145977367953991059047952442809699971979291744263191173865147126331194996307365719568497523076389340848996608444068624411227219462198489307539149869 : Int) * 39084850842810241859095820111521601808111039600486867043916756382637402517295701769142096947644853230265775569705338587703980656242677469561371848867840000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogP6) / ((1 : Rat) - (q11EdgeS004G015082P05LogY ^ 2))))) + ((q11EdgeS004G015082P05LogUp - q11EdgeS004G015082P05LogDown) / q11EdgeS004G015082P05LogDown)) + ((q11EdgeS004G015082P05LogK : Rat) * L2.hi)) = N3.frac (1391020388915591853120145977367953991059047952442809699971979291744263191173865147126331194996307365719568497523076389340848996608444068624411227219462198489307539149869) (1908439982559093840776163091382890713286671855492522804878747870245966919789829187946391452521721349134071072739518485727733430480599485818426359808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1908439982559093840776163091382890713286671855492522804878747870245966919789829187946391452521721349134071072739518485727733430480599485818426359808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (801410107764 : Int) * 1908439982559093840776163091382890713286671855492522804878747870245966919789829187946391452521721349134071072739518485727733430480599485818426359808000000000000000000000 ≤ (1391020388913917061128246252326997096696394881427482111735529704460083358724103813819840954468403606297188569948668411023154847963994685643669580673368911788509952633811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 535857186762611520626379297772689814036830821349302117300622592242561076592788432622753959655082068469449019207464026874960010416500205443684025026333473978191064334336 rfl
  have hInt114 : (1391020388913917061128246252326997096696394881427482111735529704460083358724103813819840954468403606297188569948668411023154847963994685643669580673368911788509952633811 : Int) * 1099511627776 < ((801410107764 : Int)+1) * 1908439982559093840776163091382890713286671855492522804878747870245966919789829187946391452521721349134071072739518485727733430480599485818426359808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1372582795796482320149783793610200899249841034143220687578125278003405843197040755323637492866639280664622053532054458852773420064099280374742334781666526021808935665663 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogP6) / ((1 : Rat) - (q11EdgeS004G015082P05LogY ^ 2))))) + ((q11EdgeS004G015082P05LogK : Rat) * L2.lo))) = N3.frac (801410107764) 1099511627776 := root129_rdn_cert (801410107764 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1908439982559093840776163091382890713286671855492522804878747870245966919789829187946391452521721349134071072739518485727733430480599485818426359808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((801410107766 : Int)-1) * 1908439982559093840776163091382890713286671855492522804878747870245966919789829187946391452521721349134071072739518485727733430480599485818426359808000000000000000000000 < (1391020388915591853120145977367953991059047952442809699971979291744263191173865147126331194996307365719568497523076389340848996608444068624411227219462198489307539149869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468870473403393766199559395720155274778320553595734202213833391944623483326127912969590578704212410581681546077152980116271528329979373234735539158140501741311407161343 rfl
  have hInt118 : (1391020388915591853120145977367953991059047952442809699971979291744263191173865147126331194996307365719568497523076389340848996608444068624411227219462198489307539149869 : Int) * 1099511627776 ≤ (801410107766 : Int) * 1908439982559093840776163091382890713286671855492522804878747870245966919789829187946391452521721349134071072739518485727733430480599485818426359808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1439569509155700074576603695662735438508351301896788602664914478301343436463701274976800873817508938552389526662365505611461902150620112583690820649859498258688592838656 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogP6) / ((1 : Rat) - (q11EdgeS004G015082P05LogY ^ 2))))) + ((q11EdgeS004G015082P05LogUp - q11EdgeS004G015082P05LogDown) / q11EdgeS004G015082P05LogDown)) + ((q11EdgeS004G015082P05LogK : Rat) * L2.hi))) = N3.frac (801410107766) 1099511627776 := root129_rup_cert (801410107766 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G015082P05LogPositive.lo = N3.frac (200352526941) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G015082P05LogPositive.hi = N3.frac (400705053883) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (801410107764 : Int) * 274877906944 = (200352526941 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogP6) / ((1 : Rat) - (q11EdgeS004G015082P05LogY ^ 2))))) + ((q11EdgeS004G015082P05LogK : Rat) * L2.lo))) = q11EdgeS004G015082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (801410107766 : Int) * 549755813888 = (400705053883 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082P05LogY * q11EdgeS004G015082P05LogP6) / ((1 : Rat) - (q11EdgeS004G015082P05LogY ^ 2))))) + ((q11EdgeS004G015082P05LogUp - q11EdgeS004G015082P05LogDown) / q11EdgeS004G015082P05LogDown)) + ((q11EdgeS004G015082P05LogK : Rat) * L2.hi))) = q11EdgeS004G015082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G015082P05LogValue : QI := ⟨((200352526941 : Rat) / 274877906944), ((400705053883 : Rat) / 549755813888)⟩
theorem q11EdgeS004G015082P05LogValue_exact : logI q11EdgeS004G015082P05LogArgument = q11EdgeS004G015082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G015082P05LogArgument q11EdgeS004G015082P05LogK q11EdgeS004G015082P05LogPositive q11EdgeS004G015082P05LogValue q11EdgeS004G015082P05LogK_exact q11EdgeS004G015082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P05LogArgument = N3.frac (15651917838384494962330754517171110569) (7551265824655431111825406665006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7551265824655431111825406665006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7551265824655431111825406665006249999 rfl
  have hInt7 : (0 : Int) * 7551265824655431111825406665006250000 < (15651917838384494962330754517171110569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15651917838384494962330754517171110568 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G015082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082P05LogPositive.lo = N3.frac (200352526941) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G015082P05LogPositive.hi = N3.frac (400705053883) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G015082P05LogValue.lo = N3.frac (200352526941) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G015082P05LogValue.hi = N3.frac (400705053883) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (200352526941 : Int) * 274877906944 = (200352526941 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G015082P05LogPositive.lo = q11EdgeS004G015082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (400705053883 : Int) * 549755813888 = (400705053883 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G015082P05LogPositive.hi = q11EdgeS004G015082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G015082P05AtanMagnitude : Rat := ((3424494047295965837 : Rat) / 1981100289843750000)
def q11EdgeS004G015082P05AtanReduced : Rat := ((1981100289843750000 : Rat) / 3424494047295965837)
def q11EdgeS004G015082P05AtanRatio : Rat := ((537706532391534163 : Rat) / 8830088384435681674)
def q11EdgeS004G015082P05AtanDown : Rat := ((66954548919 : Rat) / 1099511627776)
def q11EdgeS004G015082P05AtanUp : Rat := ((8369318615 : Rat) / 137438953472)
def q11EdgeS004G015082P05AtanIndex : Nat := 2
theorem q11EdgeS004G015082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G015082P05AtanArgument = q11EdgeS004G015082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G015082P05AtanArgument = N3.frac (3424494047295965837) (1981100289843750000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1981100289843750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1981100289843749999 rfl
  have hInt5 : (0 : Int) * 1981100289843750000 ≤ (3424494047295965837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3424494047295965837 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G015082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G015082P05AtanMagnitude = N3.frac (3424494047295965837) (1981100289843750000) := rfl
  have hInt8 : (1981100289843750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1981100289843750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3424494047295965837 : Int) * 1981100289843750000 = (3424494047295965837 : Int) * 1981100289843750000 := rfl
  have hBridge11 : q11EdgeS004G015082P05AtanArgument = q11EdgeS004G015082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G015082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G015082P05AtanMagnitude = q11EdgeS004G015082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G015082P05AtanMagnitude = N3.frac (3424494047295965837) (1981100289843750000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1981100289843750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1981100289843749999 rfl
  have hInt5 : (1 : Int) * 1981100289843750000 < (3424494047295965837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1443393757452215836 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G015082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1981100289843750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3424494047295965837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3424494047295965837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1981100289843750000 * (3424494047295965837 : Int) = (1981100289843750000 : Int) * 1 * (3424494047295965837 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G015082P05AtanMagnitude) = N3.frac (1981100289843750000) (3424494047295965837) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G015082P05AtanReduced = N3.frac (1981100289843750000) (3424494047295965837) := rfl
  have hInt14 : (3424494047295965837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3424494047295965837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1981100289843750000 : Int) * 3424494047295965837 = (1981100289843750000 : Int) * 3424494047295965837 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G015082P05AtanMagnitude) = q11EdgeS004G015082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G015082P05AtanIndex_exact : atIdx q11EdgeS004G015082P05AtanReduced = q11EdgeS004G015082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G015082P05AtanReduced = N3.frac (1981100289843750000) (3424494047295965837) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3424494047295965837 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3424494047295965836 rfl
  have hInt12 : (1 : Int) * 3424494047295965837 ≤ (1981100289843750000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12424308271454034163 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G015082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (3424494047295965837 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3424494047295965836 rfl
  have hInt24 : (3 : Int) * 3424494047295965837 ≤ (1981100289843750000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5575320176862102489 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G015082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (3424494047295965837 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3424494047295965836 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1981100289843750000 : Int) * 8 < (5 : Int) * 3424494047295965837 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273667917729829184 rfl
  have hBridge37 : q11EdgeS004G015082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G015082P05AtanIndex]
theorem q11EdgeS004G015082P05AtanRatio_exact : (q11EdgeS004G015082P05AtanReduced - (q11EdgeS004G015082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G015082P05AtanReduced * ((q11EdgeS004G015082P05AtanIndex : Rat) / 4)) = q11EdgeS004G015082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G015082P05AtanReduced = N3.frac (1981100289843750000) (3424494047295965837) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G015082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G015082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G015082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G015082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3424494047295965837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6848988094591931674 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1981100289843750000 : Int) * 2 - (1 : Int) * 3424494047295965837) * (6848988094591931674 : Int) = (537706532391534163 : Int) * 3424494047295965837 * 2 := rfl
  have hBridge16 : (q11EdgeS004G015082P05AtanReduced - ((q11EdgeS004G015082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (537706532391534163) (6848988094591931674) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3424494047295965837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3424494047295965837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1981100289843750000 : Int) * (1 : Int) * (3424494047295965837 : Int) = (990550144921875000 : Int) * 3424494047295965837 * 2 := rfl
  have hBridge22 : (q11EdgeS004G015082P05AtanReduced * ((q11EdgeS004G015082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (990550144921875000) (3424494047295965837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3424494047295965837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3424494047295965837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3424494047295965837 + (990550144921875000 : Int) * 1) * (3424494047295965837 : Int) = (4415044192217840837 : Int) * 1 * 3424494047295965837 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G015082P05AtanReduced * ((q11EdgeS004G015082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4415044192217840837) (3424494047295965837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6848988094591931674 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3424494047295965837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8830088384435681674 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4415044192217840837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (537706532391534163 : Int) * 3424494047295965837 * (8830088384435681674 : Int) = (537706532391534163 : Int) * 6848988094591931674 * (4415044192217840837 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G015082P05AtanReduced - ((q11EdgeS004G015082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082P05AtanReduced * ((q11EdgeS004G015082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (537706532391534163) (8830088384435681674) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G015082P05AtanRatio = N3.frac (537706532391534163) (8830088384435681674) := rfl
  have hInt35 : (8830088384435681674 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8830088384435681674 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (537706532391534163 : Int) * 8830088384435681674 = (537706532391534163 : Int) * 8830088384435681674 := rfl
  have hBridge38 : ((q11EdgeS004G015082P05AtanReduced - ((q11EdgeS004G015082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082P05AtanReduced * ((q11EdgeS004G015082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G015082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G015082P05AtanDown_exact : rdn q11EdgeS004G015082P05AtanRatio = q11EdgeS004G015082P05AtanDown := by
  have hBridge1 : q11EdgeS004G015082P05AtanRatio = N3.frac (537706532391534163) (8830088384435681674) := rfl
  have hInt2 : 0 < (8830088384435681674 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (66954548919 : Int) * 8830088384435681674 ≤ (537706532391534163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 811670871098901082 rfl
  have hInt4 : (537706532391534163 : Int) * 1099511627776 < ((66954548919 : Int)+1) * 8830088384435681674 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8018417513336780591 rfl
  have hBridge5 : (rdn q11EdgeS004G015082P05AtanRatio) = N3.frac (66954548919) 1099511627776 := root129_rdn_cert (66954548919 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082P05AtanDown = N3.frac (66954548919) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66954548919 : Int) * 1099511627776 = (66954548919 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G015082P05AtanRatio) = q11EdgeS004G015082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G015082P05AtanUp_exact : rup q11EdgeS004G015082P05AtanRatio = q11EdgeS004G015082P05AtanUp := by
  have hBridge1 : q11EdgeS004G015082P05AtanRatio = N3.frac (537706532391534163) (8830088384435681674) := rfl
  have hInt2 : 0 < (8830088384435681674 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((66954548920 : Int)-1) * 8830088384435681674 < (537706532391534163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 811670871098901081 rfl
  have hInt4 : (537706532391534163 : Int) * 1099511627776 ≤ (66954548920 : Int) * 8830088384435681674 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8018417513336780592 rfl
  have hBridge5 : (rup q11EdgeS004G015082P05AtanRatio) = N3.frac (66954548920) 1099511627776 := root129_rup_cert (66954548920 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082P05AtanUp = N3.frac (8369318615) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66954548920 : Int) * 137438953472 = (8369318615 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G015082P05AtanRatio) = q11EdgeS004G015082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G015082P05AtanH0 : Rat := ((992940081639915183853514994633339081680723936140552908316879498347657590816240446018758256253955232310082551206417428502957 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G015082P05AtanH1 : Rat := ((820530178075877615064260408072137099421472790370105362557984881137047537954229093212593888658297769 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G015082P05AtanH2 : Rat := ((135687912081224072755141512135083265987407471055438513772529934332521300877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G015082P05AtanH3 : Rat := ((16030291787712562640555548697412867032090057334375 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G015082P05AtanH4 : Rat := ((13257837811172400045150887 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G015082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082P05AtanP1 : Rat := ((4482911620946764068561 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G015082P05AtanP2 : Rat := ((20096496601219543689597529359158177908610721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G015082P05AtanP3 : Rat := ((90090818153924239463187361025412599353228542770189776249103642481 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G015082P05AtanP4 : Rat := ((403869175642828671224583695080282157444445112377524029876284807650088139604676316139841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G015082P05AtanP5 : Rat := ((1810509820831426443799827471669182001804043473639365929285219836981260937035976408664461471062453335387638801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G015082P05AtanP6 : Rat := ((8116355515643445310225531978402125061529580164829867854788535542320159728354350773511943282364544557550118672503573209301867835361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G015082P05AtanH6_exact : hsum (-q11EdgeS004G015082P05AtanDown ^ 2) 6 0 = q11EdgeS004G015082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G015082P05AtanDown = N3.frac (66954548919) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66954548919 : Int) * (66954548919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4482911620946764068561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanDown) = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P05AtanDown ^ 2) = (q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanDown) := pow_two q11EdgeS004G015082P05AtanDown
  have hBridge8 : (q11EdgeS004G015082P05AtanDown ^ 2) = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P05AtanDown ^ 2)) = N3.frac (-4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G015082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G015082P05AtanH5_exact : hsum (-q11EdgeS004G015082P05AtanDown ^ 2) 5 1 = q11EdgeS004G015082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G015082P05AtanDown = N3.frac (66954548919) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66954548919 : Int) * (66954548919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4482911620946764068561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanDown) = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P05AtanDown ^ 2) = (q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanDown) := pow_two q11EdgeS004G015082P05AtanDown
  have hBridge8 : (q11EdgeS004G015082P05AtanDown ^ 2) = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P05AtanDown ^ 2)) = N3.frac (-4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4482911620946764068561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P05AtanDown ^ 2)) * q11EdgeS004G015082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082P05AtanDown ^ 2)) * q11EdgeS004G015082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082P05AtanDown ^ 2)) * q11EdgeS004G015082P05AtanH6)) = q11EdgeS004G015082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P05AtanDown ^ 2) 5 0 q11EdgeS004G015082P05AtanH6 q11EdgeS004G015082P05AtanH5 q11EdgeS004G015082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_60eefea51ed294f3 : q11EdgeS004G015082P05AtanH4 = N3.frac (13257837811172400045150887) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G015082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P05AtanH4_exact : hsum (-q11EdgeS004G015082P05AtanDown ^ 2) 4 2 = q11EdgeS004G015082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G015082P05AtanDown = N3.frac (66954548919) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66954548919 : Int) * (66954548919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4482911620946764068561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanDown) = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P05AtanDown ^ 2) = (q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanDown) := pow_two q11EdgeS004G015082P05AtanDown
  have hBridge8 : (q11EdgeS004G015082P05AtanDown ^ 2) = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P05AtanDown ^ 2)) = N3.frac (-4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P05AtanH4 = N3.frac (13257837811172400045150887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_60eefea51ed294f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4482911620946764068561 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4482911620946764068561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P05AtanDown ^ 2)) * q11EdgeS004G015082P05AtanH5) = N3.frac (-4482911620946764068561) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4482911620946764068561 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13257837811172400045150887 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082P05AtanDown ^ 2)) * q11EdgeS004G015082P05AtanH5)) = N3.frac (13257837811172400045150887) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13257837811172400045150887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13257837811172400045150887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082P05AtanDown ^ 2)) * q11EdgeS004G015082P05AtanH5)) = q11EdgeS004G015082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P05AtanDown ^ 2) 4 1 q11EdgeS004G015082P05AtanH5 q11EdgeS004G015082P05AtanH4 q11EdgeS004G015082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_04332ff13edfff39 : q11EdgeS004G015082P05AtanH3 = N3.frac (16030291787712562640555548697412867032090057334375) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G015082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P05AtanH3_exact : hsum (-q11EdgeS004G015082P05AtanDown ^ 2) 3 3 = q11EdgeS004G015082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G015082P05AtanDown = N3.frac (66954548919) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66954548919 : Int) * (66954548919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4482911620946764068561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanDown) = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P05AtanDown ^ 2) = (q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanDown) := pow_two q11EdgeS004G015082P05AtanDown
  have hBridge8 : (q11EdgeS004G015082P05AtanDown ^ 2) = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P05AtanDown ^ 2)) = N3.frac (-4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P05AtanH3 = N3.frac (16030291787712562640555548697412867032090057334375) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_04332ff13edfff39
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P05AtanH4 = N3.frac (13257837811172400045150887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_60eefea51ed294f3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4482911620946764068561 : Int) * (13257837811172400045150887 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-6603746132481351383569208923749454875028662623 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P05AtanDown ^ 2)) * q11EdgeS004G015082P05AtanH4) = N3.frac (-6603746132481351383569208923749454875028662623) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-6603746132481351383569208923749454875028662623 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16030291787712562640555548697412867032090057334375 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082P05AtanDown ^ 2)) * q11EdgeS004G015082P05AtanH4)) = N3.frac (16030291787712562640555548697412867032090057334375) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16030291787712562640555548697412867032090057334375 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16030291787712562640555548697412867032090057334375 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082P05AtanDown ^ 2)) * q11EdgeS004G015082P05AtanH4)) = q11EdgeS004G015082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P05AtanDown ^ 2) 3 2 q11EdgeS004G015082P05AtanH4 q11EdgeS004G015082P05AtanH3 q11EdgeS004G015082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a428dd1dad995938 : q11EdgeS004G015082P05AtanH2 = N3.frac (135687912081224072755141512135083265987407471055438513772529934332521300877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G015082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P05AtanH2_exact : hsum (-q11EdgeS004G015082P05AtanDown ^ 2) 2 4 = q11EdgeS004G015082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G015082P05AtanDown = N3.frac (66954548919) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66954548919 : Int) * (66954548919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4482911620946764068561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanDown) = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P05AtanDown ^ 2) = (q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanDown) := pow_two q11EdgeS004G015082P05AtanDown
  have hBridge8 : (q11EdgeS004G015082P05AtanDown ^ 2) = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P05AtanDown ^ 2)) = N3.frac (-4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P05AtanH2 = N3.frac (135687912081224072755141512135083265987407471055438513772529934332521300877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a428dd1dad995938
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P05AtanH3 = N3.frac (16030291787712562640555548697412867032090057334375) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_04332ff13edfff39
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4482911620946764068561 : Int) * (16030291787712562640555548697412867032090057334375 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-71862381342304124554479084424291946261757800796829200566748633402084375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P05AtanDown ^ 2)) * q11EdgeS004G015082P05AtanH3) = N3.frac (-71862381342304124554479084424291946261757800796829200566748633402084375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-71862381342304124554479084424291946261757800796829200566748633402084375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135687912081224072755141512135083265987407471055438513772529934332521300877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082P05AtanDown ^ 2)) * q11EdgeS004G015082P05AtanH3)) = N3.frac (135687912081224072755141512135083265987407471055438513772529934332521300877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135687912081224072755141512135083265987407471055438513772529934332521300877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135687912081224072755141512135083265987407471055438513772529934332521300877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082P05AtanDown ^ 2)) * q11EdgeS004G015082P05AtanH3)) = q11EdgeS004G015082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P05AtanDown ^ 2) 2 3 q11EdgeS004G015082P05AtanH3 q11EdgeS004G015082P05AtanH2 q11EdgeS004G015082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6b2558e5a71bab83 : q11EdgeS004G015082P05AtanH1 = N3.frac (820530178075877615064260408072137099421472790370105362557984881137047537954229093212593888658297769) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G015082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P05AtanH1_exact : hsum (-q11EdgeS004G015082P05AtanDown ^ 2) 1 5 = q11EdgeS004G015082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G015082P05AtanDown = N3.frac (66954548919) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66954548919 : Int) * (66954548919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4482911620946764068561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanDown) = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P05AtanDown ^ 2) = (q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanDown) := pow_two q11EdgeS004G015082P05AtanDown
  have hBridge8 : (q11EdgeS004G015082P05AtanDown ^ 2) = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P05AtanDown ^ 2)) = N3.frac (-4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P05AtanH1 = N3.frac (820530178075877615064260408072137099421472790370105362557984881137047537954229093212593888658297769) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6b2558e5a71bab83
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P05AtanH2 = N3.frac (135687912081224072755141512135083265987407471055438513772529934332521300877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a428dd1dad995938
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4482911620946764068561 : Int) * (135687912081224072755141512135083265987407471055438513772529934332521300877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-608276917890922219274316267713488233522816912401984623875379291502352157105839515415504937427997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P05AtanDown ^ 2)) * q11EdgeS004G015082P05AtanH2) = N3.frac (-608276917890922219274316267713488233522816912401984623875379291502352157105839515415504937427997) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-608276917890922219274316267713488233522816912401984623875379291502352157105839515415504937427997 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820530178075877615064260408072137099421472790370105362557984881137047537954229093212593888658297769 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082P05AtanDown ^ 2)) * q11EdgeS004G015082P05AtanH2)) = N3.frac (820530178075877615064260408072137099421472790370105362557984881137047537954229093212593888658297769) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820530178075877615064260408072137099421472790370105362557984881137047537954229093212593888658297769 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820530178075877615064260408072137099421472790370105362557984881137047537954229093212593888658297769 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082P05AtanDown ^ 2)) * q11EdgeS004G015082P05AtanH2)) = q11EdgeS004G015082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P05AtanDown ^ 2) 1 4 q11EdgeS004G015082P05AtanH2 q11EdgeS004G015082P05AtanH1 q11EdgeS004G015082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_47ba8a64fdfe7d37 : q11EdgeS004G015082P05AtanH0 = N3.frac (992940081639915183853514994633339081680723936140552908316879498347657590816240446018758256253955232310082551206417428502957) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G015082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P05AtanH0_exact : hsum (-q11EdgeS004G015082P05AtanDown ^ 2) 0 6 = q11EdgeS004G015082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G015082P05AtanDown = N3.frac (66954548919) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66954548919 : Int) * (66954548919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4482911620946764068561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanDown) = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P05AtanDown ^ 2) = (q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanDown) := pow_two q11EdgeS004G015082P05AtanDown
  have hBridge8 : (q11EdgeS004G015082P05AtanDown ^ 2) = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P05AtanDown ^ 2)) = N3.frac (-4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P05AtanH0 = N3.frac (992940081639915183853514994633339081680723936140552908316879498347657590816240446018758256253955232310082551206417428502957) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_47ba8a64fdfe7d37
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P05AtanH1 = N3.frac (820530178075877615064260408072137099421472790370105362557984881137047537954229093212593888658297769) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6b2558e5a71bab83
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4482911620946764068561 : Int) * (820530178075877615064260408072137099421472790370105362557984881137047537954229093212593888658297769 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1226121423544623164013886587820489936212794098698144122924353920491743660243413913655204758897832792740170003090356446803 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P05AtanDown ^ 2)) * q11EdgeS004G015082P05AtanH1) = N3.frac (-1226121423544623164013886587820489936212794098698144122924353920491743660243413913655204758897832792740170003090356446803) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1226121423544623164013886587820489936212794098698144122924353920491743660243413913655204758897832792740170003090356446803 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992940081639915183853514994633339081680723936140552908316879498347657590816240446018758256253955232310082551206417428502957 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082P05AtanDown ^ 2)) * q11EdgeS004G015082P05AtanH1)) = N3.frac (992940081639915183853514994633339081680723936140552908316879498347657590816240446018758256253955232310082551206417428502957) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992940081639915183853514994633339081680723936140552908316879498347657590816240446018758256253955232310082551206417428502957 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992940081639915183853514994633339081680723936140552908316879498347657590816240446018758256253955232310082551206417428502957 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082P05AtanDown ^ 2)) * q11EdgeS004G015082P05AtanH1)) = q11EdgeS004G015082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P05AtanDown ^ 2) 0 5 q11EdgeS004G015082P05AtanH1 q11EdgeS004G015082P05AtanH0 q11EdgeS004G015082P05AtanH1_exact hBridge33
theorem q11EdgeS004G015082P05AtanP0_exact : (q11EdgeS004G015082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G015082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G015082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f523fcf2906a9971 : q11EdgeS004G015082P05AtanP1 = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G015082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P05AtanP1_exact : (q11EdgeS004G015082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G015082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G015082P05AtanP1 = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f523fcf2906a9971
  have hBridge2 : q11EdgeS004G015082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082P05AtanDown = N3.frac (66954548919) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66954548919 : Int) * (66954548919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4482911620946764068561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanDown) = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P05AtanDown ^ 2) = (q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanDown) := pow_two q11EdgeS004G015082P05AtanDown
  have hBridge10 : (q11EdgeS004G015082P05AtanDown ^ 2) = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4482911620946764068561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4482911620946764068561 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P05AtanP0 * (q11EdgeS004G015082P05AtanDown ^ 2)) = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4482911620946764068561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4482911620946764068561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P05AtanP0 * (q11EdgeS004G015082P05AtanDown ^ 2)) = q11EdgeS004G015082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P05AtanDown ^ 2) 0 q11EdgeS004G015082P05AtanP0 q11EdgeS004G015082P05AtanP1 q11EdgeS004G015082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8aa9b74126ff7ba9 : q11EdgeS004G015082P05AtanP2 = N3.frac (20096496601219543689597529359158177908610721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G015082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P05AtanP2_exact : (q11EdgeS004G015082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G015082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G015082P05AtanP2 = N3.frac (20096496601219543689597529359158177908610721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8aa9b74126ff7ba9
  have hBridge2 : q11EdgeS004G015082P05AtanP1 = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f523fcf2906a9971
  have hBridge3 : q11EdgeS004G015082P05AtanDown = N3.frac (66954548919) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66954548919 : Int) * (66954548919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4482911620946764068561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanDown) = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P05AtanDown ^ 2) = (q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanDown) := pow_two q11EdgeS004G015082P05AtanDown
  have hBridge10 : (q11EdgeS004G015082P05AtanDown ^ 2) = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4482911620946764068561 : Int) * (4482911620946764068561 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (20096496601219543689597529359158177908610721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P05AtanP1 * (q11EdgeS004G015082P05AtanDown ^ 2)) = N3.frac (20096496601219543689597529359158177908610721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20096496601219543689597529359158177908610721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (20096496601219543689597529359158177908610721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P05AtanP1 * (q11EdgeS004G015082P05AtanDown ^ 2)) = q11EdgeS004G015082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P05AtanDown ^ 2) 1 q11EdgeS004G015082P05AtanP1 q11EdgeS004G015082P05AtanP2 q11EdgeS004G015082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_90db705c0153774b : q11EdgeS004G015082P05AtanP3 = N3.frac (90090818153924239463187361025412599353228542770189776249103642481) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G015082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P05AtanP3_exact : (q11EdgeS004G015082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G015082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G015082P05AtanP3 = N3.frac (90090818153924239463187361025412599353228542770189776249103642481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_90db705c0153774b
  have hBridge2 : q11EdgeS004G015082P05AtanP2 = N3.frac (20096496601219543689597529359158177908610721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8aa9b74126ff7ba9
  have hBridge3 : q11EdgeS004G015082P05AtanDown = N3.frac (66954548919) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66954548919 : Int) * (66954548919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4482911620946764068561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanDown) = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P05AtanDown ^ 2) = (q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanDown) := pow_two q11EdgeS004G015082P05AtanDown
  have hBridge10 : (q11EdgeS004G015082P05AtanDown ^ 2) = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20096496601219543689597529359158177908610721 : Int) * (4482911620946764068561 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (90090818153924239463187361025412599353228542770189776249103642481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P05AtanP2 * (q11EdgeS004G015082P05AtanDown ^ 2)) = N3.frac (90090818153924239463187361025412599353228542770189776249103642481) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90090818153924239463187361025412599353228542770189776249103642481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (90090818153924239463187361025412599353228542770189776249103642481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P05AtanP2 * (q11EdgeS004G015082P05AtanDown ^ 2)) = q11EdgeS004G015082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P05AtanDown ^ 2) 2 q11EdgeS004G015082P05AtanP2 q11EdgeS004G015082P05AtanP3 q11EdgeS004G015082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b635d189c540d036 : q11EdgeS004G015082P05AtanP4 = N3.frac (403869175642828671224583695080282157444445112377524029876284807650088139604676316139841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G015082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P05AtanP4_exact : (q11EdgeS004G015082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G015082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G015082P05AtanP4 = N3.frac (403869175642828671224583695080282157444445112377524029876284807650088139604676316139841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b635d189c540d036
  have hBridge2 : q11EdgeS004G015082P05AtanP3 = N3.frac (90090818153924239463187361025412599353228542770189776249103642481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_90db705c0153774b
  have hBridge3 : q11EdgeS004G015082P05AtanDown = N3.frac (66954548919) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66954548919 : Int) * (66954548919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4482911620946764068561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanDown) = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P05AtanDown ^ 2) = (q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanDown) := pow_two q11EdgeS004G015082P05AtanDown
  have hBridge10 : (q11EdgeS004G015082P05AtanDown ^ 2) = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (90090818153924239463187361025412599353228542770189776249103642481 : Int) * (4482911620946764068561 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (403869175642828671224583695080282157444445112377524029876284807650088139604676316139841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P05AtanP3 * (q11EdgeS004G015082P05AtanDown ^ 2)) = N3.frac (403869175642828671224583695080282157444445112377524029876284807650088139604676316139841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (403869175642828671224583695080282157444445112377524029876284807650088139604676316139841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (403869175642828671224583695080282157444445112377524029876284807650088139604676316139841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P05AtanP3 * (q11EdgeS004G015082P05AtanDown ^ 2)) = q11EdgeS004G015082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P05AtanDown ^ 2) 3 q11EdgeS004G015082P05AtanP3 q11EdgeS004G015082P05AtanP4 q11EdgeS004G015082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7fd4a8c8dcc91bce : q11EdgeS004G015082P05AtanP5 = N3.frac (1810509820831426443799827471669182001804043473639365929285219836981260937035976408664461471062453335387638801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G015082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P05AtanP5_exact : (q11EdgeS004G015082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G015082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G015082P05AtanP5 = N3.frac (1810509820831426443799827471669182001804043473639365929285219836981260937035976408664461471062453335387638801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7fd4a8c8dcc91bce
  have hBridge2 : q11EdgeS004G015082P05AtanP4 = N3.frac (403869175642828671224583695080282157444445112377524029876284807650088139604676316139841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b635d189c540d036
  have hBridge3 : q11EdgeS004G015082P05AtanDown = N3.frac (66954548919) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66954548919 : Int) * (66954548919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4482911620946764068561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanDown) = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P05AtanDown ^ 2) = (q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanDown) := pow_two q11EdgeS004G015082P05AtanDown
  have hBridge10 : (q11EdgeS004G015082P05AtanDown ^ 2) = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (403869175642828671224583695080282157444445112377524029876284807650088139604676316139841 : Int) * (4482911620946764068561 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1810509820831426443799827471669182001804043473639365929285219836981260937035976408664461471062453335387638801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P05AtanP4 * (q11EdgeS004G015082P05AtanDown ^ 2)) = N3.frac (1810509820831426443799827471669182001804043473639365929285219836981260937035976408664461471062453335387638801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1810509820831426443799827471669182001804043473639365929285219836981260937035976408664461471062453335387638801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1810509820831426443799827471669182001804043473639365929285219836981260937035976408664461471062453335387638801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P05AtanP4 * (q11EdgeS004G015082P05AtanDown ^ 2)) = q11EdgeS004G015082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P05AtanDown ^ 2) 4 q11EdgeS004G015082P05AtanP4 q11EdgeS004G015082P05AtanP5 q11EdgeS004G015082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e8ec1d19628cd5b8 : q11EdgeS004G015082P05AtanP6 = N3.frac (8116355515643445310225531978402125061529580164829867854788535542320159728354350773511943282364544557550118672503573209301867835361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G015082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P05AtanP6_exact : (q11EdgeS004G015082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G015082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G015082P05AtanP6 = N3.frac (8116355515643445310225531978402125061529580164829867854788535542320159728354350773511943282364544557550118672503573209301867835361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e8ec1d19628cd5b8
  have hBridge2 : q11EdgeS004G015082P05AtanP5 = N3.frac (1810509820831426443799827471669182001804043473639365929285219836981260937035976408664461471062453335387638801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7fd4a8c8dcc91bce
  have hBridge3 : q11EdgeS004G015082P05AtanDown = N3.frac (66954548919) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66954548919 : Int) * (66954548919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4482911620946764068561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanDown) = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P05AtanDown ^ 2) = (q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanDown) := pow_two q11EdgeS004G015082P05AtanDown
  have hBridge10 : (q11EdgeS004G015082P05AtanDown ^ 2) = N3.frac (4482911620946764068561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1810509820831426443799827471669182001804043473639365929285219836981260937035976408664461471062453335387638801 : Int) * (4482911620946764068561 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8116355515643445310225531978402125061529580164829867854788535542320159728354350773511943282364544557550118672503573209301867835361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P05AtanP5 * (q11EdgeS004G015082P05AtanDown ^ 2)) = N3.frac (8116355515643445310225531978402125061529580164829867854788535542320159728354350773511943282364544557550118672503573209301867835361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8116355515643445310225531978402125061529580164829867854788535542320159728354350773511943282364544557550118672503573209301867835361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8116355515643445310225531978402125061529580164829867854788535542320159728354350773511943282364544557550118672503573209301867835361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P05AtanP5 * (q11EdgeS004G015082P05AtanDown ^ 2)) = q11EdgeS004G015082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P05AtanDown ^ 2) 5 q11EdgeS004G015082P05AtanP5 q11EdgeS004G015082P05AtanP6 q11EdgeS004G015082P05AtanP5_exact hBridge19
def q11EdgeS004G015082P05AtanSeries : QI := ⟨((1044831207830003476197032311279675182468934354072796459009214323498761912778159400828756758838958592508323293996605341414830762160300399264376684454989282110889 : Rat) / (5005 * 2 ^ 520)), ((1044831207845628246130094112829027241205363214890497284731635790066584352084419740238453240603911002879145937281613273831459620652683252647448104300995908506199 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G015082P05AtanShifted : QI := ⟨((859251582991428595277968989481858848024504295576090765489408708500509511791558344463206868224116096050631979836863475617972395079433527041961521679405975477445892343482368857 : Rat) / (477313995361328125 * 2 ^ 520)), ((171850316598583737891619817139494421840850777243563680980431756737761186207899490552040564615843060302069361451720290766456027296824663824955516113014677404762916690929264059 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G015082P05AtanPositive : QI := ⟨((342846860700538416107779485701958877202025507510479131417074517188296972773982768394817345333043325286523456903787555775993510824502716072980123264287876909536748192007313989 : Rat) / (95462799072265625 * 2 ^ 520)), ((1714234303504182174727219184721667742219585135410434363376544807850004052753534886919743256345818529965927495346721332247545389454232591525417241391612874290168386711492934823 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G015082P05AtanValue : QI := ⟨((1150450916111 : Rat) / 1099511627776), ((1150450916113 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1bd98c6a73111771 : q11EdgeS004G015082P05AtanSeries.lo = N3.frac (1044831207830003476197032311279675182468934354072796459009214323498761912778159400828756758838958592508323293996605341414830762160300399264376684454989282110889) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f4827d589d095de : q11EdgeS004G015082P05AtanSeries.hi = N3.frac (1044831207845628246130094112829027241205363214890497284731635790066584352084419740238453240603911002879145937281613273831459620652683252647448104300995908506199) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P05AtanSeries_exact : atser q11EdgeS004G015082P05AtanRatio = q11EdgeS004G015082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G015082P05AtanRatio q11EdgeS004G015082P05AtanDown q11EdgeS004G015082P05AtanUp q11EdgeS004G015082P05AtanH0 q11EdgeS004G015082P05AtanP6 q11EdgeS004G015082P05AtanSeries
    q11EdgeS004G015082P05AtanDown_exact q11EdgeS004G015082P05AtanUp_exact q11EdgeS004G015082P05AtanH0_exact q11EdgeS004G015082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P05AtanDown = N3.frac (66954548919) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G015082P05AtanUp = N3.frac (8369318615) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G015082P05AtanH0 = N3.frac (992940081639915183853514994633339081680723936140552908316879498347657590816240446018758256253955232310082551206417428502957) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_47ba8a64fdfe7d37
  have hBridge7 : q11EdgeS004G015082P05AtanP6 = N3.frac (8116355515643445310225531978402125061529580164829867854788535542320159728354350773511943282364544557550118672503573209301867835361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e8ec1d19628cd5b8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (66954548919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66954548919 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G015082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (66954548919 : Int) * (992940081639915183853514994633339081680723936140552908316879498347657590816240446018758256253955232310082551206417428502957 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (66481855269795554920331048638277924012706567521656881759610230325546419833367656082629328459990583288941431551678398183435419392653483 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanH0) = N3.frac (66481855269795554920331048638277924012706567521656881759610230325546419833367656082629328459990583288941431551678398183435419392653483) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (66954548919 : Int) * (8116355515643445310225531978402125061529580164829867854788535542320159728354350773511943282364544557550118672503573209301867835361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (543426922416144528785196511770723933885738160111633470595744591368645329291995130231590895929830328569644631452395832644499735820750712524759 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanP6) = N3.frac (543426922416144528785196511770723933885738160111633470595744591368645329291995130231590895929830328569644631452395832644499735820750712524759) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (543426922416144528785196511770723933885738160111633470595744591368645329291995130231590895929830328569644631452395832644499735820750712524759 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (543426922416144528785196511770723933885738160111633470595744591368645329291995130231590895929830328569644631452395832644499735820750712524759 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanP6) / (13 : Rat)) = N3.frac (543426922416144528785196511770723933885738160111633470595744591368645329291995130231590895929830328569644631452395832644499735820750712524759) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((66481855269795554920331048638277924012706567521656881759610230325546419833367656082629328459990583288941431551678398183435419392653483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (543426922416144528785196511770723933885738160111633470595744591368645329291995130231590895929830328569644631452395832644499735820750712524759 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1044831207830003476197032311279675182468934354072796459009214323498761912778159400828756758838958592508323293996605341414830762160300399264376684454989282110889 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanH0) - ((q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanP6) / (13 : Rat))) = N3.frac (1044831207830003476197032311279675182468934354072796459009214323498761912778159400828756758838958592508323293996605341414830762160300399264376684454989282110889) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((66481855269795554920331048638277924012706567521656881759610230325546419833367656082629328459990583288941431551678398183435419392653483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (543426922416144528785196511770723933885738160111633470595744591368645329291995130231590895929830328569644631452395832644499735820750712524759 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1044831207830003894635762571710962347070248417530225551027597609456534271501494754685660313675208870833313159965958340041196980505091535529173266433037926175319 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanH0) + ((q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanP6) / (13 : Rat))) = N3.frac (1044831207830003894635762571710962347070248417530225551027597609456534271501494754685660313675208870833313159965958340041196980505091535529173266433037926175319) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8369318615 : Int) * 1099511627776 - (66954548919 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G015082P05AtanUp - q11EdgeS004G015082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1044831207830003894635762571710962347070248417530225551027597609456534271501494754685660313675208870833313159965958340041196980505091535529173266433037926175319 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1044831207845628246130094112829027241205363214890497284731635790066584352084419740238453240603911002879145937281613273831459620652683252647448104300995908506199 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanH0) + ((q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G015082P05AtanUp - q11EdgeS004G015082P05AtanDown)) = N3.frac (1044831207845628246130094112829027241205363214890497284731635790066584352084419740238453240603911002879145937281613273831459620652683252647448104300995908506199) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G015082P05AtanSeries.lo = N3.frac (1044831207830003476197032311279675182468934354072796459009214323498761912778159400828756758838958592508323293996605341414830762160300399264376684454989282110889) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1bd98c6a73111771
  have hBridge52 : q11EdgeS004G015082P05AtanSeries.hi = N3.frac (1044831207845628246130094112829027241205363214890497284731635790066584352084419740238453240603911002879145937281613273831459620652683252647448104300995908506199) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f4827d589d095de
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1044831207830003476197032311279675182468934354072796459009214323498761912778159400828756758838958592508323293996605341414830762160300399264376684454989282110889 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1044831207830003476197032311279675182468934354072796459009214323498761912778159400828756758838958592508323293996605341414830762160300399264376684454989282110889 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanH0) - ((q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanP6) / (13 : Rat))) = q11EdgeS004G015082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1044831207845628246130094112829027241205363214890497284731635790066584352084419740238453240603911002879145937281613273831459620652683252647448104300995908506199 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1044831207845628246130094112829027241205363214890497284731635790066584352084419740238453240603911002879145937281613273831459620652683252647448104300995908506199 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanH0) + ((q11EdgeS004G015082P05AtanDown * q11EdgeS004G015082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G015082P05AtanUp - q11EdgeS004G015082P05AtanDown)) = q11EdgeS004G015082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_107ad36e92ce49eb : q11EdgeS004G015082P05AtanShifted.lo = N3.frac (859251582991428595277968989481858848024504295576090765489408708500509511791558344463206868224116096050631979836863475617972395079433527041961521679405975477445892343482368857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_78819ab6b526f6a2 : q11EdgeS004G015082P05AtanShifted.hi = N3.frac (171850316598583737891619817139494421840850777243563680980431756737761186207899490552040564615843060302069361451720290766456027296824663824955516113014677404762916690929264059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P05AtanShifted_exact : atanS q11EdgeS004G015082P05AtanReduced = q11EdgeS004G015082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G015082P05AtanReduced q11EdgeS004G015082P05AtanRatio q11EdgeS004G015082P05AtanIndex q11EdgeS004G015082P05AtanSeries q11EdgeS004G015082P05AtanShifted
    q11EdgeS004G015082P05AtanIndex_exact q11EdgeS004G015082P05AtanRatio_exact q11EdgeS004G015082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G015082P05AtanSeries.lo = N3.frac (1044831207830003476197032311279675182468934354072796459009214323498761912778159400828756758838958592508323293996605341414830762160300399264376684454989282110889) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1bd98c6a73111771
  have hBridge9 : q11EdgeS004G015082P05AtanSeries.hi = N3.frac (1044831207845628246130094112829027241205363214890497284731635790066584352084419740238453240603911002879145937281613273831459620652683252647448104300995908506199) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f4827d589d095de
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1044831207830003476197032311279675182468934354072796459009214323498761912778159400828756758838958592508323293996605341414830762160300399264376684454989282110889 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (859251582991428595277968989481858848024504295576090765489408708500509511791558344463206868224116096050631979836863475617972395079433527041961521679405975477445892343482368857 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G015082P05AtanSeries.lo) = N3.frac (859251582991428595277968989481858848024504295576090765489408708500509511791558344463206868224116096050631979836863475617972395079433527041961521679405975477445892343482368857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1044831207845628246130094112829027241205363214890497284731635790066584352084419740238453240603911002879145937281613273831459620652683252647448104300995908506199 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (171850316598583737891619817139494421840850777243563680980431756737761186207899490552040564615843060302069361451720290766456027296824663824955516113014677404762916690929264059 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G015082P05AtanSeries.hi) = N3.frac (171850316598583737891619817139494421840850777243563680980431756737761186207899490552040564615843060302069361451720290766456027296824663824955516113014677404762916690929264059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G015082P05AtanShifted.lo = N3.frac (859251582991428595277968989481858848024504295576090765489408708500509511791558344463206868224116096050631979836863475617972395079433527041961521679405975477445892343482368857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_107ad36e92ce49eb
  have hBridge21 : q11EdgeS004G015082P05AtanShifted.hi = N3.frac (171850316598583737891619817139494421840850777243563680980431756737761186207899490552040564615843060302069361451720290766456027296824663824955516113014677404762916690929264059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78819ab6b526f6a2
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (859251582991428595277968989481858848024504295576090765489408708500509511791558344463206868224116096050631979836863475617972395079433527041961521679405975477445892343482368857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (859251582991428595277968989481858848024504295576090765489408708500509511791558344463206868224116096050631979836863475617972395079433527041961521679405975477445892343482368857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G015082P05AtanSeries.lo) = q11EdgeS004G015082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (171850316598583737891619817139494421840850777243563680980431756737761186207899490552040564615843060302069361451720290766456027296824663824955516113014677404762916690929264059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (171850316598583737891619817139494421840850777243563680980431756737761186207899490552040564615843060302069361451720290766456027296824663824955516113014677404762916690929264059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G015082P05AtanSeries.hi) = q11EdgeS004G015082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G015082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_72689a5a556c30d0 : q11EdgeS004G015082P05AtanPositive.lo = N3.frac (342846860700538416107779485701958877202025507510479131417074517188296972773982768394817345333043325286523456903787555775993510824502716072980123264287876909536748192007313989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c34c31ef7a262864 : q11EdgeS004G015082P05AtanPositive.hi = N3.frac (1714234303504182174727219184721667742219585135410434363376544807850004052753534886919743256345818529965927495346721332247545389454232591525417241391612874290168386711492934823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P05AtanPositive_exact : atanP q11EdgeS004G015082P05AtanMagnitude = q11EdgeS004G015082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G015082P05AtanMagnitude q11EdgeS004G015082P05AtanReduced q11EdgeS004G015082P05AtanShifted q11EdgeS004G015082P05AtanPositive
    q11EdgeS004G015082P05AtanReduced_exact q11EdgeS004G015082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P05AtanMagnitude = N3.frac (3424494047295965837) (1981100289843750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1981100289843750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1981100289843749999 rfl
  have hInt7 : (1 : Int) * 1981100289843750000 < (3424494047295965837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1443393757452215836 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G015082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G015082P05AtanShifted.lo = N3.frac (859251582991428595277968989481858848024504295576090765489408708500509511791558344463206868224116096050631979836863475617972395079433527041961521679405975477445892343482368857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_107ad36e92ce49eb
  have hBridge24 : q11EdgeS004G015082P05AtanShifted.hi = N3.frac (171850316598583737891619817139494421840850777243563680980431756737761186207899490552040564615843060302069361451720290766456027296824663824955516113014677404762916690929264059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78819ab6b526f6a2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (171850316598583737891619817139494421840850777243563680980431756737761186207899490552040564615843060302069361451720290766456027296824663824955516113014677404762916690929264059 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (342846860700538416107779485701958877202025507510479131417074517188296972773982768394817345333043325286523456903787555775993510824502716072980123264287876909536748192007313989 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082P05AtanShifted.hi) = N3.frac (342846860700538416107779485701958877202025507510479131417074517188296972773982768394817345333043325286523456903787555775993510824502716072980123264287876909536748192007313989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (859251582991428595277968989481858848024504295576090765489408708500509511791558344463206868224116096050631979836863475617972395079433527041961521679405975477445892343482368857 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1714234303504182174727219184721667742219585135410434363376544807850004052753534886919743256345818529965927495346721332247545389454232591525417241391612874290168386711492934823 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082P05AtanShifted.lo) = N3.frac (1714234303504182174727219184721667742219585135410434363376544807850004052753534886919743256345818529965927495346721332247545389454232591525417241391612874290168386711492934823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G015082P05AtanPositive.lo = N3.frac (342846860700538416107779485701958877202025507510479131417074517188296972773982768394817345333043325286523456903787555775993510824502716072980123264287876909536748192007313989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72689a5a556c30d0
  have hBridge46 : q11EdgeS004G015082P05AtanPositive.hi = N3.frac (1714234303504182174727219184721667742219585135410434363376544807850004052753534886919743256345818529965927495346721332247545389454232591525417241391612874290168386711492934823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c34c31ef7a262864
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (342846860700538416107779485701958877202025507510479131417074517188296972773982768394817345333043325286523456903787555775993510824502716072980123264287876909536748192007313989 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (342846860700538416107779485701958877202025507510479131417074517188296972773982768394817345333043325286523456903787555775993510824502716072980123264287876909536748192007313989 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082P05AtanShifted.hi) = q11EdgeS004G015082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1714234303504182174727219184721667742219585135410434363376544807850004052753534886919743256345818529965927495346721332247545389454232591525417241391612874290168386711492934823 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1714234303504182174727219184721667742219585135410434363376544807850004052753534886919743256345818529965927495346721332247545389454232591525417241391612874290168386711492934823 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082P05AtanShifted.lo) = q11EdgeS004G015082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G015082P05AtanValue_exact : atanI q11EdgeS004G015082P05AtanArgument = q11EdgeS004G015082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G015082P05AtanArgument q11EdgeS004G015082P05AtanMagnitude q11EdgeS004G015082P05AtanPositive q11EdgeS004G015082P05AtanValue
    q11EdgeS004G015082P05AtanMagnitude_exact q11EdgeS004G015082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P05AtanArgument = N3.frac (3424494047295965837) (1981100289843750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1981100289843750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1981100289843749999 rfl
  have hInt7 : (0 : Int) * 1981100289843750000 ≤ (3424494047295965837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3424494047295965837 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G015082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082P05AtanPositive.lo = N3.frac (342846860700538416107779485701958877202025507510479131417074517188296972773982768394817345333043325286523456903787555775993510824502716072980123264287876909536748192007313989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72689a5a556c30d0
  have hBridge10 : q11EdgeS004G015082P05AtanPositive.hi = N3.frac (1714234303504182174727219184721667742219585135410434363376544807850004052753534886919743256345818529965927495346721332247545389454232591525417241391612874290168386711492934823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c34c31ef7a262864
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1150450916111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (342846860700538416107779485701958877202025507510479131417074517188296972773982768394817345333043325286523456903787555775993510824502716072980123264287876909536748192007313989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 50231143905654067530289775070452068257849667186314686944757268517229225558676448316806189818115865498733566733621577925836624359440225301149591421117029083786796942925758464 rfl
  have hInt13 : (342846860700538416107779485701958877202025507510479131417074517188296972773982768394817345333043325286523456903787555775993510824502716072980123264287876909536748192007313989 : Int) * 1099511627776 < ((1150450916111 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 277435255944749733658030513581990606879036201622596098482520197429193767461431474627009146423707140632070190347547185182186023020802902543488594190579508516213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS004G015082P05AtanPositive.lo) = N3.frac (1150450916111) 1099511627776 := root129_rdn_cert (1150450916111 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1150450916113 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1714234303504182174727219184721667742219585135410434363376544807850004052753534886919743256345818529965927495346721332247545389454232591525417241391612874290168386711492934823 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 251199606817462993861760856315047592547767912906961037378021744015410516021711036986810593235500041657684217649136262045924770240730739298900962528834370289444454360204443647 rfl
  have hInt17 : (1714234303504182174727219184721667742219585135410434363376544807850004052753534886919743256345818529965927495346721332247545389454232591525417241391612874290168386711492934823 : Int) * 1099511627776 ≤ (1150450916113 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1387132392434556012079840586947165783136661431137592889758365585716704449078828577732266087973614988996334567756707553494188466660484899924289965529648317710555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS004G015082P05AtanPositive.hi) = N3.frac (1150450916113) 1099511627776 := root129_rup_cert (1150450916113 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G015082P05AtanValue.lo = N3.frac (1150450916111) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G015082P05AtanValue.hi = N3.frac (1150450916113) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1150450916111 : Int) * 1099511627776 = (1150450916111 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G015082P05AtanPositive.lo) = q11EdgeS004G015082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1150450916113 : Int) * 1099511627776 = (1150450916113 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G015082P05AtanPositive.hi) = q11EdgeS004G015082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G015082P05 : EV := ⟨⟨((-41449092217 : Rat) / 1099511627776), ((-41449092213 : Rat) / 1099511627776)⟩, ⟨((200352526941 : Rat) / 549755813888), ((400705053883 : Rat) / 1099511627776)⟩, ⟨((1150450916111 : Rat) / 1099511627776), ((1150450916113 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G015082P05AtU_exact : edge q11EdgeS004G015082P05U q11EdgeS004G015082Y = q11EdgeS004G015082P05 := by
  refine q11Edge082_exact q11EdgeS004G015082P05U q11EdgeS004G015082Y q11EdgeS004G015082P05LogArgument q11EdgeS004G015082P05AtanArgument q11EdgeS004G015082P05LogValue q11EdgeS004G015082P05AtanValue q11EdgeS004G015082P05
    q11EdgeS004G015082P05LogArgument_exact q11EdgeS004G015082P05AtanArgument_exact q11EdgeS004G015082P05LogValue_exact q11EdgeS004G015082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P05U = N3.frac (3424494047295965837) (2747956663533002500) := rfl
  have hBridge5 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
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
  have hInt17 : 0 < (2747956663533002500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2747956663533002499 rfl
  have hInt18 : (0 : Int) * 2747956663533002500 ≤ (3424494047295965837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3424494047295965837 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G015082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1099182665413201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099182665413200 rfl
  have hInt22 : (0 : Int) * 1099182665413201 ≤ (792440115937500 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 792440115937500 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G015082P05LogValue.lo = N3.frac (200352526941) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G015082P05LogValue.hi = N3.frac (400705053883) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (200352526941 : Int) * (549755813888 : Int) = (200352526941 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P05LogValue.lo) = N3.frac (200352526941) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (400705053883 : Int) * (1099511627776 : Int) = (400705053883 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P05LogValue.hi) = N3.frac (400705053883) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G015082P05AtanValue.lo = N3.frac (1150450916111) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G015082P05AtanValue.hi = N3.frac (1150450916113) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((200352526941 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-349403286947 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P05LogValue.lo) - (1 : Rat)) = N3.frac (-349403286947) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2747956663533002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1510705152089538758935838720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3424494047295965837 : Int) * (-349403286947 : Int) * (1510705152089538758935838720000 : Int) = (-1196529476255645740780820029639 : Int) * 2747956663533002500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1196529476255645740780820029639) (1510705152089538758935838720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (302141030417907751787167744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (792440115937500 : Int) * (1150450916111 : Int) * (302141030417907751787167744 : Int) = (227915864335850981654765625 : Int) * 1099182665413201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G015082Y * q11EdgeS004G015082P05AtanValue.lo) = N3.frac (227915864335850981654765625) (302141030417907751787167744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1510705152089538758935838720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (302141030417907751787167744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1510705152089538758935838720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1196529476255645740780820029639 : Int) * 302141030417907751787167744 + (227915864335850981654765625 : Int) * 1510705152089538758935838720000) * (1510705152089538758935838720000 : Int) = (-56950154576390832506991904639 : Int) * 1510705152089538758935838720000 * 302141030417907751787167744 := rfl
  have hBridge57 : ((q11EdgeS004G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P05AtanValue.lo)) = N3.frac (-56950154576390832506991904639) (1510705152089538758935838720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((400705053883 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-698806573893 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P05LogValue.hi) - (1 : Rat)) = N3.frac (-698806573893) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2747956663533002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3021410304179077517871677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3424494047295965837 : Int) * (-698806573893 : Int) * (3021410304179077517871677440000 : Int) = (-2393058952507866987514344093441 : Int) * 2747956663533002500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P05LogValue.hi) - (1 : Rat))) = N3.frac (-2393058952507866987514344093441) (3021410304179077517871677440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (302141030417907751787167744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (792440115937500 : Int) * (1150450916113 : Int) * (302141030417907751787167744 : Int) = (227915864336247201712734375 : Int) * 1099182665413201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G015082Y * q11EdgeS004G015082P05AtanValue.hi) = N3.frac (227915864336247201712734375) (302141030417907751787167744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3021410304179077517871677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (302141030417907751787167744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3021410304179077517871677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2393058952507866987514344093441 : Int) * 302141030417907751787167744 + (227915864336247201712734375 : Int) * 3021410304179077517871677440000) * (3021410304179077517871677440000 : Int) = (-113900309145394970387000343441 : Int) * 3021410304179077517871677440000 * 302141030417907751787167744 := rfl
  have hBridge77 : ((q11EdgeS004G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P05AtanValue.hi)) = N3.frac (-113900309145394970387000343441) (3021410304179077517871677440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1510705152089538758935838720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-41449092217 : Int) * 1510705152089538758935838720000 ≤ (-56950154576390832506991904639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1274002271200867920637786587136 rfl
  have hInt80 : (-56950154576390832506991904639 : Int) * 1099511627776 < ((-41449092217 : Int)+1) * 1510705152089538758935838720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236702880888670838298052132863 rfl
  have hBridge81 : (rdn ((q11EdgeS004G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P05AtanValue.lo))) = N3.frac (-41449092217) 1099511627776 := root129_rdn_cert (-41449092217 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3021410304179077517871677440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-41449092213 : Int)-1) * 3021410304179077517871677440000 < (-113900309145394970387000343441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1605530263063326942738497142783 rfl
  have hInt84 : (-113900309145394970387000343441 : Int) * 1099511627776 ≤ (-41449092213 : Int) * 3021410304179077517871677440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1415880041115750575133180297216 rfl
  have hBridge85 : (rup ((q11EdgeS004G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P05AtanValue.hi))) = N3.frac (-41449092213) 1099511627776 := root129_rup_cert (-41449092213 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G015082P05.g.lo = N3.frac (-41449092217) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-41449092217 : Int) * 1099511627776 = (-41449092217 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P05AtanValue.lo))) = q11EdgeS004G015082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G015082P05.g.hi = N3.frac (-41449092213) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-41449092213 : Int) * 1099511627776 = (-41449092213 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P05AtanValue.hi))) = q11EdgeS004G015082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G015082P05.l.lo = N3.frac (200352526941) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (200352526941 : Int) * 549755813888 = (200352526941 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P05LogValue.lo) = q11EdgeS004G015082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G015082P05.l.hi = N3.frac (400705053883) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (400705053883 : Int) * 1099511627776 = (400705053883 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P05LogValue.hi) = q11EdgeS004G015082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G015082P05.a.lo = N3.frac (1150450916111) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1150450916111 : Int) * 1099511627776 = (1150450916111 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G015082P05AtanValue.lo = q11EdgeS004G015082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G015082P05.a.hi = N3.frac (1150450916113) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1150450916113 : Int) * 1099511627776 = (1150450916113 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G015082P05AtanValue.hi = q11EdgeS004G015082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G015082P05_exact : edge (q11EdgeS004G015082X - pinnedEdge 5) q11EdgeS004G015082Y = q11EdgeS004G015082P05 := by
  rw [q11EdgeS004G015082P05U_exact]
  exact q11EdgeS004G015082P05AtU_exact

end Li2Lean.P0.Q11Data
end
