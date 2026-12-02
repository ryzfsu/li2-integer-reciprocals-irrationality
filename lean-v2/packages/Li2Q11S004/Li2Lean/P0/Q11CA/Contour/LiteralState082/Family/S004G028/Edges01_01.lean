/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G028.Coordinates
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
def q11EdgeS004G028082P01U : Rat := ((4775360254258076852423 : Rat) / 3077189157924453822500)
def q11EdgeS004G028082P01LogArgument : Rat := ((30371159715626835129573664252640562920970929 : Rat) / 9469093113647809207343020134934861506250000)
def q11EdgeS004G028082P01AtanArgument : Rat := ((4775360254258076852423 : Rat) / 2750835174575000000000)
theorem q11EdgeS004G028082P01U_exact : q11EdgeS004G028082X - pinnedEdge 1 = q11EdgeS004G028082P01U := by
  have hBridge1 : q11EdgeS004G028082X = N3.frac (11858612376959494071721) (6154378315848907645000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3077189157924453822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11858612376959494071721 : Int) * 32 - (12 : Int) * 6154378315848907645000) * (3077189157924453822500 : Int) = (4775360254258076852423 : Int) * 6154378315848907645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G028082X - pinnedEdge 1) = N3.frac (4775360254258076852423) (3077189157924453822500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G028082P01U = N3.frac (4775360254258076852423) (3077189157924453822500) := rfl
  have hInt9 : (3077189157924453822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3077189157924453822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4775360254258076852423 : Int) * 3077189157924453822500 = (4775360254258076852423 : Int) * 3077189157924453822500 := rfl
  have hBridge12 : (q11EdgeS004G028082X - pinnedEdge 1) = q11EdgeS004G028082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G028082P01LogArgument_exact : q11EdgeS004G028082P01U ^ 2 + q11EdgeS004G028082Y ^ 2 = q11EdgeS004G028082P01LogArgument := by
  have hBridge1 : q11EdgeS004G028082P01U = N3.frac (4775360254258076852423) (3077189157924453822500) := rfl
  have hInt2 : (3077189157924453822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3077189157924453822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (9469093113647809207343020134934861506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4775360254258076852423 : Int) * (4775360254258076852423 : Int) * (9469093113647809207343020134934861506250000 : Int) = (22804065557947764403143039252640562920970929 : Int) * 3077189157924453822500 * 3077189157924453822500 := rfl
  have hBridge6 : (q11EdgeS004G028082P01U * q11EdgeS004G028082P01U) = N3.frac (22804065557947764403143039252640562920970929) (9469093113647809207343020134934861506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P01U ^ 2) = (q11EdgeS004G028082P01U * q11EdgeS004G028082P01U) := pow_two q11EdgeS004G028082P01U
  have hBridge8 : (q11EdgeS004G028082P01U ^ 2) = N3.frac (22804065557947764403143039252640562920970929) (9469093113647809207343020134934861506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
  have hInt10 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1515054898183649473174883221589577841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1100334069830000000 : Int) * (1100334069830000000 : Int) * (1515054898183649473174883221589577841 : Int) = (1210735065228651316228900000000000000 : Int) * 1230875663169781529 * 1230875663169781529 := rfl
  have hBridge14 : (q11EdgeS004G028082Y * q11EdgeS004G028082Y) = N3.frac (1210735065228651316228900000000000000) (1515054898183649473174883221589577841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G028082Y ^ 2) = (q11EdgeS004G028082Y * q11EdgeS004G028082Y) := pow_two q11EdgeS004G028082Y
  have hBridge16 : (q11EdgeS004G028082Y ^ 2) = N3.frac (1210735065228651316228900000000000000) (1515054898183649473174883221589577841) := hBridge15.trans hBridge14
  have hInt17 : (9469093113647809207343020134934861506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1515054898183649473174883221589577841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9469093113647809207343020134934861506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((22804065557947764403143039252640562920970929 : Int) * 1515054898183649473174883221589577841 + (1210735065228651316228900000000000000 : Int) * 9469093113647809207343020134934861506250000) * (9469093113647809207343020134934861506250000 : Int) = (30371159715626835129573664252640562920970929 : Int) * 9469093113647809207343020134934861506250000 * 1515054898183649473174883221589577841 := rfl
  have hBridge21 : ((q11EdgeS004G028082P01U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = N3.frac (30371159715626835129573664252640562920970929) (9469093113647809207343020134934861506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G028082P01LogArgument = N3.frac (30371159715626835129573664252640562920970929) (9469093113647809207343020134934861506250000) := rfl
  have hInt23 : (9469093113647809207343020134934861506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9469093113647809207343020134934861506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30371159715626835129573664252640562920970929 : Int) * 9469093113647809207343020134934861506250000 = (30371159715626835129573664252640562920970929 : Int) * 9469093113647809207343020134934861506250000 := rfl
  have hBridge26 : ((q11EdgeS004G028082P01U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = q11EdgeS004G028082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G028082P01AtanArgument_exact : q11EdgeS004G028082P01U / q11EdgeS004G028082Y = q11EdgeS004G028082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G028082P01U = N3.frac (4775360254258076852423) (3077189157924453822500) := rfl
  have hBridge2 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
  have hInt3 : (3077189157924453822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2750835174575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100334069830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4775360254258076852423 : Int) * 1230875663169781529 * (2750835174575000000000 : Int) = (4775360254258076852423 : Int) * 3077189157924453822500 * (1100334069830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G028082P01U / q11EdgeS004G028082Y) = N3.frac (4775360254258076852423) (2750835174575000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G028082P01AtanArgument = N3.frac (4775360254258076852423) (2750835174575000000000) := rfl
  have hInt10 : (2750835174575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2750835174575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4775360254258076852423 : Int) * 2750835174575000000000 = (4775360254258076852423 : Int) * 2750835174575000000000 := rfl
  have hBridge13 : (q11EdgeS004G028082P01U / q11EdgeS004G028082Y) = q11EdgeS004G028082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G028082P01LogK : Int := 2
def q11EdgeS004G028082P01LogDown : Rat := ((110205390235 : Rat) / 137438953472)
def q11EdgeS004G028082P01LogUp : Rat := ((881643121881 : Rat) / 1099511627776)
def q11EdgeS004G028082P01LogY : Rat := ((-27233563237 : Rat) / 247644343707)
theorem q11EdgeS004G028082P01LogK_exact : logRed q11EdgeS004G028082P01LogArgument = q11EdgeS004G028082P01LogK := by
  have hBridge1 : q11EdgeS004G028082P01LogArgument = N3.frac (30371159715626835129573664252640562920970929) (9469093113647809207343020134934861506250000) := rfl
  have hInt2 : (9469093113647809207343020134934861506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-334558525911152126543612262901220908452831 : Int) * 30371159715626835129573664252640562920970929 + (1073062679046563124478053532412634780098755 : Int) * 9469093113647809207343020134934861506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G028082P01LogArgument.num = (30371159715626835129573664252640562920970929 : Int) ∧ q11EdgeS004G028082P01LogArgument.den = (9469093113647809207343020134934861506250000 : Nat) := N3.canonical hInt2 (-334558525911152126543612262901220908452831) (1073062679046563124478053532412634780098755) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 30371159715626835129573664252640562920970929 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (30371159715626835129573664252640562920970929 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 30371159715626835129573664252640562920970929 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 9469093113647809207343020134934861506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (9469093113647809207343020134934861506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 9469093113647809207343020134934861506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (9469093113647809207343020134934861506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30371159715626835129573664252640562920970929 : Int) * 1 * (37876372454591236829372080539739446025000000 : Int) = (30371159715626835129573664252640562920970929 : Int) * 9469093113647809207343020134934861506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G028082P01LogArgument / pow2z (2 : Int)) = N3.frac (30371159715626835129573664252640562920970929) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (37876372454591236829372080539739446025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37876372454591236829372080539739446024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (30371159715626835129573664252640562920970929 : Int) * 3 ≤ (4 : Int) * 37876372454591236829372080539739446025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60392010671484441928767329401036095337087213 rfl
  have hBridge42 : (q11EdgeS004G028082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (37876372454591236829372080539739446025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37876372454591236829372080539739446024999999 rfl
  have hInt45 : (2 : Int) * 37876372454591236829372080539739446025000000 ≤ (30371159715626835129573664252640562920970929 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15360734237698031729976831678442796712912787 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G028082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G028082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G028082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 30371159715626835129573664252640562920970929 : Int) - (Nat.log2 9469093113647809207343020134934861506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G028082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G028082P01LogDown_exact : rdn (q11EdgeS004G028082P01LogArgument / pow2z q11EdgeS004G028082P01LogK) = q11EdgeS004G028082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G028082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G028082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P01LogArgument = N3.frac (30371159715626835129573664252640562920970929) (9469093113647809207343020134934861506250000) := rfl
  have hInt10 : (9469093113647809207343020134934861506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30371159715626835129573664252640562920970929 : Int) * 1 * (37876372454591236829372080539739446025000000 : Int) = (30371159715626835129573664252640562920970929 : Int) * 9469093113647809207343020134934861506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P01LogArgument / pow2z q11EdgeS004G028082P01LogK) = N3.frac (30371159715626835129573664252640562920970929) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (37876372454591236829372080539739446025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (881643121880 : Int) * 37876372454591236829372080539739446025000000 ≤ (30371159715626835129573664252640562920970929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18282179966685492155047248218938864164923904 rfl
  have hInt18 : (30371159715626835129573664252640562920970929 : Int) * 1099511627776 < ((881643121880 : Int)+1) * 37876372454591236829372080539739446025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19594192487905744674324832320800581860076095 rfl
  have hBridge19 : (rdn (q11EdgeS004G028082P01LogArgument / pow2z q11EdgeS004G028082P01LogK)) = N3.frac (881643121880) 1099511627776 := root129_rdn_cert (881643121880 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082P01LogDown = N3.frac (110205390235) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (881643121880 : Int) * 137438953472 = (110205390235 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G028082P01LogArgument / pow2z q11EdgeS004G028082P01LogK)) = q11EdgeS004G028082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082P01LogUp_exact : rup (q11EdgeS004G028082P01LogArgument / pow2z q11EdgeS004G028082P01LogK) = q11EdgeS004G028082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G028082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G028082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P01LogArgument = N3.frac (30371159715626835129573664252640562920970929) (9469093113647809207343020134934861506250000) := rfl
  have hInt10 : (9469093113647809207343020134934861506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30371159715626835129573664252640562920970929 : Int) * 1 * (37876372454591236829372080539739446025000000 : Int) = (30371159715626835129573664252640562920970929 : Int) * 9469093113647809207343020134934861506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P01LogArgument / pow2z q11EdgeS004G028082P01LogK) = N3.frac (30371159715626835129573664252640562920970929) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (37876372454591236829372080539739446025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((881643121881 : Int)-1) * 37876372454591236829372080539739446025000000 < (30371159715626835129573664252640562920970929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18282179966685492155047248218938864164923903 rfl
  have hInt18 : (30371159715626835129573664252640562920970929 : Int) * 1099511627776 ≤ (881643121881 : Int) * 37876372454591236829372080539739446025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19594192487905744674324832320800581860076096 rfl
  have hBridge19 : (rup (q11EdgeS004G028082P01LogArgument / pow2z q11EdgeS004G028082P01LogK)) = N3.frac (881643121881) 1099511627776 := root129_rup_cert (881643121881 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082P01LogUp = N3.frac (881643121881) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (881643121881 : Int) * 1099511627776 = (881643121881 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G028082P01LogArgument / pow2z q11EdgeS004G028082P01LogK)) = q11EdgeS004G028082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082P01LogY_exact : logCoordinate q11EdgeS004G028082P01LogDown = q11EdgeS004G028082P01LogY := by
  have hBridge1 : q11EdgeS004G028082P01LogDown = N3.frac (110205390235) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((110205390235 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-27233563237 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G028082P01LogDown - (1 : Rat)) = N3.frac (-27233563237) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((110205390235 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (247644343707 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G028082P01LogDown + (1 : Rat)) = N3.frac (247644343707) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-27233563237 : Int) * 137438953472 * (247644343707 : Int) = (-27233563237 : Int) * 137438953472 * (247644343707 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G028082P01LogDown - (1 : Rat)) / (q11EdgeS004G028082P01LogDown + (1 : Rat))) = N3.frac (-27233563237) (247644343707) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G028082P01LogDown = ((q11EdgeS004G028082P01LogDown - (1 : Rat)) / (q11EdgeS004G028082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G028082P01LogDown = N3.frac (-27233563237) (247644343707) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G028082P01LogY = N3.frac (-27233563237) (247644343707) := rfl
  have hInt23 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-27233563237 : Int) * 247644343707 = (-27233563237 : Int) * 247644343707 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G028082P01LogDown = q11EdgeS004G028082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G028082P01LogH0 : Rat := ((111785007850288533805589664307251610120193032579735053809482210167010723904688507794039887909444166202460750553782756 : Rat) / 111332921236060930550643559980819510940766515520921647537227135337611694078092090797532271887548688178373858442311955)
def q11EdgeS004G028082P01LogH1 : Rat := ((609554738982158757610015642461327802013989400523469362046662751505611982135367243057908083129 : Rat) / 1815376790055410593740544031972277876615935740680359901228908561379104068891148076933278958795)
def q11EdgeS004G028082P01LogH2 : Rat := ((5971874839489941036358600143787662965984654337399263466057647624762656 : Rat) / 29601243309552520143502714568858409317529465738340493788857585850757955)
def q11EdgeS004G028082P01LogH3 : Rat := ((13921660234442254865799211302988552363355152877 : Rat) / 96534626890826628990942119453034678390712082559)
def q11EdgeS004G028082P01LogH4 : Rat := ((25232590124815976177180 : Rat) / 224868310223592751840113)
def q11EdgeS004G028082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082P01LogP1 : Rat := ((741666966583677918169 : Rat) / 61327720970070750501849)
def q11EdgeS004G028082P01LogP2 : Rat := ((550069889321434417719876922666097860312561 : Rat) / 3761089359382855674971770887780571885352418801)
def q11EdgeS004G028082P01LogP3 : Rat := ((407968666222047711204864840130783917149763136781986972120820809 : Rat) / 230659038775733923196125048588507085591138694064990860692396772863049)
def q11EdgeS004G028082P01LogP4 : Rat := ((302576883138095110055224748784120395586621155727700004932745100747456026536614378721 : Rat) / 14145793169262939691484758690693074363241057719587220009575910867889122614736218781298277601)
def q11EdgeS004G028082P01LogP5 : Rat := ((224411279075375004530202785452183282765170509261828556500690782048445734682435573569742930311424612881849 : Rat) / 867529256384890367927092675175216968369609211851337513277094561072298914894224084136615105617262505286030065784249)
def q11EdgeS004G028082P01LogP6 : Rat := ((166438432618996573106509109128237419100499399857094265660284534022555600334008289061552744435678721066483429183598363887414481 : Rat) / 53203592168945525538531297667508240155992888116880054346609821021192805989859245224385039052286682458023377374613724535444668100509576401)
theorem q11EdgeS004G028082P01LogH6_exact : hsum (q11EdgeS004G028082P01LogY ^ 2) 6 0 = q11EdgeS004G028082P01LogH6 := by
  have hBridge1 : q11EdgeS004G028082P01LogY = N3.frac (-27233563237) (247644343707) := rfl
  have hInt2 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27233563237 : Int) * (-27233563237 : Int) * (61327720970070750501849 : Int) = (741666966583677918169 : Int) * 247644343707 * 247644343707 := rfl
  have hBridge6 : (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogY) = N3.frac (741666966583677918169) (61327720970070750501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P01LogY ^ 2) = (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogY) := pow_two q11EdgeS004G028082P01LogY
  have hBridge8 : (q11EdgeS004G028082P01LogY ^ 2) = N3.frac (741666966583677918169) (61327720970070750501849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G028082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G028082P01LogH5_exact : hsum (q11EdgeS004G028082P01LogY ^ 2) 5 1 = q11EdgeS004G028082P01LogH5 := by
  have hBridge1 : q11EdgeS004G028082P01LogY = N3.frac (-27233563237) (247644343707) := rfl
  have hInt2 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27233563237 : Int) * (-27233563237 : Int) * (61327720970070750501849 : Int) = (741666966583677918169 : Int) * 247644343707 * 247644343707 := rfl
  have hBridge6 : (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogY) = N3.frac (741666966583677918169) (61327720970070750501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P01LogY ^ 2) = (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogY) := pow_two q11EdgeS004G028082P01LogY
  have hBridge8 : (q11EdgeS004G028082P01LogY ^ 2) = N3.frac (741666966583677918169) (61327720970070750501849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (741666966583677918169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 61327720970070750501849 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G028082P01LogY ^ 2) * q11EdgeS004G028082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082P01LogY ^ 2) * q11EdgeS004G028082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082P01LogY ^ 2) * q11EdgeS004G028082P01LogH6)) = q11EdgeS004G028082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P01LogY ^ 2) 5 0 q11EdgeS004G028082P01LogH6 q11EdgeS004G028082P01LogH5 q11EdgeS004G028082P01LogH6_exact hBridge32
theorem q11EdgeS004G028082P01LogH4_exact : hsum (q11EdgeS004G028082P01LogY ^ 2) 4 2 = q11EdgeS004G028082P01LogH4 := by
  have hBridge1 : q11EdgeS004G028082P01LogY = N3.frac (-27233563237) (247644343707) := rfl
  have hInt2 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27233563237 : Int) * (-27233563237 : Int) * (61327720970070750501849 : Int) = (741666966583677918169 : Int) * 247644343707 * 247644343707 := rfl
  have hBridge6 : (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogY) = N3.frac (741666966583677918169) (61327720970070750501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P01LogY ^ 2) = (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogY) := pow_two q11EdgeS004G028082P01LogY
  have hBridge8 : (q11EdgeS004G028082P01LogY ^ 2) = N3.frac (741666966583677918169) (61327720970070750501849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P01LogH4 = N3.frac (25232590124815976177180) (224868310223592751840113) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (674604930670778255520339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (741666966583677918169 : Int) * (1 : Int) * (674604930670778255520339 : Int) = (741666966583677918169 : Int) * 61327720970070750501849 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G028082P01LogY ^ 2) * q11EdgeS004G028082P01LogH5) = N3.frac (741666966583677918169) (674604930670778255520339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (674604930670778255520339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (224868310223592751840113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 674604930670778255520339 + (741666966583677918169 : Int) * 9) * (224868310223592751840113 : Int) = (25232590124815976177180 : Int) * 9 * 674604930670778255520339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082P01LogY ^ 2) * q11EdgeS004G028082P01LogH5)) = N3.frac (25232590124815976177180) (224868310223592751840113) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (224868310223592751840113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (224868310223592751840113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25232590124815976177180 : Int) * 224868310223592751840113 = (25232590124815976177180 : Int) * 224868310223592751840113 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082P01LogY ^ 2) * q11EdgeS004G028082P01LogH5)) = q11EdgeS004G028082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P01LogY ^ 2) 4 1 q11EdgeS004G028082P01LogH5 q11EdgeS004G028082P01LogH4 q11EdgeS004G028082P01LogH5_exact hBridge32
theorem q11EdgeS004G028082P01LogH3_exact : hsum (q11EdgeS004G028082P01LogY ^ 2) 3 3 = q11EdgeS004G028082P01LogH3 := by
  have hBridge1 : q11EdgeS004G028082P01LogY = N3.frac (-27233563237) (247644343707) := rfl
  have hInt2 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27233563237 : Int) * (-27233563237 : Int) * (61327720970070750501849 : Int) = (741666966583677918169 : Int) * 247644343707 * 247644343707 := rfl
  have hBridge6 : (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogY) = N3.frac (741666966583677918169) (61327720970070750501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P01LogY ^ 2) = (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogY) := pow_two q11EdgeS004G028082P01LogY
  have hBridge8 : (q11EdgeS004G028082P01LogY ^ 2) = N3.frac (741666966583677918169) (61327720970070750501849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P01LogH3 = N3.frac (13921660234442254865799211302988552363355152877) (96534626890826628990942119453034678390712082559) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P01LogH4 = N3.frac (25232590124815976177180) (224868310223592751840113) := rfl
  have hInt19 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (224868310223592751840113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13790660984403804141563159921862096912958868937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (741666966583677918169 : Int) * (25232590124815976177180 : Int) * (13790660984403804141563159921862096912958868937 : Int) = (18714178576921532033721625875207921485183420 : Int) * 61327720970070750501849 * 224868310223592751840113 := rfl
  have hBridge23 : ((q11EdgeS004G028082P01LogY ^ 2) * q11EdgeS004G028082P01LogH4) = N3.frac (18714178576921532033721625875207921485183420) (13790660984403804141563159921862096912958868937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13790660984403804141563159921862096912958868937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96534626890826628990942119453034678390712082559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13790660984403804141563159921862096912958868937 + (18714178576921532033721625875207921485183420 : Int) * 7) * (96534626890826628990942119453034678390712082559 : Int) = (13921660234442254865799211302988552363355152877 : Int) * 7 * 13790660984403804141563159921862096912958868937 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082P01LogY ^ 2) * q11EdgeS004G028082P01LogH4)) = N3.frac (13921660234442254865799211302988552363355152877) (96534626890826628990942119453034678390712082559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96534626890826628990942119453034678390712082559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96534626890826628990942119453034678390712082559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13921660234442254865799211302988552363355152877 : Int) * 96534626890826628990942119453034678390712082559 = (13921660234442254865799211302988552363355152877 : Int) * 96534626890826628990942119453034678390712082559 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082P01LogY ^ 2) * q11EdgeS004G028082P01LogH4)) = q11EdgeS004G028082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P01LogY ^ 2) 3 2 q11EdgeS004G028082P01LogH4 q11EdgeS004G028082P01LogH3 q11EdgeS004G028082P01LogH4_exact hBridge32
theorem q11EdgeS004G028082P01LogH2_exact : hsum (q11EdgeS004G028082P01LogY ^ 2) 2 4 = q11EdgeS004G028082P01LogH2 := by
  have hBridge1 : q11EdgeS004G028082P01LogY = N3.frac (-27233563237) (247644343707) := rfl
  have hInt2 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27233563237 : Int) * (-27233563237 : Int) * (61327720970070750501849 : Int) = (741666966583677918169 : Int) * 247644343707 * 247644343707 := rfl
  have hBridge6 : (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogY) = N3.frac (741666966583677918169) (61327720970070750501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P01LogY ^ 2) = (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogY) := pow_two q11EdgeS004G028082P01LogY
  have hBridge8 : (q11EdgeS004G028082P01LogY ^ 2) = N3.frac (741666966583677918169) (61327720970070750501849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P01LogH2 = N3.frac (5971874839489941036358600143787662965984654337399263466057647624762656) (29601243309552520143502714568858409317529465738340493788857585850757955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P01LogH3 = N3.frac (13921660234442254865799211302988552363355152877) (96534626890826628990942119453034678390712082559) := rfl
  have hInt19 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96534626890826628990942119453034678390712082559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5920248661910504028700542913771681863505893147668098757771517170151591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (741666966583677918169 : Int) * (13921660234442254865799211302988552363355152877 : Int) * (5920248661910504028700542913771681863505893147668098757771517170151591 : Int) = (10325235515887401531611446003196220495752237946232941657226090922213 : Int) * 61327720970070750501849 * 96534626890826628990942119453034678390712082559 := rfl
  have hBridge23 : ((q11EdgeS004G028082P01LogY ^ 2) * q11EdgeS004G028082P01LogH3) = N3.frac (10325235515887401531611446003196220495752237946232941657226090922213) (5920248661910504028700542913771681863505893147668098757771517170151591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5920248661910504028700542913771681863505893147668098757771517170151591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29601243309552520143502714568858409317529465738340493788857585850757955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5920248661910504028700542913771681863505893147668098757771517170151591 + (10325235515887401531611446003196220495752237946232941657226090922213 : Int) * 5) * (29601243309552520143502714568858409317529465738340493788857585850757955 : Int) = (5971874839489941036358600143787662965984654337399263466057647624762656 : Int) * 5 * 5920248661910504028700542913771681863505893147668098757771517170151591 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082P01LogY ^ 2) * q11EdgeS004G028082P01LogH3)) = N3.frac (5971874839489941036358600143787662965984654337399263466057647624762656) (29601243309552520143502714568858409317529465738340493788857585850757955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29601243309552520143502714568858409317529465738340493788857585850757955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29601243309552520143502714568858409317529465738340493788857585850757955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5971874839489941036358600143787662965984654337399263466057647624762656 : Int) * 29601243309552520143502714568858409317529465738340493788857585850757955 = (5971874839489941036358600143787662965984654337399263466057647624762656 : Int) * 29601243309552520143502714568858409317529465738340493788857585850757955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082P01LogY ^ 2) * q11EdgeS004G028082P01LogH3)) = q11EdgeS004G028082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P01LogY ^ 2) 2 3 q11EdgeS004G028082P01LogH3 q11EdgeS004G028082P01LogH2 q11EdgeS004G028082P01LogH3_exact hBridge32
theorem q11EdgeS004G028082P01LogH1_exact : hsum (q11EdgeS004G028082P01LogY ^ 2) 1 5 = q11EdgeS004G028082P01LogH1 := by
  have hBridge1 : q11EdgeS004G028082P01LogY = N3.frac (-27233563237) (247644343707) := rfl
  have hInt2 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27233563237 : Int) * (-27233563237 : Int) * (61327720970070750501849 : Int) = (741666966583677918169 : Int) * 247644343707 * 247644343707 := rfl
  have hBridge6 : (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogY) = N3.frac (741666966583677918169) (61327720970070750501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P01LogY ^ 2) = (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogY) := pow_two q11EdgeS004G028082P01LogY
  have hBridge8 : (q11EdgeS004G028082P01LogY ^ 2) = N3.frac (741666966583677918169) (61327720970070750501849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P01LogH1 = N3.frac (609554738982158757610015642461327802013989400523469362046662751505611982135367243057908083129) (1815376790055410593740544031972277876615935740680359901228908561379104068891148076933278958795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P01LogH2 = N3.frac (5971874839489941036358600143787662965984654337399263466057647624762656) (29601243309552520143502714568858409317529465738340493788857585850757955) := rfl
  have hInt19 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29601243309552520143502714568858409317529465738340493788857585850757955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1815376790055410593740544031972277876615935740680359901228908561379104068891148076933278958795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (741666966583677918169 : Int) * (5971874839489941036358600143787662965984654337399263466057647624762656 : Int) * (1815376790055410593740544031972277876615935740680359901228908561379104068891148076933278958795 : Int) = (4429142297021893029834298470568509808677486963349394970359897712577292504984550746815096864 : Int) * 61327720970070750501849 * 29601243309552520143502714568858409317529465738340493788857585850757955 := rfl
  have hBridge23 : ((q11EdgeS004G028082P01LogY ^ 2) * q11EdgeS004G028082P01LogH2) = N3.frac (4429142297021893029834298470568509808677486963349394970359897712577292504984550746815096864) (1815376790055410593740544031972277876615935740680359901228908561379104068891148076933278958795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1815376790055410593740544031972277876615935740680359901228908561379104068891148076933278958795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1815376790055410593740544031972277876615935740680359901228908561379104068891148076933278958795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1815376790055410593740544031972277876615935740680359901228908561379104068891148076933278958795 + (4429142297021893029834298470568509808677486963349394970359897712577292504984550746815096864 : Int) * 3) * (1815376790055410593740544031972277876615935740680359901228908561379104068891148076933278958795 : Int) = (609554738982158757610015642461327802013989400523469362046662751505611982135367243057908083129 : Int) * 3 * 1815376790055410593740544031972277876615935740680359901228908561379104068891148076933278958795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082P01LogY ^ 2) * q11EdgeS004G028082P01LogH2)) = N3.frac (609554738982158757610015642461327802013989400523469362046662751505611982135367243057908083129) (1815376790055410593740544031972277876615935740680359901228908561379104068891148076933278958795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1815376790055410593740544031972277876615935740680359901228908561379104068891148076933278958795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1815376790055410593740544031972277876615935740680359901228908561379104068891148076933278958795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (609554738982158757610015642461327802013989400523469362046662751505611982135367243057908083129 : Int) * 1815376790055410593740544031972277876615935740680359901228908561379104068891148076933278958795 = (609554738982158757610015642461327802013989400523469362046662751505611982135367243057908083129 : Int) * 1815376790055410593740544031972277876615935740680359901228908561379104068891148076933278958795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082P01LogY ^ 2) * q11EdgeS004G028082P01LogH2)) = q11EdgeS004G028082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P01LogY ^ 2) 1 4 q11EdgeS004G028082P01LogH2 q11EdgeS004G028082P01LogH1 q11EdgeS004G028082P01LogH2_exact hBridge32
theorem q11EdgeS004G028082P01LogH0_exact : hsum (q11EdgeS004G028082P01LogY ^ 2) 0 6 = q11EdgeS004G028082P01LogH0 := by
  have hBridge1 : q11EdgeS004G028082P01LogY = N3.frac (-27233563237) (247644343707) := rfl
  have hInt2 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27233563237 : Int) * (-27233563237 : Int) * (61327720970070750501849 : Int) = (741666966583677918169 : Int) * 247644343707 * 247644343707 := rfl
  have hBridge6 : (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogY) = N3.frac (741666966583677918169) (61327720970070750501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P01LogY ^ 2) = (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogY) := pow_two q11EdgeS004G028082P01LogY
  have hBridge8 : (q11EdgeS004G028082P01LogY ^ 2) = N3.frac (741666966583677918169) (61327720970070750501849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P01LogH0 = N3.frac (111785007850288533805589664307251610120193032579735053809482210167010723904688507794039887909444166202460750553782756) (111332921236060930550643559980819510940766515520921647537227135337611694078092090797532271887548688178373858442311955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P01LogH1 = N3.frac (609554738982158757610015642461327802013989400523469362046662751505611982135367243057908083129) (1815376790055410593740544031972277876615935740680359901228908561379104068891148076933278958795) := rfl
  have hInt19 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1815376790055410593740544031972277876615935740680359901228908561379104068891148076933278958795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (111332921236060930550643559980819510940766515520921647537227135337611694078092090797532271887548688178373858442311955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (741666966583677918169 : Int) * (609554738982158757610015642461327802013989400523469362046662751505611982135367243057908083129 : Int) * (111332921236060930550643559980819510940766515520921647537227135337611694078092090797532271887548688178373858442311955 : Int) = (452086614227603254946104326432099179426517058813406272255074829399029826596416996507616021895478024086892111470801 : Int) * 61327720970070750501849 * 1815376790055410593740544031972277876615935740680359901228908561379104068891148076933278958795 := rfl
  have hBridge23 : ((q11EdgeS004G028082P01LogY ^ 2) * q11EdgeS004G028082P01LogH1) = N3.frac (452086614227603254946104326432099179426517058813406272255074829399029826596416996507616021895478024086892111470801) (111332921236060930550643559980819510940766515520921647537227135337611694078092090797532271887548688178373858442311955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (111332921236060930550643559980819510940766515520921647537227135337611694078092090797532271887548688178373858442311955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (111332921236060930550643559980819510940766515520921647537227135337611694078092090797532271887548688178373858442311955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 111332921236060930550643559980819510940766515520921647537227135337611694078092090797532271887548688178373858442311955 + (452086614227603254946104326432099179426517058813406272255074829399029826596416996507616021895478024086892111470801 : Int) * 1) * (111332921236060930550643559980819510940766515520921647537227135337611694078092090797532271887548688178373858442311955 : Int) = (111785007850288533805589664307251610120193032579735053809482210167010723904688507794039887909444166202460750553782756 : Int) * 1 * 111332921236060930550643559980819510940766515520921647537227135337611694078092090797532271887548688178373858442311955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082P01LogY ^ 2) * q11EdgeS004G028082P01LogH1)) = N3.frac (111785007850288533805589664307251610120193032579735053809482210167010723904688507794039887909444166202460750553782756) (111332921236060930550643559980819510940766515520921647537227135337611694078092090797532271887548688178373858442311955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (111332921236060930550643559980819510940766515520921647537227135337611694078092090797532271887548688178373858442311955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (111332921236060930550643559980819510940766515520921647537227135337611694078092090797532271887548688178373858442311955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (111785007850288533805589664307251610120193032579735053809482210167010723904688507794039887909444166202460750553782756 : Int) * 111332921236060930550643559980819510940766515520921647537227135337611694078092090797532271887548688178373858442311955 = (111785007850288533805589664307251610120193032579735053809482210167010723904688507794039887909444166202460750553782756 : Int) * 111332921236060930550643559980819510940766515520921647537227135337611694078092090797532271887548688178373858442311955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082P01LogY ^ 2) * q11EdgeS004G028082P01LogH1)) = q11EdgeS004G028082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P01LogY ^ 2) 0 5 q11EdgeS004G028082P01LogH1 q11EdgeS004G028082P01LogH0 q11EdgeS004G028082P01LogH1_exact hBridge32
theorem q11EdgeS004G028082P01LogP0_exact : (q11EdgeS004G028082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G028082P01LogP0 := by
  have hBridge1 : q11EdgeS004G028082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G028082P01LogP1_exact : (q11EdgeS004G028082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G028082P01LogP1 := by
  have hBridge1 : q11EdgeS004G028082P01LogP1 = N3.frac (741666966583677918169) (61327720970070750501849) := rfl
  have hBridge2 : q11EdgeS004G028082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082P01LogY = N3.frac (-27233563237) (247644343707) := rfl
  have hInt4 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27233563237 : Int) * (-27233563237 : Int) * (61327720970070750501849 : Int) = (741666966583677918169 : Int) * 247644343707 * 247644343707 := rfl
  have hBridge8 : (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogY) = N3.frac (741666966583677918169) (61327720970070750501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P01LogY ^ 2) = (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogY) := pow_two q11EdgeS004G028082P01LogY
  have hBridge10 : (q11EdgeS004G028082P01LogY ^ 2) = N3.frac (741666966583677918169) (61327720970070750501849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (741666966583677918169 : Int) * (61327720970070750501849 : Int) = (741666966583677918169 : Int) * 1 * 61327720970070750501849 := rfl
  have hBridge15 : (q11EdgeS004G028082P01LogP0 * (q11EdgeS004G028082P01LogY ^ 2)) = N3.frac (741666966583677918169) (61327720970070750501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (741666966583677918169 : Int) * 61327720970070750501849 = (741666966583677918169 : Int) * 61327720970070750501849 := rfl
  have hBridge19 : (q11EdgeS004G028082P01LogP0 * (q11EdgeS004G028082P01LogY ^ 2)) = q11EdgeS004G028082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P01LogY ^ 2) 0 q11EdgeS004G028082P01LogP0 q11EdgeS004G028082P01LogP1 q11EdgeS004G028082P01LogP0_exact hBridge19
theorem q11EdgeS004G028082P01LogP2_exact : (q11EdgeS004G028082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G028082P01LogP2 := by
  have hBridge1 : q11EdgeS004G028082P01LogP2 = N3.frac (550069889321434417719876922666097860312561) (3761089359382855674971770887780571885352418801) := rfl
  have hBridge2 : q11EdgeS004G028082P01LogP1 = N3.frac (741666966583677918169) (61327720970070750501849) := rfl
  have hBridge3 : q11EdgeS004G028082P01LogY = N3.frac (-27233563237) (247644343707) := rfl
  have hInt4 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27233563237 : Int) * (-27233563237 : Int) * (61327720970070750501849 : Int) = (741666966583677918169 : Int) * 247644343707 * 247644343707 := rfl
  have hBridge8 : (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogY) = N3.frac (741666966583677918169) (61327720970070750501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P01LogY ^ 2) = (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogY) := pow_two q11EdgeS004G028082P01LogY
  have hBridge10 : (q11EdgeS004G028082P01LogY ^ 2) = N3.frac (741666966583677918169) (61327720970070750501849) := hBridge9.trans hBridge8
  have hInt11 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3761089359382855674971770887780571885352418801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (741666966583677918169 : Int) * (741666966583677918169 : Int) * (3761089359382855674971770887780571885352418801 : Int) = (550069889321434417719876922666097860312561 : Int) * 61327720970070750501849 * 61327720970070750501849 := rfl
  have hBridge15 : (q11EdgeS004G028082P01LogP1 * (q11EdgeS004G028082P01LogY ^ 2)) = N3.frac (550069889321434417719876922666097860312561) (3761089359382855674971770887780571885352418801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3761089359382855674971770887780571885352418801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3761089359382855674971770887780571885352418801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (550069889321434417719876922666097860312561 : Int) * 3761089359382855674971770887780571885352418801 = (550069889321434417719876922666097860312561 : Int) * 3761089359382855674971770887780571885352418801 := rfl
  have hBridge19 : (q11EdgeS004G028082P01LogP1 * (q11EdgeS004G028082P01LogY ^ 2)) = q11EdgeS004G028082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P01LogY ^ 2) 1 q11EdgeS004G028082P01LogP1 q11EdgeS004G028082P01LogP2 q11EdgeS004G028082P01LogP1_exact hBridge19
theorem q11EdgeS004G028082P01LogP3_exact : (q11EdgeS004G028082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G028082P01LogP3 := by
  have hBridge1 : q11EdgeS004G028082P01LogP3 = N3.frac (407968666222047711204864840130783917149763136781986972120820809) (230659038775733923196125048588507085591138694064990860692396772863049) := rfl
  have hBridge2 : q11EdgeS004G028082P01LogP2 = N3.frac (550069889321434417719876922666097860312561) (3761089359382855674971770887780571885352418801) := rfl
  have hBridge3 : q11EdgeS004G028082P01LogY = N3.frac (-27233563237) (247644343707) := rfl
  have hInt4 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27233563237 : Int) * (-27233563237 : Int) * (61327720970070750501849 : Int) = (741666966583677918169 : Int) * 247644343707 * 247644343707 := rfl
  have hBridge8 : (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogY) = N3.frac (741666966583677918169) (61327720970070750501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P01LogY ^ 2) = (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogY) := pow_two q11EdgeS004G028082P01LogY
  have hBridge10 : (q11EdgeS004G028082P01LogY ^ 2) = N3.frac (741666966583677918169) (61327720970070750501849) := hBridge9.trans hBridge8
  have hInt11 : (3761089359382855674971770887780571885352418801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (230659038775733923196125048588507085591138694064990860692396772863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (550069889321434417719876922666097860312561 : Int) * (741666966583677918169 : Int) * (230659038775733923196125048588507085591138694064990860692396772863049 : Int) = (407968666222047711204864840130783917149763136781986972120820809 : Int) * 3761089359382855674971770887780571885352418801 * 61327720970070750501849 := rfl
  have hBridge15 : (q11EdgeS004G028082P01LogP2 * (q11EdgeS004G028082P01LogY ^ 2)) = N3.frac (407968666222047711204864840130783917149763136781986972120820809) (230659038775733923196125048588507085591138694064990860692396772863049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (230659038775733923196125048588507085591138694064990860692396772863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (230659038775733923196125048588507085591138694064990860692396772863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (407968666222047711204864840130783917149763136781986972120820809 : Int) * 230659038775733923196125048588507085591138694064990860692396772863049 = (407968666222047711204864840130783917149763136781986972120820809 : Int) * 230659038775733923196125048588507085591138694064990860692396772863049 := rfl
  have hBridge19 : (q11EdgeS004G028082P01LogP2 * (q11EdgeS004G028082P01LogY ^ 2)) = q11EdgeS004G028082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P01LogY ^ 2) 2 q11EdgeS004G028082P01LogP2 q11EdgeS004G028082P01LogP3 q11EdgeS004G028082P01LogP2_exact hBridge19
theorem q11EdgeS004G028082P01LogP4_exact : (q11EdgeS004G028082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G028082P01LogP4 := by
  have hBridge1 : q11EdgeS004G028082P01LogP4 = N3.frac (302576883138095110055224748784120395586621155727700004932745100747456026536614378721) (14145793169262939691484758690693074363241057719587220009575910867889122614736218781298277601) := rfl
  have hBridge2 : q11EdgeS004G028082P01LogP3 = N3.frac (407968666222047711204864840130783917149763136781986972120820809) (230659038775733923196125048588507085591138694064990860692396772863049) := rfl
  have hBridge3 : q11EdgeS004G028082P01LogY = N3.frac (-27233563237) (247644343707) := rfl
  have hInt4 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27233563237 : Int) * (-27233563237 : Int) * (61327720970070750501849 : Int) = (741666966583677918169 : Int) * 247644343707 * 247644343707 := rfl
  have hBridge8 : (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogY) = N3.frac (741666966583677918169) (61327720970070750501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P01LogY ^ 2) = (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogY) := pow_two q11EdgeS004G028082P01LogY
  have hBridge10 : (q11EdgeS004G028082P01LogY ^ 2) = N3.frac (741666966583677918169) (61327720970070750501849) := hBridge9.trans hBridge8
  have hInt11 : (230659038775733923196125048588507085591138694064990860692396772863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14145793169262939691484758690693074363241057719587220009575910867889122614736218781298277601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (407968666222047711204864840130783917149763136781986972120820809 : Int) * (741666966583677918169 : Int) * (14145793169262939691484758690693074363241057719587220009575910867889122614736218781298277601 : Int) = (302576883138095110055224748784120395586621155727700004932745100747456026536614378721 : Int) * 230659038775733923196125048588507085591138694064990860692396772863049 * 61327720970070750501849 := rfl
  have hBridge15 : (q11EdgeS004G028082P01LogP3 * (q11EdgeS004G028082P01LogY ^ 2)) = N3.frac (302576883138095110055224748784120395586621155727700004932745100747456026536614378721) (14145793169262939691484758690693074363241057719587220009575910867889122614736218781298277601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14145793169262939691484758690693074363241057719587220009575910867889122614736218781298277601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14145793169262939691484758690693074363241057719587220009575910867889122614736218781298277601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (302576883138095110055224748784120395586621155727700004932745100747456026536614378721 : Int) * 14145793169262939691484758690693074363241057719587220009575910867889122614736218781298277601 = (302576883138095110055224748784120395586621155727700004932745100747456026536614378721 : Int) * 14145793169262939691484758690693074363241057719587220009575910867889122614736218781298277601 := rfl
  have hBridge19 : (q11EdgeS004G028082P01LogP3 * (q11EdgeS004G028082P01LogY ^ 2)) = q11EdgeS004G028082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P01LogY ^ 2) 3 q11EdgeS004G028082P01LogP3 q11EdgeS004G028082P01LogP4 q11EdgeS004G028082P01LogP3_exact hBridge19
theorem q11EdgeS004G028082P01LogP5_exact : (q11EdgeS004G028082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G028082P01LogP5 := by
  have hBridge1 : q11EdgeS004G028082P01LogP5 = N3.frac (224411279075375004530202785452183282765170509261828556500690782048445734682435573569742930311424612881849) (867529256384890367927092675175216968369609211851337513277094561072298914894224084136615105617262505286030065784249) := rfl
  have hBridge2 : q11EdgeS004G028082P01LogP4 = N3.frac (302576883138095110055224748784120395586621155727700004932745100747456026536614378721) (14145793169262939691484758690693074363241057719587220009575910867889122614736218781298277601) := rfl
  have hBridge3 : q11EdgeS004G028082P01LogY = N3.frac (-27233563237) (247644343707) := rfl
  have hInt4 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27233563237 : Int) * (-27233563237 : Int) * (61327720970070750501849 : Int) = (741666966583677918169 : Int) * 247644343707 * 247644343707 := rfl
  have hBridge8 : (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogY) = N3.frac (741666966583677918169) (61327720970070750501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P01LogY ^ 2) = (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogY) := pow_two q11EdgeS004G028082P01LogY
  have hBridge10 : (q11EdgeS004G028082P01LogY ^ 2) = N3.frac (741666966583677918169) (61327720970070750501849) := hBridge9.trans hBridge8
  have hInt11 : (14145793169262939691484758690693074363241057719587220009575910867889122614736218781298277601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (867529256384890367927092675175216968369609211851337513277094561072298914894224084136615105617262505286030065784249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (302576883138095110055224748784120395586621155727700004932745100747456026536614378721 : Int) * (741666966583677918169 : Int) * (867529256384890367927092675175216968369609211851337513277094561072298914894224084136615105617262505286030065784249 : Int) = (224411279075375004530202785452183282765170509261828556500690782048445734682435573569742930311424612881849 : Int) * 14145793169262939691484758690693074363241057719587220009575910867889122614736218781298277601 * 61327720970070750501849 := rfl
  have hBridge15 : (q11EdgeS004G028082P01LogP4 * (q11EdgeS004G028082P01LogY ^ 2)) = N3.frac (224411279075375004530202785452183282765170509261828556500690782048445734682435573569742930311424612881849) (867529256384890367927092675175216968369609211851337513277094561072298914894224084136615105617262505286030065784249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (867529256384890367927092675175216968369609211851337513277094561072298914894224084136615105617262505286030065784249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (867529256384890367927092675175216968369609211851337513277094561072298914894224084136615105617262505286030065784249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (224411279075375004530202785452183282765170509261828556500690782048445734682435573569742930311424612881849 : Int) * 867529256384890367927092675175216968369609211851337513277094561072298914894224084136615105617262505286030065784249 = (224411279075375004530202785452183282765170509261828556500690782048445734682435573569742930311424612881849 : Int) * 867529256384890367927092675175216968369609211851337513277094561072298914894224084136615105617262505286030065784249 := rfl
  have hBridge19 : (q11EdgeS004G028082P01LogP4 * (q11EdgeS004G028082P01LogY ^ 2)) = q11EdgeS004G028082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P01LogY ^ 2) 4 q11EdgeS004G028082P01LogP4 q11EdgeS004G028082P01LogP5 q11EdgeS004G028082P01LogP4_exact hBridge19
theorem q11EdgeS004G028082P01LogP6_exact : (q11EdgeS004G028082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G028082P01LogP6 := by
  have hBridge1 : q11EdgeS004G028082P01LogP6 = N3.frac (166438432618996573106509109128237419100499399857094265660284534022555600334008289061552744435678721066483429183598363887414481) (53203592168945525538531297667508240155992888116880054346609821021192805989859245224385039052286682458023377374613724535444668100509576401) := rfl
  have hBridge2 : q11EdgeS004G028082P01LogP5 = N3.frac (224411279075375004530202785452183282765170509261828556500690782048445734682435573569742930311424612881849) (867529256384890367927092675175216968369609211851337513277094561072298914894224084136615105617262505286030065784249) := rfl
  have hBridge3 : q11EdgeS004G028082P01LogY = N3.frac (-27233563237) (247644343707) := rfl
  have hInt4 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27233563237 : Int) * (-27233563237 : Int) * (61327720970070750501849 : Int) = (741666966583677918169 : Int) * 247644343707 * 247644343707 := rfl
  have hBridge8 : (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogY) = N3.frac (741666966583677918169) (61327720970070750501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P01LogY ^ 2) = (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogY) := pow_two q11EdgeS004G028082P01LogY
  have hBridge10 : (q11EdgeS004G028082P01LogY ^ 2) = N3.frac (741666966583677918169) (61327720970070750501849) := hBridge9.trans hBridge8
  have hInt11 : (867529256384890367927092675175216968369609211851337513277094561072298914894224084136615105617262505286030065784249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53203592168945525538531297667508240155992888116880054346609821021192805989859245224385039052286682458023377374613724535444668100509576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (224411279075375004530202785452183282765170509261828556500690782048445734682435573569742930311424612881849 : Int) * (741666966583677918169 : Int) * (53203592168945525538531297667508240155992888116880054346609821021192805989859245224385039052286682458023377374613724535444668100509576401 : Int) = (166438432618996573106509109128237419100499399857094265660284534022555600334008289061552744435678721066483429183598363887414481 : Int) * 867529256384890367927092675175216968369609211851337513277094561072298914894224084136615105617262505286030065784249 * 61327720970070750501849 := rfl
  have hBridge15 : (q11EdgeS004G028082P01LogP5 * (q11EdgeS004G028082P01LogY ^ 2)) = N3.frac (166438432618996573106509109128237419100499399857094265660284534022555600334008289061552744435678721066483429183598363887414481) (53203592168945525538531297667508240155992888116880054346609821021192805989859245224385039052286682458023377374613724535444668100509576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53203592168945525538531297667508240155992888116880054346609821021192805989859245224385039052286682458023377374613724535444668100509576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53203592168945525538531297667508240155992888116880054346609821021192805989859245224385039052286682458023377374613724535444668100509576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (166438432618996573106509109128237419100499399857094265660284534022555600334008289061552744435678721066483429183598363887414481 : Int) * 53203592168945525538531297667508240155992888116880054346609821021192805989859245224385039052286682458023377374613724535444668100509576401 = (166438432618996573106509109128237419100499399857094265660284534022555600334008289061552744435678721066483429183598363887414481 : Int) * 53203592168945525538531297667508240155992888116880054346609821021192805989859245224385039052286682458023377374613724535444668100509576401 := rfl
  have hBridge19 : (q11EdgeS004G028082P01LogP5 * (q11EdgeS004G028082P01LogY ^ 2)) = q11EdgeS004G028082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P01LogY ^ 2) 5 q11EdgeS004G028082P01LogP5 q11EdgeS004G028082P01LogP6 q11EdgeS004G028082P01LogP5_exact hBridge19
def q11EdgeS004G028082P01LogPositive : QI := ⟨((1281437180229 : Rat) / 1099511627776), ((1281437180233 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G028082P01LogPositive_exact : logPos q11EdgeS004G028082P01LogArgument q11EdgeS004G028082P01LogK = q11EdgeS004G028082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G028082P01LogArgument q11EdgeS004G028082P01LogK q11EdgeS004G028082P01LogDown q11EdgeS004G028082P01LogUp q11EdgeS004G028082P01LogY q11EdgeS004G028082P01LogH0 q11EdgeS004G028082P01LogP6 q11EdgeS004G028082P01LogPositive
    q11EdgeS004G028082P01LogDown_exact q11EdgeS004G028082P01LogUp_exact q11EdgeS004G028082P01LogY_exact q11EdgeS004G028082P01LogH0_exact q11EdgeS004G028082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P01LogDown = N3.frac (110205390235) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G028082P01LogUp = N3.frac (881643121881) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G028082P01LogY = N3.frac (-27233563237) (247644343707) := rfl
  have hBridge7 : q11EdgeS004G028082P01LogH0 = N3.frac (111785007850288533805589664307251610120193032579735053809482210167010723904688507794039887909444166202460750553782756) (111332921236060930550643559980819510940766515520921647537227135337611694078092090797532271887548688178373858442311955) := rfl
  have hBridge8 : q11EdgeS004G028082P01LogP6 = N3.frac (166438432618996573106509109128237419100499399857094265660284534022555600334008289061552744435678721066483429183598363887414481) (53203592168945525538531297667508240155992888116880054346609821021192805989859245224385039052286682458023377374613724535444668100509576401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (110205390235 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110205390234 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G028082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (247644343707 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247644343706 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-27233563237 : Int) * 1 < (0 : Int) * 247644343707 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27233563236 rfl
  have hBridge16 : q11EdgeS004G028082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G028082P01LogY) = N3.frac (27233563237) (247644343707) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-27233563237) (247644343707))
  have hInt18 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (111332921236060930550643559980819510940766515520921647537227135337611694078092090797532271887548688178373858442311955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27570968212487432368077830537936137294946829887699870632125786781274515852777574232262333686744680988942183524431665415735117185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-27233563237 : Int) * (111785007850288533805589664307251610120193032579735053809482210167010723904688507794039887909444166202460750553782756 : Int) * (27570968212487432368077830537936137294946829887699870632125786781274515852777574232262333686744680988942183524431665415735117185 : Int) = (-3044304080239374214090538386985138521878346123407015832626131520809810880715482037796152659082239429795452995216925455086141172 : Int) * 247644343707 * 111332921236060930550643559980819510940766515520921647537227135337611694078092090797532271887548688178373858442311955 := rfl
  have hBridge22 : (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogH0) = N3.frac (-3044304080239374214090538386985138521878346123407015832626131520809810880715482037796152659082239429795452995216925455086141172) (27570968212487432368077830537936137294946829887699870632125786781274515852777574232262333686744680988942183524431665415735117185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27570968212487432368077830537936137294946829887699870632125786781274515852777574232262333686744680988942183524431665415735117185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27570968212487432368077830537936137294946829887699870632125786781274515852777574232262333686744680988942183524431665415735117185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3044304080239374214090538386985138521878346123407015832626131520809810880715482037796152659082239429795452995216925455086141172 : Int) * (27570968212487432368077830537936137294946829887699870632125786781274515852777574232262333686744680988942183524431665415735117185 : Int) = (-6088608160478748428181076773970277043756692246814031665252263041619621761430964075592305318164478859590905990433850910172282344 : Int) * 1 * 27570968212487432368077830537936137294946829887699870632125786781274515852777574232262333686744680988942183524431665415735117185 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogH0)) = N3.frac (-6088608160478748428181076773970277043756692246814031665252263041619621761430964075592305318164478859590905990433850910172282344) (27570968212487432368077830537936137294946829887699870632125786781274515852777574232262333686744680988942183524431665415735117185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (53203592168945525538531297667508240155992888116880054346609821021192805989859245224385039052286682458023377374613724535444668100509576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13175568665533399338223790951549138031445402080664240167104681827194024977668471280899206948773100734933508866399808495215078291163132360094220058507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27233563237 : Int) * (166438432618996573106509109128237419100499399857094265660284534022555600334008289061552744435678721066483429183598363887414481 : Int) * (13175568665533399338223790951549138031445402080664240167104681827194024977668471280899206948773100734933508866399808495215078291163132360094220058507 : Int) = (4532711579796606701182409359760387695423122064288725446929436416716345926044713061839972050999956329179360549884137326137639416743034997 : Int) * 247644343707 * 53203592168945525538531297667508240155992888116880054346609821021192805989859245224385039052286682458023377374613724535444668100509576401 := rfl
  have hBridge32 : ((-q11EdgeS004G028082P01LogY) * q11EdgeS004G028082P01LogP6) = N3.frac (4532711579796606701182409359760387695423122064288725446929436416716345926044713061839972050999956329179360549884137326137639416743034997) (13175568665533399338223790951549138031445402080664240167104681827194024977668471280899206948773100734933508866399808495215078291163132360094220058507) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (247644343707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-27233563237 : Int) * (-27233563237 : Int) * (61327720970070750501849 : Int) = (741666966583677918169 : Int) * 247644343707 * 247644343707 := rfl
  have hBridge37 : (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogY) = N3.frac (741666966583677918169) (61327720970070750501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G028082P01LogY ^ 2) = (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogY) := pow_two q11EdgeS004G028082P01LogY
  have hBridge39 : (q11EdgeS004G028082P01LogY ^ 2) = N3.frac (741666966583677918169) (61327720970070750501849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 61327720970070750501849 - (741666966583677918169 : Int) * 1) * (61327720970070750501849 : Int) = (60586054003487072583680 : Int) * 1 * 61327720970070750501849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G028082P01LogY ^ 2)) = N3.frac (60586054003487072583680) (61327720970070750501849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13175568665533399338223790951549138031445402080664240167104681827194024977668471280899206948773100734933508866399808495215078291163132360094220058507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (61327720970070750501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (13016229888702771577659654695076859355784255064183852567914655206704046455083401658152783157352651960644734610860274267015643496557849972016666378240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (60586054003487072583680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4532711579796606701182409359760387695423122064288725446929436416716345926044713061839972050999956329179360549884137326137639416743034997 : Int) * 61327720970070750501849 * (13016229888702771577659654695076859355784255064183852567914655206704046455083401658152783157352651960644734610860274267015643496557849972016666378240 : Int) = (4532711579796606701182409359760387695423122064288725446929436416716345926044713061839972050999956329179360549884137326137639416743034997 : Int) * 13175568665533399338223790951549138031445402080664240167104681827194024977668471280899206948773100734933508866399808495215078291163132360094220058507 * (60586054003487072583680 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G028082P01LogY) * q11EdgeS004G028082P01LogP6) / ((1 : Rat) - (q11EdgeS004G028082P01LogY ^ 2))) = N3.frac (4532711579796606701182409359760387695423122064288725446929436416716345926044713061839972050999956329179360549884137326137639416743034997) (13016229888702771577659654695076859355784255064183852567914655206704046455083401658152783157352651960644734610860274267015643496557849972016666378240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (13016229888702771577659654695076859355784255064183852567914655206704046455083401658152783157352651960644734610860274267015643496557849972016666378240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6508114944351385788829827347538429677892127532091926283957327603352023227541700829076391578676325980322367305430137133507821748278924986008333189120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4532711579796606701182409359760387695423122064288725446929436416716345926044713061839972050999956329179360549884137326137639416743034997 : Int) * (6508114944351385788829827347538429677892127532091926283957327603352023227541700829076391578676325980322367305430137133507821748278924986008333189120 : Int) = (4532711579796606701182409359760387695423122064288725446929436416716345926044713061839972050999956329179360549884137326137639416743034997 : Int) * 1 * 13016229888702771577659654695076859355784255064183852567914655206704046455083401658152783157352651960644734610860274267015643496557849972016666378240 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G028082P01LogY) * q11EdgeS004G028082P01LogP6) / ((1 : Rat) - (q11EdgeS004G028082P01LogY ^ 2)))) = N3.frac (4532711579796606701182409359760387695423122064288725446929436416716345926044713061839972050999956329179360549884137326137639416743034997) (6508114944351385788829827347538429677892127532091926283957327603352023227541700829076391578676325980322367305430137133507821748278924986008333189120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G028082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G028082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G028082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G028082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((881643121881 : Int) * 137438953472 - (110205390235 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS004G028082P01LogUp - q11EdgeS004G028082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (881643121880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110205390235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (881643121880 : Int) = (1 : Int) * 1099511627776 * (110205390235 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G028082P01LogUp - q11EdgeS004G028082P01LogDown) / q11EdgeS004G028082P01LogDown) = N3.frac (1) (881643121880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (27570968212487432368077830537936137294946829887699870632125786781274515852777574232262333686744680988942183524431665415735117185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6508114944351385788829827347538429677892127532091926283957327603352023227541700829076391578676325980322367305430137133507821748278924986008333189120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (100224970143011341147979341152091817039538763994215664772942845091621157704142192767776430311615420096964456503624111856020454923495444784528331112448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-6088608160478748428181076773970277043756692246814031665252263041619621761430964075592305318164478859590905990433850910172282344 : Int) * 6508114944351385788829827347538429677892127532091926283957327603352023227541700829076391578676325980322367305430137133507821748278924986008333189120 - (4532711579796606701182409359760387695423122064288725446929436416716345926044713061839972050999956329179360549884137326137639416743034997 : Int) * 27570968212487432368077830537936137294946829887699870632125786781274515852777574232262333686744680988942183524431665415735117185) * (100224970143011341147979341152091817039538763994215664772942845091621157704142192767776430311615420096964456503624111856020454923495444784528331112448 : Int) = (-22133084569080055961011043776384156644766087530670773580294364086434664916485772722259863568982088769655735046117152662760688030080337018250714331709 : Int) * 27570968212487432368077830537936137294946829887699870632125786781274515852777574232262333686744680988942183524431665415735117185 * 6508114944351385788829827347538429677892127532091926283957327603352023227541700829076391578676325980322367305430137133507821748278924986008333189120 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082P01LogY) * q11EdgeS004G028082P01LogP6) / ((1 : Rat) - (q11EdgeS004G028082P01LogY ^ 2))))) = N3.frac (-22133084569080055961011043776384156644766087530670773580294364086434664916485772722259863568982088769655735046117152662760688030080337018250714331709) (100224970143011341147979341152091817039538763994215664772942845091621157704142192767776430311615420096964456503624111856020454923495444784528331112448) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G028082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (100224970143011341147979341152091817039538763994215664772942845091621157704142192767776430311615420096964456503624111856020454923495444784528331112448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (47790989943986578535070105148359211463708288189990837465735838456926897861548515685928549915130338715059498073398643424997546636340830223335424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-22133084569080055961011043776384156644766087530670773580294364086434664916485772722259863568982088769655735046117152662760688030080337018250714331709 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 100224970143011341147979341152091817039538763994215664772942845091621157704142192767776430311615420096964456503624111856020454923495444784528331112448) * (47790989943986578535070105148359211463708288189990837465735838456926897861548515685928549915130338715059498073398643424997546636340830223335424000000000000000000000 : Int) = (55698502723496419679901498116382362294560482737483047186613388579111617161944062938366269329442156026664358327831591912267533905581480572256012981326913219263384991 : Int) * 100224970143011341147979341152091817039538763994215664772942845091621157704142192767776430311615420096964456503624111856020454923495444784528331112448 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082P01LogY) * q11EdgeS004G028082P01LogP6) / ((1 : Rat) - (q11EdgeS004G028082P01LogY ^ 2))))) + ((q11EdgeS004G028082P01LogK : Rat) * L2.lo)) = N3.frac (55698502723496419679901498116382362294560482737483047186613388579111617161944062938366269329442156026664358327831591912267533905581480572256012981326913219263384991) (47790989943986578535070105148359211463708288189990837465735838456926897861548515685928549915130338715059498073398643424997546636340830223335424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (27570968212487432368077830537936137294946829887699870632125786781274515852777574232262333686744680988942183524431665415735117185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6508114944351385788829827347538429677892127532091926283957327603352023227541700829076391578676325980322367305430137133507821748278924986008333189120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (501124850715056705739896705760459085197693819971078323864714225458105788520710963838882151558077100484822282518120559280102274617477223922641655562240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-6088608160478748428181076773970277043756692246814031665252263041619621761430964075592305318164478859590905990433850910172282344 : Int) * 6508114944351385788829827347538429677892127532091926283957327603352023227541700829076391578676325980322367305430137133507821748278924986008333189120 + (4532711579796606701182409359760387695423122064288725446929436416716345926044713061839972050999956329179360549884137326137639416743034997 : Int) * 27570968212487432368077830537936137294946829887699870632125786781274515852777574232262333686744680988942183524431665415735117185) * (501124850715056705739896705760459085197693819971078323864714225458105788520710963838882151558077100484822282518120559280102274617477223922641655562240 : Int) = (-110665422844702242221766541449938692182427337948258707103571356713346191374254546338688432033387088152424681955892141789121283002176488621075144269007 : Int) * 27570968212487432368077830537936137294946829887699870632125786781274515852777574232262333686744680988942183524431665415735117185 * 6508114944351385788829827347538429677892127532091926283957327603352023227541700829076391578676325980322367305430137133507821748278924986008333189120 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P01LogY) * q11EdgeS004G028082P01LogP6) / ((1 : Rat) - (q11EdgeS004G028082P01LogY ^ 2))))) = N3.frac (-110665422844702242221766541449938692182427337948258707103571356713346191374254546338688432033387088152424681955892141789121283002176488621075144269007) (501124850715056705739896705760459085197693819971078323864714225458105788520710963838882151558077100484822282518120559280102274617477223922641655562240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (501124850715056705739896705760459085197693819971078323864714225458105788520710963838882151558077100484822282518120559280102274617477223922641655562240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (881643121880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (501124850715056705739896705760459085197693819971078323864714225458105788520710963838882151558077100484822282518120559280102274617477223922641655562240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-110665422844702242221766541449938692182427337948258707103571356713346191374254546338688432033387088152424681955892141789121283002176488621075144269007 : Int) * 881643121880 + (1 : Int) * 501124850715056705739896705760459085197693819971078323864714225458105788520710963838882151558077100484822282518120559280102274617477223922641655562240) * (501124850715056705739896705760459085197693819971078323864714225458105788520710963838882151558077100484822282518120559280102274617477223922641655562240 : Int) = (-110665422844133843469166433765945542823020622122570566909523934487609818088572099214916048519356148802294085890854735632934415706428985074955291876559 : Int) * 501124850715056705739896705760459085197693819971078323864714225458105788520710963838882151558077100484822282518120559280102274617477223922641655562240 * 881643121880 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P01LogY) * q11EdgeS004G028082P01LogP6) / ((1 : Rat) - (q11EdgeS004G028082P01LogY ^ 2))))) + ((q11EdgeS004G028082P01LogUp - q11EdgeS004G028082P01LogDown) / q11EdgeS004G028082P01LogDown)) = N3.frac (-110665422844133843469166433765945542823020622122570566909523934487609818088572099214916048519356148802294085890854735632934415706428985074955291876559) (501124850715056705739896705760459085197693819971078323864714225458105788520710963838882151558077100484822282518120559280102274617477223922641655562240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G028082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (501124850715056705739896705760459085197693819971078323864714225458105788520710963838882151558077100484822282518120559280102274617477223922641655562240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (47790989943986578535070105148359211463708288189990837465735838456926897861548515685928549915130338715059498073398643424997546636340830223335424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-110665422844133843469166433765945542823020622122570566909523934487609818088572099214916048519356148802294085890854735632934415706428985074955291876559 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 501124850715056705739896705760459085197693819971078323864714225458105788520710963838882151558077100484822282518120559280102274617477223922641655562240) * (47790989943986578535070105148359211463708288189990837465735838456926897861548515685928549915130338715059498073398643424997546636340830223335424000000000000000000000 : Int) = (55698502723617196460687157412170684153184903756303258517250678921872243300782467865362450903557500739271012842415864476377209218482876478214044095067925263010837089 : Int) * 501124850715056705739896705760459085197693819971078323864714225458105788520710963838882151558077100484822282518120559280102274617477223922641655562240 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P01LogY) * q11EdgeS004G028082P01LogP6) / ((1 : Rat) - (q11EdgeS004G028082P01LogY ^ 2))))) + ((q11EdgeS004G028082P01LogUp - q11EdgeS004G028082P01LogDown) / q11EdgeS004G028082P01LogDown)) + ((q11EdgeS004G028082P01LogK : Rat) * L2.hi)) = N3.frac (55698502723617196460687157412170684153184903756303258517250678921872243300782467865362450903557500739271012842415864476377209218482876478214044095067925263010837089) (47790989943986578535070105148359211463708288189990837465735838456926897861548515685928549915130338715059498073398643424997546636340830223335424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (47790989943986578535070105148359211463708288189990837465735838456926897861548515685928549915130338715059498073398643424997546636340830223335424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1281437180229 : Int) * 47790989943986578535070105148359211463708288189990837465735838456926897861548515685928549915130338715059498073398643424997546636340830223335424000000000000000000000 ≤ (55698502723496419679901498116382362294560482737483047186613388579111617161944062938366269329442156026664358327831591912267533905581480572256012981326913219263384991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22861791354843937136605414856082179175972717919122876580759469233834057965433575695870468877182775496639362691945774807647215829562771894408950109776831130177110016 rfl
  have hInt115 : (55698502723496419679901498116382362294560482737483047186613388579111617161944062938366269329442156026664358327831591912267533905581480572256012981326913219263384991 : Int) * 1099511627776 < ((1281437180229 : Int)+1) * 47790989943986578535070105148359211463708288189990837465735838456926897861548515685928549915130338715059498073398643424997546636340830223335424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24929198589142641398464690292277032287735570270867960884976369223092839896114939990058081037947563218420135381452868617350330806778058328926473890223168869822889983 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082P01LogY) * q11EdgeS004G028082P01LogP6) / ((1 : Rat) - (q11EdgeS004G028082P01LogY ^ 2))))) + ((q11EdgeS004G028082P01LogK : Rat) * L2.lo))) = N3.frac (1281437180229) 1099511627776 := root129_rdn_cert (1281437180229 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (47790989943986578535070105148359211463708288189990837465735838456926897861548515685928549915130338715059498073398643424997546636340830223335424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1281437180233 : Int)-1) * 47790989943986578535070105148359211463708288189990837465735838456926897861548515685928549915130338715059498073398643424997546636340830223335424000000000000000000000 < (55698502723617196460687157412170684153184903756303258517250678921872243300782467865362450903557500739271012842415864476377209218482876478214044095067925263010837089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12284296362069574000958727318543443413406744586476408398212977298241739485778077330105471269289372691673527364836264011710521863077287833837031220158410454743384063 rfl
  have hInt119 : (55698502723617196460687157412170684153184903756303258517250678921872243300782467865362450903557500739271012842415864476377209218482876478214044095067925263010837089 : Int) * 1099511627776 ≤ (1281437180233 : Int) * 47790989943986578535070105148359211463708288189990837465735838456926897861548515685928549915130338715059498073398643424997546636340830223335424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35506693581917004534111377829815768050301543603514429067522861158685158375770438355823078645840966023385970708562379413287024773263542389498392779841589545256615936 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P01LogY) * q11EdgeS004G028082P01LogP6) / ((1 : Rat) - (q11EdgeS004G028082P01LogY ^ 2))))) + ((q11EdgeS004G028082P01LogUp - q11EdgeS004G028082P01LogDown) / q11EdgeS004G028082P01LogDown)) + ((q11EdgeS004G028082P01LogK : Rat) * L2.hi))) = N3.frac (1281437180233) 1099511627776 := root129_rup_cert (1281437180233 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G028082P01LogPositive.lo = N3.frac (1281437180229) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G028082P01LogPositive.hi = N3.frac (1281437180233) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1281437180229 : Int) * 1099511627776 = (1281437180229 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082P01LogY) * q11EdgeS004G028082P01LogP6) / ((1 : Rat) - (q11EdgeS004G028082P01LogY ^ 2))))) + ((q11EdgeS004G028082P01LogK : Rat) * L2.lo))) = q11EdgeS004G028082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1281437180233 : Int) * 1099511627776 = (1281437180233 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G028082P01LogY * q11EdgeS004G028082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P01LogY) * q11EdgeS004G028082P01LogP6) / ((1 : Rat) - (q11EdgeS004G028082P01LogY ^ 2))))) + ((q11EdgeS004G028082P01LogUp - q11EdgeS004G028082P01LogDown) / q11EdgeS004G028082P01LogDown)) + ((q11EdgeS004G028082P01LogK : Rat) * L2.hi))) = q11EdgeS004G028082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G028082P01LogValue : QI := ⟨((1281437180229 : Rat) / 1099511627776), ((1281437180233 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G028082P01LogValue_exact : logI q11EdgeS004G028082P01LogArgument = q11EdgeS004G028082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G028082P01LogArgument q11EdgeS004G028082P01LogK q11EdgeS004G028082P01LogPositive q11EdgeS004G028082P01LogValue q11EdgeS004G028082P01LogK_exact q11EdgeS004G028082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P01LogArgument = N3.frac (30371159715626835129573664252640562920970929) (9469093113647809207343020134934861506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9469093113647809207343020134934861506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9469093113647809207343020134934861506249999 rfl
  have hInt7 : (0 : Int) * 9469093113647809207343020134934861506250000 < (30371159715626835129573664252640562920970929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30371159715626835129573664252640562920970928 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G028082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082P01LogPositive.lo = N3.frac (1281437180229) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G028082P01LogPositive.hi = N3.frac (1281437180233) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G028082P01LogValue.lo = N3.frac (1281437180229) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G028082P01LogValue.hi = N3.frac (1281437180233) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1281437180229 : Int) * 1099511627776 = (1281437180229 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G028082P01LogPositive.lo = q11EdgeS004G028082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1281437180233 : Int) * 1099511627776 = (1281437180233 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G028082P01LogPositive.hi = q11EdgeS004G028082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G028082P01AtanMagnitude : Rat := ((4775360254258076852423 : Rat) / 2750835174575000000000)
def q11EdgeS004G028082P01AtanReduced : Rat := ((2750835174575000000000 : Rat) / 4775360254258076852423)
def q11EdgeS004G028082P01AtanRatio : Rat := ((726310094891923147577 : Rat) / 12301555683091153704846)
def q11EdgeS004G028082P01AtanDown : Rat := ((32458756245 : Rat) / 549755813888)
def q11EdgeS004G028082P01AtanUp : Rat := ((64917512491 : Rat) / 1099511627776)
def q11EdgeS004G028082P01AtanIndex : Nat := 2
theorem q11EdgeS004G028082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G028082P01AtanArgument = q11EdgeS004G028082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G028082P01AtanArgument = N3.frac (4775360254258076852423) (2750835174575000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2750835174575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2750835174574999999999 rfl
  have hInt5 : (0 : Int) * 2750835174575000000000 ≤ (4775360254258076852423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4775360254258076852423 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G028082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G028082P01AtanMagnitude = N3.frac (4775360254258076852423) (2750835174575000000000) := rfl
  have hInt8 : (2750835174575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2750835174575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4775360254258076852423 : Int) * 2750835174575000000000 = (4775360254258076852423 : Int) * 2750835174575000000000 := rfl
  have hBridge11 : q11EdgeS004G028082P01AtanArgument = q11EdgeS004G028082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G028082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G028082P01AtanMagnitude = q11EdgeS004G028082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G028082P01AtanMagnitude = N3.frac (4775360254258076852423) (2750835174575000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2750835174575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2750835174574999999999 rfl
  have hInt5 : (1 : Int) * 2750835174575000000000 < (4775360254258076852423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2024525079683076852422 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G028082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2750835174575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4775360254258076852423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4775360254258076852423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2750835174575000000000 * (4775360254258076852423 : Int) = (2750835174575000000000 : Int) * 1 * (4775360254258076852423 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G028082P01AtanMagnitude) = N3.frac (2750835174575000000000) (4775360254258076852423) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G028082P01AtanReduced = N3.frac (2750835174575000000000) (4775360254258076852423) := rfl
  have hInt14 : (4775360254258076852423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4775360254258076852423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2750835174575000000000 : Int) * 4775360254258076852423 = (2750835174575000000000 : Int) * 4775360254258076852423 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G028082P01AtanMagnitude) = q11EdgeS004G028082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G028082P01AtanIndex_exact : atIdx q11EdgeS004G028082P01AtanReduced = q11EdgeS004G028082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G028082P01AtanReduced = N3.frac (2750835174575000000000) (4775360254258076852423) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4775360254258076852423 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4775360254258076852422 rfl
  have hInt12 : (1 : Int) * 4775360254258076852423 ≤ (2750835174575000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17231321142341923147577 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (4775360254258076852423 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4775360254258076852422 rfl
  have hInt24 : (3 : Int) * 4775360254258076852423 ≤ (2750835174575000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7680600633825769442731 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (4775360254258076852423 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4775360254258076852422 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (2750835174575000000000 : Int) * 8 < (5 : Int) * 4775360254258076852423 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1870119874690384262114 rfl
  have hBridge37 : q11EdgeS004G028082P01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G028082P01AtanIndex]
theorem q11EdgeS004G028082P01AtanRatio_exact : (q11EdgeS004G028082P01AtanReduced - (q11EdgeS004G028082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G028082P01AtanReduced * ((q11EdgeS004G028082P01AtanIndex : Rat) / 4)) = q11EdgeS004G028082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G028082P01AtanReduced = N3.frac (2750835174575000000000) (4775360254258076852423) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G028082P01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G028082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G028082P01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G028082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4775360254258076852423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9550720508516153704846 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2750835174575000000000 : Int) * 2 - (1 : Int) * 4775360254258076852423) * (9550720508516153704846 : Int) = (726310094891923147577 : Int) * 4775360254258076852423 * 2 := rfl
  have hBridge16 : (q11EdgeS004G028082P01AtanReduced - ((q11EdgeS004G028082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (726310094891923147577) (9550720508516153704846) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4775360254258076852423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4775360254258076852423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2750835174575000000000 : Int) * (1 : Int) * (4775360254258076852423 : Int) = (1375417587287500000000 : Int) * 4775360254258076852423 * 2 := rfl
  have hBridge22 : (q11EdgeS004G028082P01AtanReduced * ((q11EdgeS004G028082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1375417587287500000000) (4775360254258076852423) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4775360254258076852423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4775360254258076852423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4775360254258076852423 + (1375417587287500000000 : Int) * 1) * (4775360254258076852423 : Int) = (6150777841545576852423 : Int) * 1 * 4775360254258076852423 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G028082P01AtanReduced * ((q11EdgeS004G028082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6150777841545576852423) (4775360254258076852423) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9550720508516153704846 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4775360254258076852423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12301555683091153704846 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6150777841545576852423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (726310094891923147577 : Int) * 4775360254258076852423 * (12301555683091153704846 : Int) = (726310094891923147577 : Int) * 9550720508516153704846 * (6150777841545576852423 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G028082P01AtanReduced - ((q11EdgeS004G028082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082P01AtanReduced * ((q11EdgeS004G028082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (726310094891923147577) (12301555683091153704846) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G028082P01AtanRatio = N3.frac (726310094891923147577) (12301555683091153704846) := rfl
  have hInt35 : (12301555683091153704846 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12301555683091153704846 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (726310094891923147577 : Int) * 12301555683091153704846 = (726310094891923147577 : Int) * 12301555683091153704846 := rfl
  have hBridge38 : ((q11EdgeS004G028082P01AtanReduced - ((q11EdgeS004G028082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082P01AtanReduced * ((q11EdgeS004G028082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G028082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G028082P01AtanDown_exact : rdn q11EdgeS004G028082P01AtanRatio = q11EdgeS004G028082P01AtanDown := by
  have hBridge1 : q11EdgeS004G028082P01AtanRatio = N3.frac (726310094891923147577) (12301555683091153704846) := rfl
  have hInt2 : 0 < (12301555683091153704846 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (64917512490 : Int) * 12301555683091153704846 ≤ (726310094891923147577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1258990344630761772212 rfl
  have hInt4 : (726310094891923147577 : Int) * 1099511627776 < ((64917512490 : Int)+1) * 12301555683091153704846 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11042565338460391932633 rfl
  have hBridge5 : (rdn q11EdgeS004G028082P01AtanRatio) = N3.frac (64917512490) 1099511627776 := root129_rdn_cert (64917512490 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082P01AtanDown = N3.frac (32458756245) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64917512490 : Int) * 549755813888 = (32458756245 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G028082P01AtanRatio) = q11EdgeS004G028082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G028082P01AtanUp_exact : rup q11EdgeS004G028082P01AtanRatio = q11EdgeS004G028082P01AtanUp := by
  have hBridge1 : q11EdgeS004G028082P01AtanRatio = N3.frac (726310094891923147577) (12301555683091153704846) := rfl
  have hInt2 : 0 < (12301555683091153704846 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((64917512491 : Int)-1) * 12301555683091153704846 < (726310094891923147577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1258990344630761772211 rfl
  have hInt4 : (726310094891923147577 : Int) * 1099511627776 ≤ (64917512491 : Int) * 12301555683091153704846 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11042565338460391932634 rfl
  have hBridge5 : (rup q11EdgeS004G028082P01AtanRatio) = N3.frac (64917512491) 1099511627776 := root129_rup_cert (64917512491 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082P01AtanUp = N3.frac (64917512491) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64917512491 : Int) * 1099511627776 = (64917512491 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G028082P01AtanRatio) = q11EdgeS004G028082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G028082P01AtanH0 : Rat := ((193947929868235168505239408423166849686633826323353429173949177770063765124947238790725666722819598059082761264732264273 : Rat) / (77 * 2 ^ 390))
def q11EdgeS004G028082P01AtanH1 : Rat := ((641124418277466947045856776318153491047712613151211200239077613361216130620837760348393439146997 : Rat) / (231 * 2 ^ 312))
def q11EdgeS004G028082P01AtanH2 : Rat := ((2120459137843092708824012598322475428252967341963319076467351889601824293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G028082P01AtanH3 : Rat := ((1002065866470638539035789807080743109568755366871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G028082P01AtanH4 : Rat := ((3315063866227479291941759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G028082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082P01AtanP1 : Rat := ((1053570856972326500025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G028082P01AtanP2 : Rat := ((1110011550661402462831065365450866325000625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G028082P01AtanP3 : Rat := ((1169475820679514804967358151012466999603321091676991862187515625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G028082P01AtanP4 : Rat := ((1232125642601731246319309726749863958788430110866093052186486524725819207906250390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G028082P01AtanP5 : Rat := ((1298131669173484469928577375880315859128909376495009647530520258366302624363511604975517875637695322265625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G028082P01AtanP6 : Rat := ((1367673695154024667944422863947804134869926838738586993419786247194286264690377131967335759463223878377213898280849609619140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G028082P01AtanH6_exact : hsum (-q11EdgeS004G028082P01AtanDown ^ 2) 6 0 = q11EdgeS004G028082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G028082P01AtanDown = N3.frac (32458756245) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32458756245 : Int) * (32458756245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1053570856972326500025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanDown) = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P01AtanDown ^ 2) = (q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanDown) := pow_two q11EdgeS004G028082P01AtanDown
  have hBridge8 : (q11EdgeS004G028082P01AtanDown ^ 2) = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P01AtanDown ^ 2)) = N3.frac (-1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G028082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G028082P01AtanH5_exact : hsum (-q11EdgeS004G028082P01AtanDown ^ 2) 5 1 = q11EdgeS004G028082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G028082P01AtanDown = N3.frac (32458756245) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32458756245 : Int) * (32458756245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1053570856972326500025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanDown) = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P01AtanDown ^ 2) = (q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanDown) := pow_two q11EdgeS004G028082P01AtanDown
  have hBridge8 : (q11EdgeS004G028082P01AtanDown ^ 2) = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P01AtanDown ^ 2)) = N3.frac (-1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1053570856972326500025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P01AtanDown ^ 2)) * q11EdgeS004G028082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082P01AtanDown ^ 2)) * q11EdgeS004G028082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082P01AtanDown ^ 2)) * q11EdgeS004G028082P01AtanH6)) = q11EdgeS004G028082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P01AtanDown ^ 2) 5 0 q11EdgeS004G028082P01AtanH6 q11EdgeS004G028082P01AtanH5 q11EdgeS004G028082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d3ee5d9ff1810ae5 : q11EdgeS004G028082P01AtanH4 = N3.frac (3315063866227479291941759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G028082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P01AtanH4_exact : hsum (-q11EdgeS004G028082P01AtanDown ^ 2) 4 2 = q11EdgeS004G028082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G028082P01AtanDown = N3.frac (32458756245) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32458756245 : Int) * (32458756245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1053570856972326500025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanDown) = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P01AtanDown ^ 2) = (q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanDown) := pow_two q11EdgeS004G028082P01AtanDown
  have hBridge8 : (q11EdgeS004G028082P01AtanDown ^ 2) = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P01AtanDown ^ 2)) = N3.frac (-1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P01AtanH4 = N3.frac (3315063866227479291941759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d3ee5d9ff1810ae5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1053570856972326500025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1053570856972326500025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P01AtanDown ^ 2)) * q11EdgeS004G028082P01AtanH5) = N3.frac (-1053570856972326500025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1053570856972326500025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3315063866227479291941759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082P01AtanDown ^ 2)) * q11EdgeS004G028082P01AtanH5)) = N3.frac (3315063866227479291941759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3315063866227479291941759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3315063866227479291941759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082P01AtanDown ^ 2)) * q11EdgeS004G028082P01AtanH5)) = q11EdgeS004G028082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P01AtanDown ^ 2) 4 1 q11EdgeS004G028082P01AtanH5 q11EdgeS004G028082P01AtanH4 q11EdgeS004G028082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a83e2e8ece1d7a88 : q11EdgeS004G028082P01AtanH3 = N3.frac (1002065866470638539035789807080743109568755366871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G028082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P01AtanH3_exact : hsum (-q11EdgeS004G028082P01AtanDown ^ 2) 3 3 = q11EdgeS004G028082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G028082P01AtanDown = N3.frac (32458756245) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32458756245 : Int) * (32458756245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1053570856972326500025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanDown) = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P01AtanDown ^ 2) = (q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanDown) := pow_two q11EdgeS004G028082P01AtanDown
  have hBridge8 : (q11EdgeS004G028082P01AtanDown ^ 2) = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P01AtanDown ^ 2)) = N3.frac (-1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P01AtanH3 = N3.frac (1002065866470638539035789807080743109568755366871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a83e2e8ece1d7a88
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P01AtanH4 = N3.frac (3315063866227479291941759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d3ee5d9ff1810ae5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1053570856972326500025 : Int) * (3315063866227479291941759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-388072742051031032749073630243066634956893775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P01AtanDown ^ 2)) * q11EdgeS004G028082P01AtanH4) = N3.frac (-388072742051031032749073630243066634956893775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-388072742051031032749073630243066634956893775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002065866470638539035789807080743109568755366871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082P01AtanDown ^ 2)) * q11EdgeS004G028082P01AtanH4)) = N3.frac (1002065866470638539035789807080743109568755366871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002065866470638539035789807080743109568755366871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002065866470638539035789807080743109568755366871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082P01AtanDown ^ 2)) * q11EdgeS004G028082P01AtanH4)) = q11EdgeS004G028082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P01AtanDown ^ 2) 3 2 q11EdgeS004G028082P01AtanH4 q11EdgeS004G028082P01AtanH3 q11EdgeS004G028082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e9dcfd894f913084 : q11EdgeS004G028082P01AtanH2 = N3.frac (2120459137843092708824012598322475428252967341963319076467351889601824293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G028082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P01AtanH2_exact : hsum (-q11EdgeS004G028082P01AtanDown ^ 2) 2 4 = q11EdgeS004G028082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G028082P01AtanDown = N3.frac (32458756245) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32458756245 : Int) * (32458756245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1053570856972326500025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanDown) = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P01AtanDown ^ 2) = (q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanDown) := pow_two q11EdgeS004G028082P01AtanDown
  have hBridge8 : (q11EdgeS004G028082P01AtanDown ^ 2) = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P01AtanDown ^ 2)) = N3.frac (-1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P01AtanH2 = N3.frac (2120459137843092708824012598322475428252967341963319076467351889601824293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e9dcfd894f913084
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P01AtanH3 = N3.frac (1002065866470638539035789807080743109568755366871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a83e2e8ece1d7a88
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1053570856972326500025 : Int) * (1002065866470638539035789807080743109568755366871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1055747393680187541178441451769682220394844293031996504541114265671775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P01AtanDown ^ 2)) * q11EdgeS004G028082P01AtanH3) = N3.frac (-1055747393680187541178441451769682220394844293031996504541114265671775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1055747393680187541178441451769682220394844293031996504541114265671775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2120459137843092708824012598322475428252967341963319076467351889601824293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082P01AtanDown ^ 2)) * q11EdgeS004G028082P01AtanH3)) = N3.frac (2120459137843092708824012598322475428252967341963319076467351889601824293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2120459137843092708824012598322475428252967341963319076467351889601824293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2120459137843092708824012598322475428252967341963319076467351889601824293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082P01AtanDown ^ 2)) * q11EdgeS004G028082P01AtanH3)) = q11EdgeS004G028082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P01AtanDown ^ 2) 2 3 q11EdgeS004G028082P01AtanH3 q11EdgeS004G028082P01AtanH2 q11EdgeS004G028082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a1d1df927f8d37e4 : q11EdgeS004G028082P01AtanH1 = N3.frac (641124418277466947045856776318153491047712613151211200239077613361216130620837760348393439146997) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G028082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P01AtanH1_exact : hsum (-q11EdgeS004G028082P01AtanDown ^ 2) 1 5 = q11EdgeS004G028082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G028082P01AtanDown = N3.frac (32458756245) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32458756245 : Int) * (32458756245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1053570856972326500025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanDown) = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P01AtanDown ^ 2) = (q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanDown) := pow_two q11EdgeS004G028082P01AtanDown
  have hBridge8 : (q11EdgeS004G028082P01AtanDown ^ 2) = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P01AtanDown ^ 2)) = N3.frac (-1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P01AtanH1 = N3.frac (641124418277466947045856776318153491047712613151211200239077613361216130620837760348393439146997) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a1d1df927f8d37e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P01AtanH2 = N3.frac (2120459137843092708824012598322475428252967341963319076467351889601824293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e9dcfd894f913084
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1053570856972326500025 : Int) * (2120459137843092708824012598322475428252967341963319076467351889601824293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-446810790206429558173615413552368640877368821291921907185331747186965424706843362733542021465 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P01AtanDown ^ 2)) * q11EdgeS004G028082P01AtanH2) = N3.frac (-446810790206429558173615413552368640877368821291921907185331747186965424706843362733542021465) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-446810790206429558173615413552368640877368821291921907185331747186965424706843362733542021465 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (641124418277466947045856776318153491047712613151211200239077613361216130620837760348393439146997 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082P01AtanDown ^ 2)) * q11EdgeS004G028082P01AtanH2)) = N3.frac (641124418277466947045856776318153491047712613151211200239077613361216130620837760348393439146997) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (641124418277466947045856776318153491047712613151211200239077613361216130620837760348393439146997 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (641124418277466947045856776318153491047712613151211200239077613361216130620837760348393439146997 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082P01AtanDown ^ 2)) * q11EdgeS004G028082P01AtanH2)) = q11EdgeS004G028082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P01AtanDown ^ 2) 1 4 q11EdgeS004G028082P01AtanH2 q11EdgeS004G028082P01AtanH1 q11EdgeS004G028082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9bd6b83c7a3426f2 : q11EdgeS004G028082P01AtanH0 = N3.frac (193947929868235168505239408423166849686633826323353429173949177770063765124947238790725666722819598059082761264732264273) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G028082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P01AtanH0_exact : hsum (-q11EdgeS004G028082P01AtanDown ^ 2) 0 6 = q11EdgeS004G028082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G028082P01AtanDown = N3.frac (32458756245) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32458756245 : Int) * (32458756245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1053570856972326500025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanDown) = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P01AtanDown ^ 2) = (q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanDown) := pow_two q11EdgeS004G028082P01AtanDown
  have hBridge8 : (q11EdgeS004G028082P01AtanDown ^ 2) = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P01AtanDown ^ 2)) = N3.frac (-1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P01AtanH0 = N3.frac (193947929868235168505239408423166849686633826323353429173949177770063765124947238790725666722819598059082761264732264273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9bd6b83c7a3426f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P01AtanH1 = N3.frac (641124418277466947045856776318153491047712613151211200239077613361216130620837760348393439146997) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a1d1df927f8d37e4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1053570856972326500025 : Int) * (641124418277466947045856776318153491047712613151211200239077613361216130620837760348393439146997 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-225156667596825052871701190340879144799128801500292005700012126059151764991015102323837381253266218812301471499724975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P01AtanDown ^ 2)) * q11EdgeS004G028082P01AtanH1) = N3.frac (-225156667596825052871701190340879144799128801500292005700012126059151764991015102323837381253266218812301471499724975) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-225156667596825052871701190340879144799128801500292005700012126059151764991015102323837381253266218812301471499724975 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193947929868235168505239408423166849686633826323353429173949177770063765124947238790725666722819598059082761264732264273 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082P01AtanDown ^ 2)) * q11EdgeS004G028082P01AtanH1)) = N3.frac (193947929868235168505239408423166849686633826323353429173949177770063765124947238790725666722819598059082761264732264273) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193947929868235168505239408423166849686633826323353429173949177770063765124947238790725666722819598059082761264732264273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193947929868235168505239408423166849686633826323353429173949177770063765124947238790725666722819598059082761264732264273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082P01AtanDown ^ 2)) * q11EdgeS004G028082P01AtanH1)) = q11EdgeS004G028082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P01AtanDown ^ 2) 0 5 q11EdgeS004G028082P01AtanH1 q11EdgeS004G028082P01AtanH0 q11EdgeS004G028082P01AtanH1_exact hBridge33
theorem q11EdgeS004G028082P01AtanP0_exact : (q11EdgeS004G028082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G028082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G028082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b9dc528832f9f7f4 : q11EdgeS004G028082P01AtanP1 = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G028082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P01AtanP1_exact : (q11EdgeS004G028082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G028082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G028082P01AtanP1 = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b9dc528832f9f7f4
  have hBridge2 : q11EdgeS004G028082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082P01AtanDown = N3.frac (32458756245) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32458756245 : Int) * (32458756245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1053570856972326500025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanDown) = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P01AtanDown ^ 2) = (q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanDown) := pow_two q11EdgeS004G028082P01AtanDown
  have hBridge10 : (q11EdgeS004G028082P01AtanDown ^ 2) = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1053570856972326500025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1053570856972326500025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P01AtanP0 * (q11EdgeS004G028082P01AtanDown ^ 2)) = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1053570856972326500025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1053570856972326500025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P01AtanP0 * (q11EdgeS004G028082P01AtanDown ^ 2)) = q11EdgeS004G028082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P01AtanDown ^ 2) 0 q11EdgeS004G028082P01AtanP0 q11EdgeS004G028082P01AtanP1 q11EdgeS004G028082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_49226ab95702f116 : q11EdgeS004G028082P01AtanP2 = N3.frac (1110011550661402462831065365450866325000625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G028082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P01AtanP2_exact : (q11EdgeS004G028082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G028082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G028082P01AtanP2 = N3.frac (1110011550661402462831065365450866325000625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_49226ab95702f116
  have hBridge2 : q11EdgeS004G028082P01AtanP1 = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b9dc528832f9f7f4
  have hBridge3 : q11EdgeS004G028082P01AtanDown = N3.frac (32458756245) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32458756245 : Int) * (32458756245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1053570856972326500025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanDown) = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P01AtanDown ^ 2) = (q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanDown) := pow_two q11EdgeS004G028082P01AtanDown
  have hBridge10 : (q11EdgeS004G028082P01AtanDown ^ 2) = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1053570856972326500025 : Int) * (1053570856972326500025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1110011550661402462831065365450866325000625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P01AtanP1 * (q11EdgeS004G028082P01AtanDown ^ 2)) = N3.frac (1110011550661402462831065365450866325000625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1110011550661402462831065365450866325000625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1110011550661402462831065365450866325000625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P01AtanP1 * (q11EdgeS004G028082P01AtanDown ^ 2)) = q11EdgeS004G028082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P01AtanDown ^ 2) 1 q11EdgeS004G028082P01AtanP1 q11EdgeS004G028082P01AtanP2 q11EdgeS004G028082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_21623935cbdc2ea0 : q11EdgeS004G028082P01AtanP3 = N3.frac (1169475820679514804967358151012466999603321091676991862187515625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G028082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P01AtanP3_exact : (q11EdgeS004G028082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G028082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G028082P01AtanP3 = N3.frac (1169475820679514804967358151012466999603321091676991862187515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_21623935cbdc2ea0
  have hBridge2 : q11EdgeS004G028082P01AtanP2 = N3.frac (1110011550661402462831065365450866325000625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_49226ab95702f116
  have hBridge3 : q11EdgeS004G028082P01AtanDown = N3.frac (32458756245) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32458756245 : Int) * (32458756245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1053570856972326500025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanDown) = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P01AtanDown ^ 2) = (q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanDown) := pow_two q11EdgeS004G028082P01AtanDown
  have hBridge10 : (q11EdgeS004G028082P01AtanDown ^ 2) = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1110011550661402462831065365450866325000625 : Int) * (1053570856972326500025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1169475820679514804967358151012466999603321091676991862187515625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P01AtanP2 * (q11EdgeS004G028082P01AtanDown ^ 2)) = N3.frac (1169475820679514804967358151012466999603321091676991862187515625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1169475820679514804967358151012466999603321091676991862187515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1169475820679514804967358151012466999603321091676991862187515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P01AtanP2 * (q11EdgeS004G028082P01AtanDown ^ 2)) = q11EdgeS004G028082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P01AtanDown ^ 2) 2 q11EdgeS004G028082P01AtanP2 q11EdgeS004G028082P01AtanP3 q11EdgeS004G028082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_80b0c9a8a48c8083 : q11EdgeS004G028082P01AtanP4 = N3.frac (1232125642601731246319309726749863958788430110866093052186486524725819207906250390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G028082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P01AtanP4_exact : (q11EdgeS004G028082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G028082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G028082P01AtanP4 = N3.frac (1232125642601731246319309726749863958788430110866093052186486524725819207906250390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_80b0c9a8a48c8083
  have hBridge2 : q11EdgeS004G028082P01AtanP3 = N3.frac (1169475820679514804967358151012466999603321091676991862187515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_21623935cbdc2ea0
  have hBridge3 : q11EdgeS004G028082P01AtanDown = N3.frac (32458756245) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32458756245 : Int) * (32458756245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1053570856972326500025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanDown) = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P01AtanDown ^ 2) = (q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanDown) := pow_two q11EdgeS004G028082P01AtanDown
  have hBridge10 : (q11EdgeS004G028082P01AtanDown ^ 2) = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1169475820679514804967358151012466999603321091676991862187515625 : Int) * (1053570856972326500025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1232125642601731246319309726749863958788430110866093052186486524725819207906250390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P01AtanP3 * (q11EdgeS004G028082P01AtanDown ^ 2)) = N3.frac (1232125642601731246319309726749863958788430110866093052186486524725819207906250390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1232125642601731246319309726749863958788430110866093052186486524725819207906250390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1232125642601731246319309726749863958788430110866093052186486524725819207906250390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P01AtanP3 * (q11EdgeS004G028082P01AtanDown ^ 2)) = q11EdgeS004G028082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P01AtanDown ^ 2) 3 q11EdgeS004G028082P01AtanP3 q11EdgeS004G028082P01AtanP4 q11EdgeS004G028082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e4887c6889c616a7 : q11EdgeS004G028082P01AtanP5 = N3.frac (1298131669173484469928577375880315859128909376495009647530520258366302624363511604975517875637695322265625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G028082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P01AtanP5_exact : (q11EdgeS004G028082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G028082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G028082P01AtanP5 = N3.frac (1298131669173484469928577375880315859128909376495009647530520258366302624363511604975517875637695322265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e4887c6889c616a7
  have hBridge2 : q11EdgeS004G028082P01AtanP4 = N3.frac (1232125642601731246319309726749863958788430110866093052186486524725819207906250390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_80b0c9a8a48c8083
  have hBridge3 : q11EdgeS004G028082P01AtanDown = N3.frac (32458756245) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32458756245 : Int) * (32458756245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1053570856972326500025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanDown) = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P01AtanDown ^ 2) = (q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanDown) := pow_two q11EdgeS004G028082P01AtanDown
  have hBridge10 : (q11EdgeS004G028082P01AtanDown ^ 2) = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1232125642601731246319309726749863958788430110866093052186486524725819207906250390625 : Int) * (1053570856972326500025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1298131669173484469928577375880315859128909376495009647530520258366302624363511604975517875637695322265625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P01AtanP4 * (q11EdgeS004G028082P01AtanDown ^ 2)) = N3.frac (1298131669173484469928577375880315859128909376495009647530520258366302624363511604975517875637695322265625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1298131669173484469928577375880315859128909376495009647530520258366302624363511604975517875637695322265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1298131669173484469928577375880315859128909376495009647530520258366302624363511604975517875637695322265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P01AtanP4 * (q11EdgeS004G028082P01AtanDown ^ 2)) = q11EdgeS004G028082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P01AtanDown ^ 2) 4 q11EdgeS004G028082P01AtanP4 q11EdgeS004G028082P01AtanP5 q11EdgeS004G028082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aee0e28e6e3a36d6 : q11EdgeS004G028082P01AtanP6 = N3.frac (1367673695154024667944422863947804134869926838738586993419786247194286264690377131967335759463223878377213898280849609619140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G028082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P01AtanP6_exact : (q11EdgeS004G028082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G028082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G028082P01AtanP6 = N3.frac (1367673695154024667944422863947804134869926838738586993419786247194286264690377131967335759463223878377213898280849609619140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_aee0e28e6e3a36d6
  have hBridge2 : q11EdgeS004G028082P01AtanP5 = N3.frac (1298131669173484469928577375880315859128909376495009647530520258366302624363511604975517875637695322265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e4887c6889c616a7
  have hBridge3 : q11EdgeS004G028082P01AtanDown = N3.frac (32458756245) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32458756245 : Int) * (32458756245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1053570856972326500025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanDown) = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P01AtanDown ^ 2) = (q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanDown) := pow_two q11EdgeS004G028082P01AtanDown
  have hBridge10 : (q11EdgeS004G028082P01AtanDown ^ 2) = N3.frac (1053570856972326500025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1298131669173484469928577375880315859128909376495009647530520258366302624363511604975517875637695322265625 : Int) * (1053570856972326500025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1367673695154024667944422863947804134869926838738586993419786247194286264690377131967335759463223878377213898280849609619140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P01AtanP5 * (q11EdgeS004G028082P01AtanDown ^ 2)) = N3.frac (1367673695154024667944422863947804134869926838738586993419786247194286264690377131967335759463223878377213898280849609619140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1367673695154024667944422863947804134869926838738586993419786247194286264690377131967335759463223878377213898280849609619140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1367673695154024667944422863947804134869926838738586993419786247194286264690377131967335759463223878377213898280849609619140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P01AtanP5 * (q11EdgeS004G028082P01AtanDown ^ 2)) = q11EdgeS004G028082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P01AtanDown ^ 2) 5 q11EdgeS004G028082P01AtanP5 q11EdgeS004G028082P01AtanP6 q11EdgeS004G028082P01AtanP5_exact hBridge19
def q11EdgeS004G028082P01AtanSeries : QI := ⟨((24734323524886101571554805065143581079814165871875399373805204208061988906144121285815073699277209346443118468356934133591291141290705327106437787375896095 : Rat) / (1001 * 2 ^ 507)), ((24734323525267562301979396135971699123148131984636122276332194950141687953225844999041122706693741684185435405555246072444986454014611373502615892062370273 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS004G028082P01AtanShifted : QI := ⟨((104519917660131276950656536679457665104671381907760740775615781314086166340636026964950662926225265227792105024697774075821260274563541070667810888040990375013719779667371 : Rat) / (477313995361328125 * 2 ^ 507)), ((20903983532062634320303655745795692081303292655263910538269652525763848950007072838901298818163055219851023598131449860130103278075149664555319598465931361063185628981777 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS004G028082P01AtanPositive : QI := ⟨((41925261743709112994076141964342650087016566323501081209472812553100672410085976348947567142394364895943998173781129063508756355875946514391902005208696851131597681923567 : Rat) / (95462799072265625 * 2 ^ 507)), ((209626308718727459622242410366871264368484066210711564994153935037294884018872424131600865951940582674619940285798418290574953657768748793514167025901740309509507644035669 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G028082P01AtanValue : QI := ⟨((576240326297 : Rat) / 549755813888), ((288120163149 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_dd545f0904f4a1bc : q11EdgeS004G028082P01AtanSeries.lo = N3.frac (24734323524886101571554805065143581079814165871875399373805204208061988906144121285815073699277209346443118468356934133591291141290705327106437787375896095) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb80d840e68c6240 : q11EdgeS004G028082P01AtanSeries.hi = N3.frac (24734323525267562301979396135971699123148131984636122276332194950141687953225844999041122706693741684185435405555246072444986454014611373502615892062370273) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P01AtanSeries_exact : atser q11EdgeS004G028082P01AtanRatio = q11EdgeS004G028082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G028082P01AtanRatio q11EdgeS004G028082P01AtanDown q11EdgeS004G028082P01AtanUp q11EdgeS004G028082P01AtanH0 q11EdgeS004G028082P01AtanP6 q11EdgeS004G028082P01AtanSeries
    q11EdgeS004G028082P01AtanDown_exact q11EdgeS004G028082P01AtanUp_exact q11EdgeS004G028082P01AtanH0_exact q11EdgeS004G028082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P01AtanDown = N3.frac (32458756245) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G028082P01AtanUp = N3.frac (64917512491) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G028082P01AtanH0 = N3.frac (193947929868235168505239408423166849686633826323353429173949177770063765124947238790725666722819598059082761264732264273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9bd6b83c7a3426f2
  have hBridge7 : q11EdgeS004G028082P01AtanP6 = N3.frac (1367673695154024667944422863947804134869926838738586993419786247194286264690377131967335759463223878377213898280849609619140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_aee0e28e6e3a36d6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (32458756245 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32458756245 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G028082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (32458756245 : Int) * (193947929868235168505239408423166849686633826323353429173949177770063765124947238790725666722819598059082761264732264273 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (6295308579815400302848066963375572584943002003201393508542088065256672410297594392393972982821109312508642456173472481224229134885 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanH0) = N3.frac (6295308579815400302848066963375572584943002003201393508542088065256672410297594392393972982821109312508642456173472481224229134885) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (32458756245 : Int) * (1367673695154024667944422863947804134869926838738586993419786247194286264690377131967335759463223878377213898280849609619140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (44392987093702924427525086948086572816746060039599218495140260757682653022336501723649948718488735910109512086524322030131092833251953125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanP6) = N3.frac (44392987093702924427525086948086572816746060039599218495140260757682653022336501723649948718488735910109512086524322030131092833251953125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (44392987093702924427525086948086572816746060039599218495140260757682653022336501723649948718488735910109512086524322030131092833251953125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (44392987093702924427525086948086572816746060039599218495140260757682653022336501723649948718488735910109512086524322030131092833251953125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanP6) / (13 : Rat)) = N3.frac (44392987093702924427525086948086572816746060039599218495140260757682653022336501723649948718488735910109512086524322030131092833251953125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((6295308579815400302848066963375572584943002003201393508542088065256672410297594392393972982821109312508642456173472481224229134885 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (44392987093702924427525086948086572816746060039599218495140260757682653022336501723649948718488735910109512086524322030131092833251953125 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (24734323524886101571554805065143581079814165871875399373805204208061988906144121285815073699277209346443118468356934133591291141290705327106437787375896095 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanH0) - ((q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanP6) / (13 : Rat))) = N3.frac (24734323524886101571554805065143581079814165871875399373805204208061988906144121285815073699277209346443118468356934133591291141290705327106437787375896095) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((6295308579815400302848066963375572584943002003201393508542088065256672410297594392393972982821109312508642456173472481224229134885 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (44392987093702924427525086948086572816746060039599218495140260757682653022336501723649948718488735910109512086524322030131092833251953125 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (24734323524886108408074817495393942918677555877207613152698450306341637157744277968943639139098474788535221115622264290456152466036297967294734108176677345 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanH0) + ((q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanP6) / (13 : Rat))) = N3.frac (24734323524886108408074817495393942918677555877207613152698450306341637157744277968943639139098474788535221115622264290456152466036297967294734108176677345) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((64917512491 : Int) * 549755813888 - (32458756245 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G028082P01AtanUp - q11EdgeS004G028082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((24734323524886108408074817495393942918677555877207613152698450306341637157744277968943639139098474788535221115622264290456152466036297967294734108176677345 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (24734323525267562301979396135971699123148131984636122276332194950141687953225844999041122706693741684185435405555246072444986454014611373502615892062370273 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanH0) + ((q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G028082P01AtanUp - q11EdgeS004G028082P01AtanDown)) = N3.frac (24734323525267562301979396135971699123148131984636122276332194950141687953225844999041122706693741684185435405555246072444986454014611373502615892062370273) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G028082P01AtanSeries.lo = N3.frac (24734323524886101571554805065143581079814165871875399373805204208061988906144121285815073699277209346443118468356934133591291141290705327106437787375896095) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd545f0904f4a1bc
  have hBridge52 : q11EdgeS004G028082P01AtanSeries.hi = N3.frac (24734323525267562301979396135971699123148131984636122276332194950141687953225844999041122706693741684185435405555246072444986454014611373502615892062370273) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb80d840e68c6240
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (24734323524886101571554805065143581079814165871875399373805204208061988906144121285815073699277209346443118468356934133591291141290705327106437787375896095 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (24734323524886101571554805065143581079814165871875399373805204208061988906144121285815073699277209346443118468356934133591291141290705327106437787375896095 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanH0) - ((q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanP6) / (13 : Rat))) = q11EdgeS004G028082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (24734323525267562301979396135971699123148131984636122276332194950141687953225844999041122706693741684185435405555246072444986454014611373502615892062370273 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (24734323525267562301979396135971699123148131984636122276332194950141687953225844999041122706693741684185435405555246072444986454014611373502615892062370273 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanH0) + ((q11EdgeS004G028082P01AtanDown * q11EdgeS004G028082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G028082P01AtanUp - q11EdgeS004G028082P01AtanDown)) = q11EdgeS004G028082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_02de15ef1644a4de : q11EdgeS004G028082P01AtanShifted.lo = N3.frac (104519917660131276950656536679457665104671381907760740775615781314086166340636026964950662926225265227792105024697774075821260274563541070667810888040990375013719779667371) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_935b755408e53cf2 : q11EdgeS004G028082P01AtanShifted.hi = N3.frac (20903983532062634320303655745795692081303292655263910538269652525763848950007072838901298818163055219851023598131449860130103278075149664555319598465931361063185628981777) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P01AtanShifted_exact : atanS q11EdgeS004G028082P01AtanReduced = q11EdgeS004G028082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G028082P01AtanReduced q11EdgeS004G028082P01AtanRatio q11EdgeS004G028082P01AtanIndex q11EdgeS004G028082P01AtanSeries q11EdgeS004G028082P01AtanShifted
    q11EdgeS004G028082P01AtanIndex_exact q11EdgeS004G028082P01AtanRatio_exact q11EdgeS004G028082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G028082P01AtanSeries.lo = N3.frac (24734323524886101571554805065143581079814165871875399373805204208061988906144121285815073699277209346443118468356934133591291141290705327106437787375896095) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd545f0904f4a1bc
  have hBridge9 : q11EdgeS004G028082P01AtanSeries.hi = N3.frac (24734323525267562301979396135971699123148131984636122276332194950141687953225844999041122706693741684185435405555246072444986454014611373502615892062370273) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb80d840e68c6240
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (24734323524886101571554805065143581079814165871875399373805204208061988906144121285815073699277209346443118468356934133591291141290705327106437787375896095 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (104519917660131276950656536679457665104671381907760740775615781314086166340636026964950662926225265227792105024697774075821260274563541070667810888040990375013719779667371 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G028082P01AtanSeries.lo) = N3.frac (104519917660131276950656536679457665104671381907760740775615781314086166340636026964950662926225265227792105024697774075821260274563541070667810888040990375013719779667371) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (24734323525267562301979396135971699123148131984636122276332194950141687953225844999041122706693741684185435405555246072444986454014611373502615892062370273 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (20903983532062634320303655745795692081303292655263910538269652525763848950007072838901298818163055219851023598131449860130103278075149664555319598465931361063185628981777 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G028082P01AtanSeries.hi) = N3.frac (20903983532062634320303655745795692081303292655263910538269652525763848950007072838901298818163055219851023598131449860130103278075149664555319598465931361063185628981777) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G028082P01AtanShifted.lo = N3.frac (104519917660131276950656536679457665104671381907760740775615781314086166340636026964950662926225265227792105024697774075821260274563541070667810888040990375013719779667371) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_02de15ef1644a4de
  have hBridge21 : q11EdgeS004G028082P01AtanShifted.hi = N3.frac (20903983532062634320303655745795692081303292655263910538269652525763848950007072838901298818163055219851023598131449860130103278075149664555319598465931361063185628981777) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_935b755408e53cf2
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (104519917660131276950656536679457665104671381907760740775615781314086166340636026964950662926225265227792105024697774075821260274563541070667810888040990375013719779667371 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (104519917660131276950656536679457665104671381907760740775615781314086166340636026964950662926225265227792105024697774075821260274563541070667810888040990375013719779667371 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G028082P01AtanSeries.lo) = q11EdgeS004G028082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (20903983532062634320303655745795692081303292655263910538269652525763848950007072838901298818163055219851023598131449860130103278075149664555319598465931361063185628981777 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (20903983532062634320303655745795692081303292655263910538269652525763848950007072838901298818163055219851023598131449860130103278075149664555319598465931361063185628981777 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G028082P01AtanSeries.hi) = q11EdgeS004G028082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G028082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d522a00d657e29ec : q11EdgeS004G028082P01AtanPositive.lo = N3.frac (41925261743709112994076141964342650087016566323501081209472812553100672410085976348947567142394364895943998173781129063508756355875946514391902005208696851131597681923567) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9ba199fb3fc10abe : q11EdgeS004G028082P01AtanPositive.hi = N3.frac (209626308718727459622242410366871264368484066210711564994153935037294884018872424131600865951940582674619940285798418290574953657768748793514167025901740309509507644035669) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P01AtanPositive_exact : atanP q11EdgeS004G028082P01AtanMagnitude = q11EdgeS004G028082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G028082P01AtanMagnitude q11EdgeS004G028082P01AtanReduced q11EdgeS004G028082P01AtanShifted q11EdgeS004G028082P01AtanPositive
    q11EdgeS004G028082P01AtanReduced_exact q11EdgeS004G028082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P01AtanMagnitude = N3.frac (4775360254258076852423) (2750835174575000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2750835174575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2750835174574999999999 rfl
  have hInt7 : (1 : Int) * 2750835174575000000000 < (4775360254258076852423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2024525079683076852422 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G028082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G028082P01AtanShifted.lo = N3.frac (104519917660131276950656536679457665104671381907760740775615781314086166340636026964950662926225265227792105024697774075821260274563541070667810888040990375013719779667371) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_02de15ef1644a4de
  have hBridge24 : q11EdgeS004G028082P01AtanShifted.hi = N3.frac (20903983532062634320303655745795692081303292655263910538269652525763848950007072838901298818163055219851023598131449860130103278075149664555319598465931361063185628981777) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_935b755408e53cf2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) - (20903983532062634320303655745795692081303292655263910538269652525763848950007072838901298818163055219851023598131449860130103278075149664555319598465931361063185628981777 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (41925261743709112994076141964342650087016566323501081209472812553100672410085976348947567142394364895943998173781129063508756355875946514391902005208696851131597681923567 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G028082P01AtanShifted.hi) = N3.frac (41925261743709112994076141964342650087016566323501081209472812553100672410085976348947567142394364895943998173781129063508756355875946514391902005208696851131597681923567) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (104519917660131276950656536679457665104671381907760740775615781314086166340636026964950662926225265227792105024697774075821260274563541070667810888040990375013719779667371 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (209626308718727459622242410366871264368484066210711564994153935037294884018872424131600865951940582674619940285798418290574953657768748793514167025901740309509507644035669 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G028082P01AtanShifted.lo) = N3.frac (209626308718727459622242410366871264368484066210711564994153935037294884018872424131600865951940582674619940285798418290574953657768748793514167025901740309509507644035669) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G028082P01AtanPositive.lo = N3.frac (41925261743709112994076141964342650087016566323501081209472812553100672410085976348947567142394364895943998173781129063508756355875946514391902005208696851131597681923567) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d522a00d657e29ec
  have hBridge46 : q11EdgeS004G028082P01AtanPositive.hi = N3.frac (209626308718727459622242410366871264368484066210711564994153935037294884018872424131600865951940582674619940285798418290574953657768748793514167025901740309509507644035669) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9ba199fb3fc10abe
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (41925261743709112994076141964342650087016566323501081209472812553100672410085976348947567142394364895943998173781129063508756355875946514391902005208696851131597681923567 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (41925261743709112994076141964342650087016566323501081209472812553100672410085976348947567142394364895943998173781129063508756355875946514391902005208696851131597681923567 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G028082P01AtanShifted.hi) = q11EdgeS004G028082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (209626308718727459622242410366871264368484066210711564994153935037294884018872424131600865951940582674619940285798418290574953657768748793514167025901740309509507644035669 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (209626308718727459622242410366871264368484066210711564994153935037294884018872424131600865951940582674619940285798418290574953657768748793514167025901740309509507644035669 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G028082P01AtanShifted.lo) = q11EdgeS004G028082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G028082P01AtanValue_exact : atanI q11EdgeS004G028082P01AtanArgument = q11EdgeS004G028082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G028082P01AtanArgument q11EdgeS004G028082P01AtanMagnitude q11EdgeS004G028082P01AtanPositive q11EdgeS004G028082P01AtanValue
    q11EdgeS004G028082P01AtanMagnitude_exact q11EdgeS004G028082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P01AtanArgument = N3.frac (4775360254258076852423) (2750835174575000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2750835174575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2750835174574999999999 rfl
  have hInt7 : (0 : Int) * 2750835174575000000000 ≤ (4775360254258076852423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4775360254258076852423 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G028082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082P01AtanPositive.lo = N3.frac (41925261743709112994076141964342650087016566323501081209472812553100672410085976348947567142394364895943998173781129063508756355875946514391902005208696851131597681923567) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d522a00d657e29ec
  have hBridge10 : q11EdgeS004G028082P01AtanPositive.hi = N3.frac (209626308718727459622242410366871264368484066210711564994153935037294884018872424131600865951940582674619940285798418290574953657768748793514167025901740309509507644035669) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9ba199fb3fc10abe
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1152480652594 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (41925261743709112994076141964342650087016566323501081209472812553100672410085976348947567142394364895943998173781129063508756355875946514391902005208696851131597681923567 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4617741126127492587169672444760239522567062962256963683558032542880334228324454180550956378915566770221975087705430716176746808530342647587391324465314839329442986196992 rfl
  have hInt13 : (41925261743709112994076141964342650087016566323501081209472812553100672410085976348947567142394364895943998173781129063508756355875946514391902005208696851131597681923567 : Int) * 1099511627776 < ((1152480652594 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35380598699361252675076456541133641719728575320080778678170173749407628786825438756926501658416343157854655415366928061658049014253242294385043442587485160670557013803007 rfl
  have hBridge14 : (rdn q11EdgeS004G028082P01AtanPositive.lo) = N3.frac (1152480652594) 1099511627776 := root129_rdn_cert (1152480652594 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1152480652596 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (209626308718727459622242410366871264368484066210711564994153935037294884018872424131600865951940582674619940285798418290574953657768748793514167025901740309509507644035669 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23092291255400931862772212339611695105502137733114337997772538491685339373519503719328709967701129038561566551088100488052497249563763795578497829952801841973199995142143 rfl
  have hInt17 : (209626308718727459622242410366871264368484066210711564994153935037294884018872424131600865951940582674619940285798418290574953657768748793514167025901740309509507644035669 : Int) * 1099511627776 ≤ (1152480652596 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 176899407872042794448458432589857711105976053678574373810868492969754475702229960968058580218958420601821585964273693401121481864354160914283676005311198158026800004857856 rfl
  have hBridge18 : (rup q11EdgeS004G028082P01AtanPositive.hi) = N3.frac (1152480652596) 1099511627776 := root129_rup_cert (1152480652596 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G028082P01AtanValue.lo = N3.frac (576240326297) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G028082P01AtanValue.hi = N3.frac (288120163149) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1152480652594 : Int) * 549755813888 = (576240326297 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G028082P01AtanPositive.lo) = q11EdgeS004G028082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1152480652596 : Int) * 274877906944 = (288120163149 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G028082P01AtanPositive.hi) = q11EdgeS004G028082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G028082P01 : EV := ⟨⟨((159135859047 : Rat) / 549755813888), ((79567929525 : Rat) / 274877906944)⟩, ⟨((1281437180229 : Rat) / 2199023255552), ((1281437180233 : Rat) / 2199023255552)⟩, ⟨((576240326297 : Rat) / 549755813888), ((288120163149 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G028082P01AtU_exact : edge q11EdgeS004G028082P01U q11EdgeS004G028082Y = q11EdgeS004G028082P01 := by
  refine q11Edge082_exact q11EdgeS004G028082P01U q11EdgeS004G028082Y q11EdgeS004G028082P01LogArgument q11EdgeS004G028082P01AtanArgument q11EdgeS004G028082P01LogValue q11EdgeS004G028082P01AtanValue q11EdgeS004G028082P01
    q11EdgeS004G028082P01LogArgument_exact q11EdgeS004G028082P01AtanArgument_exact q11EdgeS004G028082P01LogValue_exact q11EdgeS004G028082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P01U = N3.frac (4775360254258076852423) (3077189157924453822500) := rfl
  have hBridge5 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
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
  have hInt17 : 0 < (3077189157924453822500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3077189157924453822499 rfl
  have hInt18 : (0 : Int) * 3077189157924453822500 ≤ (4775360254258076852423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4775360254258076852423 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G028082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1230875663169781529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1230875663169781528 rfl
  have hInt22 : (0 : Int) * 1230875663169781529 ≤ (1100334069830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1100334069830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G028082P01LogValue.lo = N3.frac (1281437180229) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G028082P01LogValue.hi = N3.frac (1281437180233) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1281437180229 : Int) * (2199023255552 : Int) = (1281437180229 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P01LogValue.lo) = N3.frac (1281437180229) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1281437180233 : Int) * (2199023255552 : Int) = (1281437180233 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P01LogValue.hi) = N3.frac (1281437180233) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G028082P01AtanValue.lo = N3.frac (576240326297) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G028082P01AtanValue.hi = N3.frac (288120163149) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1281437180229 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-917586075323 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P01LogValue.lo) - (1 : Rat)) = N3.frac (-917586075323) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3077189157924453822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6766810520008349904025440747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4775360254258076852423 : Int) * (-917586075323 : Int) * (6766810520008349904025440747520000 : Int) = (-4381804073958112138188533633057629 : Int) * 3077189157924453822500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P01LogValue.lo) - (1 : Rat))) = N3.frac (-4381804073958112138188533633057629) (6766810520008349904025440747520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5286570718756523362519875584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1100334069830000000 : Int) * (576240326297 : Int) * (5286570718756523362519875584 : Int) = (4953569245582384244683671875 : Int) * 1230875663169781529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G028082Y * q11EdgeS004G028082P01AtanValue.lo) = N3.frac (4953569245582384244683671875) (5286570718756523362519875584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6766810520008349904025440747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5286570718756523362519875584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6766810520008349904025440747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4381804073958112138188533633057629 : Int) * 5286570718756523362519875584 + (4953569245582384244683671875 : Int) * 6766810520008349904025440747520000) * (6766810520008349904025440747520000 : Int) = (1958764560387339695006566366942371 : Int) * 6766810520008349904025440747520000 * 5286570718756523362519875584 := rfl
  have hBridge57 : ((q11EdgeS004G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P01AtanValue.lo)) = N3.frac (1958764560387339695006566366942371) (6766810520008349904025440747520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1281437180233 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-917586075319 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P01LogValue.hi) - (1 : Rat)) = N3.frac (-917586075319) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3077189157924453822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6766810520008349904025440747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4775360254258076852423 : Int) * (-917586075319 : Int) * (6766810520008349904025440747520000 : Int) = (-4381804073939010697171501325647937 : Int) * 3077189157924453822500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P01LogValue.hi) - (1 : Rat))) = N3.frac (-4381804073939010697171501325647937) (6766810520008349904025440747520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2643285359378261681259937792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1100334069830000000 : Int) * (288120163149 : Int) * (2643285359378261681259937792 : Int) = (2476784622795490302302109375 : Int) * 1230875663169781529 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G028082Y * q11EdgeS004G028082P01AtanValue.hi) = N3.frac (2476784622795490302302109375) (2643285359378261681259937792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6766810520008349904025440747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2643285359378261681259937792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6766810520008349904025440747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4381804073939010697171501325647937 : Int) * 2643285359378261681259937792 + (2476784622795490302302109375 : Int) * 6766810520008349904025440747520000) * (6766810520008349904025440747520000 : Int) = (1958764560417444476721898674352063 : Int) * 6766810520008349904025440747520000 * 2643285359378261681259937792 := rfl
  have hBridge77 : ((q11EdgeS004G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P01AtanValue.hi)) = N3.frac (1958764560417444476721898674352063) (6766810520008349904025440747520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6766810520008349904025440747520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (318271718094 : Int) * 6766810520008349904025440747520000 ≤ (1958764560387339695006566366942371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1813829938832131726594784568016896 rfl
  have hInt80 : (1958764560387339695006566366942371 : Int) * 1099511627776 < ((318271718094 : Int)+1) * 6766810520008349904025440747520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4952980581176218177430656179503103 rfl
  have hBridge81 : (rdn ((q11EdgeS004G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P01AtanValue.lo))) = N3.frac (318271718094) 1099511627776 := root129_rdn_cert (318271718094 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6766810520008349904025440747520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((318271718100 : Int)-1) * 6766810520008349904025440747520000 < (1958764560417444476721898674352063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1080334886456568983260057869221887 rfl
  have hInt84 : (1958764560417444476721898674352063 : Int) * 1099511627776 ≤ (318271718100 : Int) * 6766810520008349904025440747520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5686475633551780920765382878298112 rfl
  have hBridge85 : (rup ((q11EdgeS004G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P01AtanValue.hi))) = N3.frac (318271718100) 1099511627776 := root129_rup_cert (318271718100 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G028082P01.g.lo = N3.frac (159135859047) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (318271718094 : Int) * 549755813888 = (159135859047 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P01AtanValue.lo))) = q11EdgeS004G028082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G028082P01.g.hi = N3.frac (79567929525) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (318271718100 : Int) * 274877906944 = (79567929525 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P01AtanValue.hi))) = q11EdgeS004G028082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G028082P01.l.lo = N3.frac (1281437180229) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1281437180229 : Int) * 2199023255552 = (1281437180229 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P01LogValue.lo) = q11EdgeS004G028082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G028082P01.l.hi = N3.frac (1281437180233) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1281437180233 : Int) * 2199023255552 = (1281437180233 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P01LogValue.hi) = q11EdgeS004G028082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G028082P01.a.lo = N3.frac (576240326297) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (576240326297 : Int) * 549755813888 = (576240326297 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G028082P01AtanValue.lo = q11EdgeS004G028082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G028082P01.a.hi = N3.frac (288120163149) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (288120163149 : Int) * 274877906944 = (288120163149 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G028082P01AtanValue.hi = q11EdgeS004G028082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G028082P01_exact : edge (q11EdgeS004G028082X - pinnedEdge 1) q11EdgeS004G028082Y = q11EdgeS004G028082P01 := by
  rw [q11EdgeS004G028082P01U_exact]
  exact q11EdgeS004G028082P01AtU_exact

end Li2Lean.P0.Q11Data
end
