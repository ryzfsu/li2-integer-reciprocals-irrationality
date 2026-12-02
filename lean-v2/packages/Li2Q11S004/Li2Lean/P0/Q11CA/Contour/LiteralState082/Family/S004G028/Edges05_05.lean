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
def q11EdgeS004G028082P05U : Rat := ((3236765675295849941173 : Rat) / 3077189157924453822500)
def q11EdgeS004G028082P05LogArgument : Rat := ((18043746194452470220597223461242067560615929 : Rat) / 9469093113647809207343020134934861506250000)
def q11EdgeS004G028082P05AtanArgument : Rat := ((3236765675295849941173 : Rat) / 2750835174575000000000)
theorem q11EdgeS004G028082P05U_exact : q11EdgeS004G028082X - pinnedEdge 5 = q11EdgeS004G028082P05U := by
  have hBridge1 : q11EdgeS004G028082X = N3.frac (11858612376959494071721) (6154378315848907645000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3077189157924453822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11858612376959494071721 : Int) * 32 - (28 : Int) * 6154378315848907645000) * (3077189157924453822500 : Int) = (3236765675295849941173 : Int) * 6154378315848907645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G028082X - pinnedEdge 5) = N3.frac (3236765675295849941173) (3077189157924453822500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G028082P05U = N3.frac (3236765675295849941173) (3077189157924453822500) := rfl
  have hInt9 : (3077189157924453822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3077189157924453822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3236765675295849941173 : Int) * 3077189157924453822500 = (3236765675295849941173 : Int) * 3077189157924453822500 := rfl
  have hBridge12 : (q11EdgeS004G028082X - pinnedEdge 5) = q11EdgeS004G028082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G028082P05LogArgument_exact : q11EdgeS004G028082P05U ^ 2 + q11EdgeS004G028082Y ^ 2 = q11EdgeS004G028082P05LogArgument := by
  have hBridge1 : q11EdgeS004G028082P05U = N3.frac (3236765675295849941173) (3077189157924453822500) := rfl
  have hInt2 : (3077189157924453822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3077189157924453822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (9469093113647809207343020134934861506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3236765675295849941173 : Int) * (3236765675295849941173 : Int) * (9469093113647809207343020134934861506250000 : Int) = (10476652036773399494166598461242067560615929 : Int) * 3077189157924453822500 * 3077189157924453822500 := rfl
  have hBridge6 : (q11EdgeS004G028082P05U * q11EdgeS004G028082P05U) = N3.frac (10476652036773399494166598461242067560615929) (9469093113647809207343020134934861506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P05U ^ 2) = (q11EdgeS004G028082P05U * q11EdgeS004G028082P05U) := pow_two q11EdgeS004G028082P05U
  have hBridge8 : (q11EdgeS004G028082P05U ^ 2) = N3.frac (10476652036773399494166598461242067560615929) (9469093113647809207343020134934861506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((10476652036773399494166598461242067560615929 : Int) * 1515054898183649473174883221589577841 + (1210735065228651316228900000000000000 : Int) * 9469093113647809207343020134934861506250000) * (9469093113647809207343020134934861506250000 : Int) = (18043746194452470220597223461242067560615929 : Int) * 9469093113647809207343020134934861506250000 * 1515054898183649473174883221589577841 := rfl
  have hBridge21 : ((q11EdgeS004G028082P05U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = N3.frac (18043746194452470220597223461242067560615929) (9469093113647809207343020134934861506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G028082P05LogArgument = N3.frac (18043746194452470220597223461242067560615929) (9469093113647809207343020134934861506250000) := rfl
  have hInt23 : (9469093113647809207343020134934861506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9469093113647809207343020134934861506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18043746194452470220597223461242067560615929 : Int) * 9469093113647809207343020134934861506250000 = (18043746194452470220597223461242067560615929 : Int) * 9469093113647809207343020134934861506250000 := rfl
  have hBridge26 : ((q11EdgeS004G028082P05U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = q11EdgeS004G028082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G028082P05AtanArgument_exact : q11EdgeS004G028082P05U / q11EdgeS004G028082Y = q11EdgeS004G028082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G028082P05U = N3.frac (3236765675295849941173) (3077189157924453822500) := rfl
  have hBridge2 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
  have hInt3 : (3077189157924453822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2750835174575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100334069830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3236765675295849941173 : Int) * 1230875663169781529 * (2750835174575000000000 : Int) = (3236765675295849941173 : Int) * 3077189157924453822500 * (1100334069830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G028082P05U / q11EdgeS004G028082Y) = N3.frac (3236765675295849941173) (2750835174575000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G028082P05AtanArgument = N3.frac (3236765675295849941173) (2750835174575000000000) := rfl
  have hInt10 : (2750835174575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2750835174575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3236765675295849941173 : Int) * 2750835174575000000000 = (3236765675295849941173 : Int) * 2750835174575000000000 := rfl
  have hBridge13 : (q11EdgeS004G028082P05U / q11EdgeS004G028082Y) = q11EdgeS004G028082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G028082P05LogK : Int := 1
def q11EdgeS004G028082P05LogDown : Rat := ((1047582303359 : Rat) / 1099511627776)
def q11EdgeS004G028082P05LogUp : Rat := ((8184236745 : Rat) / 8589934592)
def q11EdgeS004G028082P05LogY : Rat := ((-51929324417 : Rat) / 2147093931135)
theorem q11EdgeS004G028082P05LogK_exact : logRed q11EdgeS004G028082P05LogArgument = q11EdgeS004G028082P05LogK := by
  have hBridge1 : q11EdgeS004G028082P05LogArgument = N3.frac (18043746194452470220597223461242067560615929) (9469093113647809207343020134934861506250000) := rfl
  have hInt2 : (9469093113647809207343020134934861506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2322051004481031283946525266748622014452169 : Int) * 18043746194452470220597223461242067560615929 + (-4424763646588374346949349622067362614137784 : Int) * 9469093113647809207343020134934861506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G028082P05LogArgument.num = (18043746194452470220597223461242067560615929 : Int) ∧ q11EdgeS004G028082P05LogArgument.den = (9469093113647809207343020134934861506250000 : Nat) := N3.canonical hInt2 (2322051004481031283946525266748622014452169) (-4424763646588374346949349622067362614137784) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 18043746194452470220597223461242067560615929 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (18043746194452470220597223461242067560615929 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 18043746194452470220597223461242067560615929 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 9469093113647809207343020134934861506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (9469093113647809207343020134934861506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 9469093113647809207343020134934861506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (9469093113647809207343020134934861506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (18938186227295618414686040269869723012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18043746194452470220597223461242067560615929 : Int) * 1 * (18938186227295618414686040269869723012500000 : Int) = (18043746194452470220597223461242067560615929 : Int) * 9469093113647809207343020134934861506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G028082P05LogArgument / pow2z (1 : Int)) = N3.frac (18043746194452470220597223461242067560615929) (18938186227295618414686040269869723012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (18938186227295618414686040269869723012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18938186227295618414686040269869723012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (18043746194452470220597223461242067560615929 : Int) * 3 ≤ (4 : Int) * 18938186227295618414686040269869723012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21621506325825062996952490695752689368152213 rfl
  have hBridge42 : (q11EdgeS004G028082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (18938186227295618414686040269869723012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18938186227295618414686040269869723012499999 rfl
  have hInt45 : (2 : Int) * 18938186227295618414686040269869723012500000 ≤ (18043746194452470220597223461242067560615929 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16254866128766173832419589843986756656847787 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G028082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G028082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G028082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 18043746194452470220597223461242067560615929 : Int) - (Nat.log2 9469093113647809207343020134934861506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G028082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G028082P05LogDown_exact : rdn (q11EdgeS004G028082P05LogArgument / pow2z q11EdgeS004G028082P05LogK) = q11EdgeS004G028082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G028082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G028082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P05LogArgument = N3.frac (18043746194452470220597223461242067560615929) (9469093113647809207343020134934861506250000) := rfl
  have hInt10 : (9469093113647809207343020134934861506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18938186227295618414686040269869723012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18043746194452470220597223461242067560615929 : Int) * 1 * (18938186227295618414686040269869723012500000 : Int) = (18043746194452470220597223461242067560615929 : Int) * 9469093113647809207343020134934861506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P05LogArgument / pow2z q11EdgeS004G028082P05LogK) = N3.frac (18043746194452470220597223461242067560615929) (18938186227295618414686040269869723012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (18938186227295618414686040269869723012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1047582303359 : Int) * 18938186227295618414686040269869723012500000 ≤ (18043746194452470220597223461242067560615929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7406697047880872003128150050507294956943904 rfl
  have hInt18 : (18043746194452470220597223461242067560615929 : Int) * 1099511627776 < ((1047582303359 : Int)+1) * 18938186227295618414686040269869723012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11531489179414746411557890219362428055556095 rfl
  have hBridge19 : (rdn (q11EdgeS004G028082P05LogArgument / pow2z q11EdgeS004G028082P05LogK)) = N3.frac (1047582303359) 1099511627776 := root129_rdn_cert (1047582303359 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082P05LogDown = N3.frac (1047582303359) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047582303359 : Int) * 1099511627776 = (1047582303359 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G028082P05LogArgument / pow2z q11EdgeS004G028082P05LogK)) = q11EdgeS004G028082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082P05LogUp_exact : rup (q11EdgeS004G028082P05LogArgument / pow2z q11EdgeS004G028082P05LogK) = q11EdgeS004G028082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G028082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G028082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P05LogArgument = N3.frac (18043746194452470220597223461242067560615929) (9469093113647809207343020134934861506250000) := rfl
  have hInt10 : (9469093113647809207343020134934861506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18938186227295618414686040269869723012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18043746194452470220597223461242067560615929 : Int) * 1 * (18938186227295618414686040269869723012500000 : Int) = (18043746194452470220597223461242067560615929 : Int) * 9469093113647809207343020134934861506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P05LogArgument / pow2z q11EdgeS004G028082P05LogK) = N3.frac (18043746194452470220597223461242067560615929) (18938186227295618414686040269869723012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (18938186227295618414686040269869723012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1047582303360 : Int)-1) * 18938186227295618414686040269869723012500000 < (18043746194452470220597223461242067560615929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7406697047880872003128150050507294956943903 rfl
  have hInt18 : (18043746194452470220597223461242067560615929 : Int) * 1099511627776 ≤ (1047582303360 : Int) * 18938186227295618414686040269869723012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11531489179414746411557890219362428055556096 rfl
  have hBridge19 : (rup (q11EdgeS004G028082P05LogArgument / pow2z q11EdgeS004G028082P05LogK)) = N3.frac (1047582303360) 1099511627776 := root129_rup_cert (1047582303360 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082P05LogUp = N3.frac (8184236745) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047582303360 : Int) * 8589934592 = (8184236745 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G028082P05LogArgument / pow2z q11EdgeS004G028082P05LogK)) = q11EdgeS004G028082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082P05LogY_exact : logCoordinate q11EdgeS004G028082P05LogDown = q11EdgeS004G028082P05LogY := by
  have hBridge1 : q11EdgeS004G028082P05LogDown = N3.frac (1047582303359) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1047582303359 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-51929324417 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G028082P05LogDown - (1 : Rat)) = N3.frac (-51929324417) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1047582303359 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2147093931135 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G028082P05LogDown + (1 : Rat)) = N3.frac (2147093931135) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-51929324417 : Int) * 1099511627776 * (2147093931135 : Int) = (-51929324417 : Int) * 1099511627776 * (2147093931135 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G028082P05LogDown - (1 : Rat)) / (q11EdgeS004G028082P05LogDown + (1 : Rat))) = N3.frac (-51929324417) (2147093931135) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G028082P05LogDown = ((q11EdgeS004G028082P05LogDown - (1 : Rat)) / (q11EdgeS004G028082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G028082P05LogDown = N3.frac (-51929324417) (2147093931135) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G028082P05LogY = N3.frac (-51929324417) (2147093931135) := rfl
  have hInt23 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-51929324417 : Int) * 2147093931135 = (-51929324417 : Int) * 2147093931135 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G028082P05LogDown = q11EdgeS004G028082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G028082P05LogH0 : Rat := ((17817360290033301055980621265041146150287040284650772745275526435962406153098525217837618999799889433469446093372584962827452 : Rat) / 17813885623557375179076764932275482715184166219879239513391821504313620532202786781889335662528349802665488461104628876953125)
def q11EdgeS004G028082P05LogH1 : Rat := ((1288509957019473641897807452695138309592399769765271786446074924465764647026572728494255738450881943 : Rat) / 3864173081221878572295552987289963518975626078328250855151551109905887526830364220949607014176953125)
def q11EdgeS004G028082P05LogH2 : Rat := ((167712712004663456242487035135779262282747473785844601858552439685248070112 : Rat) / 838213173542199281020499891980365191254183343362466304923914787335604953125)
def q11EdgeS004G028082P05LogH3 : Rat := ((25986751410738285343392919299225417209743583768383 : Rat) / 181824496349298523856846748374621266576419626233125)
def q11EdgeS004G028082P05LogH4 : Rat := ((626350688060418316515796 : Rat) / 5634459537809358816252275)
def q11EdgeS004G028082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082P05LogP1 : Rat := ((2696654734406032389889 : Rat) / 4610012349116748122388225)
def q11EdgeS004G028082P05LogP2 : Rat := ((7271946756594469088867873470690972909432321 : Rat) / 21252213859008918372878191368462225963477618650625)
def q11EdgeS004G028082P05LogP3 : Rat := ((19609929649519066707437832150203981337944338403852974845930202369 : Rat) / 97972968336101214664733753608094632743995455717690866809288741376888890625)
def q11EdgeS004G028082P05LogP4 : Rat := ((52881209630744818661023409893238762700455816146736423938833987874417106479170479447041 : Rat) / 451656593909050742216363336176748982737410840324081268783947532326662178460691921929174845812890625)
def q11EdgeS004G028082P05LogP5 : Rat := ((142602364311865891114812841505464004122014581731689842724596985161295722530307170740474591110234012439368449 : Rat) / 2082142475480732163788193303772459018657889558167703319747096019984708893374351701779272999516300626285576573375865712890625)
def q11EdgeS004G028082P05LogP6 : Rat := ((384549340859086986433257337259911302107636657689316259980824665285310516864708462814300734293155737503006205882898092057293212161 : Rat) / 9598702524586691211182208040640919580384373720538600585920356506371554386221591209448331214292908784615035270591326266260015223631142126543212890625)
theorem q11EdgeS004G028082P05LogH6_exact : hsum (q11EdgeS004G028082P05LogY ^ 2) 6 0 = q11EdgeS004G028082P05LogH6 := by
  have hBridge1 : q11EdgeS004G028082P05LogY = N3.frac (-51929324417) (2147093931135) := rfl
  have hInt2 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51929324417 : Int) * (-51929324417 : Int) * (4610012349116748122388225 : Int) = (2696654734406032389889 : Int) * 2147093931135 * 2147093931135 := rfl
  have hBridge6 : (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogY) = N3.frac (2696654734406032389889) (4610012349116748122388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P05LogY ^ 2) = (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogY) := pow_two q11EdgeS004G028082P05LogY
  have hBridge8 : (q11EdgeS004G028082P05LogY ^ 2) = N3.frac (2696654734406032389889) (4610012349116748122388225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G028082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G028082P05LogH5_exact : hsum (q11EdgeS004G028082P05LogY ^ 2) 5 1 = q11EdgeS004G028082P05LogH5 := by
  have hBridge1 : q11EdgeS004G028082P05LogY = N3.frac (-51929324417) (2147093931135) := rfl
  have hInt2 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51929324417 : Int) * (-51929324417 : Int) * (4610012349116748122388225 : Int) = (2696654734406032389889 : Int) * 2147093931135 * 2147093931135 := rfl
  have hBridge6 : (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogY) = N3.frac (2696654734406032389889) (4610012349116748122388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P05LogY ^ 2) = (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogY) := pow_two q11EdgeS004G028082P05LogY
  have hBridge8 : (q11EdgeS004G028082P05LogY ^ 2) = N3.frac (2696654734406032389889) (4610012349116748122388225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2696654734406032389889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4610012349116748122388225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G028082P05LogY ^ 2) * q11EdgeS004G028082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082P05LogY ^ 2) * q11EdgeS004G028082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082P05LogY ^ 2) * q11EdgeS004G028082P05LogH6)) = q11EdgeS004G028082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P05LogY ^ 2) 5 0 q11EdgeS004G028082P05LogH6 q11EdgeS004G028082P05LogH5 q11EdgeS004G028082P05LogH6_exact hBridge32
theorem q11EdgeS004G028082P05LogH4_exact : hsum (q11EdgeS004G028082P05LogY ^ 2) 4 2 = q11EdgeS004G028082P05LogH4 := by
  have hBridge1 : q11EdgeS004G028082P05LogY = N3.frac (-51929324417) (2147093931135) := rfl
  have hInt2 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51929324417 : Int) * (-51929324417 : Int) * (4610012349116748122388225 : Int) = (2696654734406032389889 : Int) * 2147093931135 * 2147093931135 := rfl
  have hBridge6 : (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogY) = N3.frac (2696654734406032389889) (4610012349116748122388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P05LogY ^ 2) = (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogY) := pow_two q11EdgeS004G028082P05LogY
  have hBridge8 : (q11EdgeS004G028082P05LogY ^ 2) = N3.frac (2696654734406032389889) (4610012349116748122388225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P05LogH4 = N3.frac (626350688060418316515796) (5634459537809358816252275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50710135840284229346270475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2696654734406032389889 : Int) * (1 : Int) * (50710135840284229346270475 : Int) = (2696654734406032389889 : Int) * 4610012349116748122388225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G028082P05LogY ^ 2) * q11EdgeS004G028082P05LogH5) = N3.frac (2696654734406032389889) (50710135840284229346270475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50710135840284229346270475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5634459537809358816252275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50710135840284229346270475 + (2696654734406032389889 : Int) * 9) * (5634459537809358816252275 : Int) = (626350688060418316515796 : Int) * 9 * 50710135840284229346270475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082P05LogY ^ 2) * q11EdgeS004G028082P05LogH5)) = N3.frac (626350688060418316515796) (5634459537809358816252275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5634459537809358816252275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5634459537809358816252275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (626350688060418316515796 : Int) * 5634459537809358816252275 = (626350688060418316515796 : Int) * 5634459537809358816252275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082P05LogY ^ 2) * q11EdgeS004G028082P05LogH5)) = q11EdgeS004G028082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P05LogY ^ 2) 4 1 q11EdgeS004G028082P05LogH5 q11EdgeS004G028082P05LogH4 q11EdgeS004G028082P05LogH5_exact hBridge32
theorem q11EdgeS004G028082P05LogH3_exact : hsum (q11EdgeS004G028082P05LogY ^ 2) 3 3 = q11EdgeS004G028082P05LogH3 := by
  have hBridge1 : q11EdgeS004G028082P05LogY = N3.frac (-51929324417) (2147093931135) := rfl
  have hInt2 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51929324417 : Int) * (-51929324417 : Int) * (4610012349116748122388225 : Int) = (2696654734406032389889 : Int) * 2147093931135 * 2147093931135 := rfl
  have hBridge6 : (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogY) = N3.frac (2696654734406032389889) (4610012349116748122388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P05LogY ^ 2) = (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogY) := pow_two q11EdgeS004G028082P05LogY
  have hBridge8 : (q11EdgeS004G028082P05LogY ^ 2) = N3.frac (2696654734406032389889) (4610012349116748122388225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P05LogH3 = N3.frac (25986751410738285343392919299225417209743583768383) (181824496349298523856846748374621266576419626233125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P05LogH4 = N3.frac (626350688060418316515796) (5634459537809358816252275) := rfl
  have hInt19 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5634459537809358816252275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25974928049899789122406678339231609510917089461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2696654734406032389889 : Int) * (626350688060418316515796 : Int) * (25974928049899789122406678339231609510917089461875 : Int) = (1689051548356602998034422856258242689499186644 : Int) * 4610012349116748122388225 * 5634459537809358816252275 := rfl
  have hBridge23 : ((q11EdgeS004G028082P05LogY ^ 2) * q11EdgeS004G028082P05LogH4) = N3.frac (1689051548356602998034422856258242689499186644) (25974928049899789122406678339231609510917089461875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25974928049899789122406678339231609510917089461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (181824496349298523856846748374621266576419626233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25974928049899789122406678339231609510917089461875 + (1689051548356602998034422856258242689499186644 : Int) * 7) * (181824496349298523856846748374621266576419626233125 : Int) = (25986751410738285343392919299225417209743583768383 : Int) * 7 * 25974928049899789122406678339231609510917089461875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082P05LogY ^ 2) * q11EdgeS004G028082P05LogH4)) = N3.frac (25986751410738285343392919299225417209743583768383) (181824496349298523856846748374621266576419626233125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (181824496349298523856846748374621266576419626233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (181824496349298523856846748374621266576419626233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25986751410738285343392919299225417209743583768383 : Int) * 181824496349298523856846748374621266576419626233125 = (25986751410738285343392919299225417209743583768383 : Int) * 181824496349298523856846748374621266576419626233125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082P05LogY ^ 2) * q11EdgeS004G028082P05LogH4)) = q11EdgeS004G028082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P05LogY ^ 2) 3 2 q11EdgeS004G028082P05LogH4 q11EdgeS004G028082P05LogH3 q11EdgeS004G028082P05LogH4_exact hBridge32
theorem q11EdgeS004G028082P05LogH2_exact : hsum (q11EdgeS004G028082P05LogY ^ 2) 2 4 = q11EdgeS004G028082P05LogH2 := by
  have hBridge1 : q11EdgeS004G028082P05LogY = N3.frac (-51929324417) (2147093931135) := rfl
  have hInt2 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51929324417 : Int) * (-51929324417 : Int) * (4610012349116748122388225 : Int) = (2696654734406032389889 : Int) * 2147093931135 * 2147093931135 := rfl
  have hBridge6 : (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogY) = N3.frac (2696654734406032389889) (4610012349116748122388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P05LogY ^ 2) = (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogY) := pow_two q11EdgeS004G028082P05LogY
  have hBridge8 : (q11EdgeS004G028082P05LogY ^ 2) = N3.frac (2696654734406032389889) (4610012349116748122388225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P05LogH2 = N3.frac (167712712004663456242487035135779262282747473785844601858552439685248070112) (838213173542199281020499891980365191254183343362466304923914787335604953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P05LogH3 = N3.frac (25986751410738285343392919299225417209743583768383) (181824496349298523856846748374621266576419626233125) := rfl
  have hInt19 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (181824496349298523856846748374621266576419626233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (838213173542199281020499891980365191254183343362466304923914787335604953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2696654734406032389889 : Int) * (25986751410738285343392919299225417209743583768383 : Int) * (838213173542199281020499891980365191254183343362466304923914787335604953125 : Int) = (70077296223600038387056739706224031910805113351340873769482218127079487 : Int) * 4610012349116748122388225 * 181824496349298523856846748374621266576419626233125 := rfl
  have hBridge23 : ((q11EdgeS004G028082P05LogY ^ 2) * q11EdgeS004G028082P05LogH3) = N3.frac (70077296223600038387056739706224031910805113351340873769482218127079487) (838213173542199281020499891980365191254183343362466304923914787335604953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (838213173542199281020499891980365191254183343362466304923914787335604953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (838213173542199281020499891980365191254183343362466304923914787335604953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 838213173542199281020499891980365191254183343362466304923914787335604953125 + (70077296223600038387056739706224031910805113351340873769482218127079487 : Int) * 5) * (838213173542199281020499891980365191254183343362466304923914787335604953125 : Int) = (167712712004663456242487035135779262282747473785844601858552439685248070112 : Int) * 5 * 838213173542199281020499891980365191254183343362466304923914787335604953125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082P05LogY ^ 2) * q11EdgeS004G028082P05LogH3)) = N3.frac (167712712004663456242487035135779262282747473785844601858552439685248070112) (838213173542199281020499891980365191254183343362466304923914787335604953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (838213173542199281020499891980365191254183343362466304923914787335604953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (838213173542199281020499891980365191254183343362466304923914787335604953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167712712004663456242487035135779262282747473785844601858552439685248070112 : Int) * 838213173542199281020499891980365191254183343362466304923914787335604953125 = (167712712004663456242487035135779262282747473785844601858552439685248070112 : Int) * 838213173542199281020499891980365191254183343362466304923914787335604953125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082P05LogY ^ 2) * q11EdgeS004G028082P05LogH3)) = q11EdgeS004G028082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P05LogY ^ 2) 2 3 q11EdgeS004G028082P05LogH3 q11EdgeS004G028082P05LogH2 q11EdgeS004G028082P05LogH3_exact hBridge32
theorem q11EdgeS004G028082P05LogH1_exact : hsum (q11EdgeS004G028082P05LogY ^ 2) 1 5 = q11EdgeS004G028082P05LogH1 := by
  have hBridge1 : q11EdgeS004G028082P05LogY = N3.frac (-51929324417) (2147093931135) := rfl
  have hInt2 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51929324417 : Int) * (-51929324417 : Int) * (4610012349116748122388225 : Int) = (2696654734406032389889 : Int) * 2147093931135 * 2147093931135 := rfl
  have hBridge6 : (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogY) = N3.frac (2696654734406032389889) (4610012349116748122388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P05LogY ^ 2) = (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogY) := pow_two q11EdgeS004G028082P05LogY
  have hBridge8 : (q11EdgeS004G028082P05LogY ^ 2) = N3.frac (2696654734406032389889) (4610012349116748122388225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P05LogH1 = N3.frac (1288509957019473641897807452695138309592399769765271786446074924465764647026572728494255738450881943) (3864173081221878572295552987289963518975626078328250855151551109905887526830364220949607014176953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P05LogH2 = N3.frac (167712712004663456242487035135779262282747473785844601858552439685248070112) (838213173542199281020499891980365191254183343362466304923914787335604953125) := rfl
  have hInt19 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (838213173542199281020499891980365191254183343362466304923914787335604953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3864173081221878572295552987289963518975626078328250855151551109905887526830364220949607014176953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2696654734406032389889 : Int) * (167712712004663456242487035135779262282747473785844601858552439685248070112 : Int) * (3864173081221878572295552987289963518975626078328250855151551109905887526830364220949607014176953125 : Int) = (452263278847451132623123598483803267191076989188168062224554497135471416451321511053400391897568 : Int) * 4610012349116748122388225 * 838213173542199281020499891980365191254183343362466304923914787335604953125 := rfl
  have hBridge23 : ((q11EdgeS004G028082P05LogY ^ 2) * q11EdgeS004G028082P05LogH2) = N3.frac (452263278847451132623123598483803267191076989188168062224554497135471416451321511053400391897568) (3864173081221878572295552987289963518975626078328250855151551109905887526830364220949607014176953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3864173081221878572295552987289963518975626078328250855151551109905887526830364220949607014176953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3864173081221878572295552987289963518975626078328250855151551109905887526830364220949607014176953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3864173081221878572295552987289963518975626078328250855151551109905887526830364220949607014176953125 + (452263278847451132623123598483803267191076989188168062224554497135471416451321511053400391897568 : Int) * 3) * (3864173081221878572295552987289963518975626078328250855151551109905887526830364220949607014176953125 : Int) = (1288509957019473641897807452695138309592399769765271786446074924465764647026572728494255738450881943 : Int) * 3 * 3864173081221878572295552987289963518975626078328250855151551109905887526830364220949607014176953125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082P05LogY ^ 2) * q11EdgeS004G028082P05LogH2)) = N3.frac (1288509957019473641897807452695138309592399769765271786446074924465764647026572728494255738450881943) (3864173081221878572295552987289963518975626078328250855151551109905887526830364220949607014176953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3864173081221878572295552987289963518975626078328250855151551109905887526830364220949607014176953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3864173081221878572295552987289963518975626078328250855151551109905887526830364220949607014176953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1288509957019473641897807452695138309592399769765271786446074924465764647026572728494255738450881943 : Int) * 3864173081221878572295552987289963518975626078328250855151551109905887526830364220949607014176953125 = (1288509957019473641897807452695138309592399769765271786446074924465764647026572728494255738450881943 : Int) * 3864173081221878572295552987289963518975626078328250855151551109905887526830364220949607014176953125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082P05LogY ^ 2) * q11EdgeS004G028082P05LogH2)) = q11EdgeS004G028082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P05LogY ^ 2) 1 4 q11EdgeS004G028082P05LogH2 q11EdgeS004G028082P05LogH1 q11EdgeS004G028082P05LogH2_exact hBridge32
theorem q11EdgeS004G028082P05LogH0_exact : hsum (q11EdgeS004G028082P05LogY ^ 2) 0 6 = q11EdgeS004G028082P05LogH0 := by
  have hBridge1 : q11EdgeS004G028082P05LogY = N3.frac (-51929324417) (2147093931135) := rfl
  have hInt2 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51929324417 : Int) * (-51929324417 : Int) * (4610012349116748122388225 : Int) = (2696654734406032389889 : Int) * 2147093931135 * 2147093931135 := rfl
  have hBridge6 : (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogY) = N3.frac (2696654734406032389889) (4610012349116748122388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P05LogY ^ 2) = (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogY) := pow_two q11EdgeS004G028082P05LogY
  have hBridge8 : (q11EdgeS004G028082P05LogY ^ 2) = N3.frac (2696654734406032389889) (4610012349116748122388225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P05LogH0 = N3.frac (17817360290033301055980621265041146150287040284650772745275526435962406153098525217837618999799889433469446093372584962827452) (17813885623557375179076764932275482715184166219879239513391821504313620532202786781889335662528349802665488461104628876953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P05LogH1 = N3.frac (1288509957019473641897807452695138309592399769765271786446074924465764647026572728494255738450881943) (3864173081221878572295552987289963518975626078328250855151551109905887526830364220949607014176953125) := rfl
  have hInt19 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3864173081221878572295552987289963518975626078328250855151551109905887526830364220949607014176953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17813885623557375179076764932275482715184166219879239513391821504313620532202786781889335662528349802665488461104628876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2696654734406032389889 : Int) * (1288509957019473641897807452695138309592399769765271786446074924465764647026572728494255738450881943 : Int) * (17813885623557375179076764932275482715184166219879239513391821504313620532202786781889335662528349802665488461104628876953125 : Int) = (3474666475925876903856332765663435102874064771533231883704931648785620895738435948283337271539630803957632267956085874327 : Int) * 4610012349116748122388225 * 3864173081221878572295552987289963518975626078328250855151551109905887526830364220949607014176953125 := rfl
  have hBridge23 : ((q11EdgeS004G028082P05LogY ^ 2) * q11EdgeS004G028082P05LogH1) = N3.frac (3474666475925876903856332765663435102874064771533231883704931648785620895738435948283337271539630803957632267956085874327) (17813885623557375179076764932275482715184166219879239513391821504313620532202786781889335662528349802665488461104628876953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17813885623557375179076764932275482715184166219879239513391821504313620532202786781889335662528349802665488461104628876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17813885623557375179076764932275482715184166219879239513391821504313620532202786781889335662528349802665488461104628876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17813885623557375179076764932275482715184166219879239513391821504313620532202786781889335662528349802665488461104628876953125 + (3474666475925876903856332765663435102874064771533231883704931648785620895738435948283337271539630803957632267956085874327 : Int) * 1) * (17813885623557375179076764932275482715184166219879239513391821504313620532202786781889335662528349802665488461104628876953125 : Int) = (17817360290033301055980621265041146150287040284650772745275526435962406153098525217837618999799889433469446093372584962827452 : Int) * 1 * 17813885623557375179076764932275482715184166219879239513391821504313620532202786781889335662528349802665488461104628876953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082P05LogY ^ 2) * q11EdgeS004G028082P05LogH1)) = N3.frac (17817360290033301055980621265041146150287040284650772745275526435962406153098525217837618999799889433469446093372584962827452) (17813885623557375179076764932275482715184166219879239513391821504313620532202786781889335662528349802665488461104628876953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17813885623557375179076764932275482715184166219879239513391821504313620532202786781889335662528349802665488461104628876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17813885623557375179076764932275482715184166219879239513391821504313620532202786781889335662528349802665488461104628876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17817360290033301055980621265041146150287040284650772745275526435962406153098525217837618999799889433469446093372584962827452 : Int) * 17813885623557375179076764932275482715184166219879239513391821504313620532202786781889335662528349802665488461104628876953125 = (17817360290033301055980621265041146150287040284650772745275526435962406153098525217837618999799889433469446093372584962827452 : Int) * 17813885623557375179076764932275482715184166219879239513391821504313620532202786781889335662528349802665488461104628876953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082P05LogY ^ 2) * q11EdgeS004G028082P05LogH1)) = q11EdgeS004G028082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P05LogY ^ 2) 0 5 q11EdgeS004G028082P05LogH1 q11EdgeS004G028082P05LogH0 q11EdgeS004G028082P05LogH1_exact hBridge32
theorem q11EdgeS004G028082P05LogP0_exact : (q11EdgeS004G028082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G028082P05LogP0 := by
  have hBridge1 : q11EdgeS004G028082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G028082P05LogP1_exact : (q11EdgeS004G028082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G028082P05LogP1 := by
  have hBridge1 : q11EdgeS004G028082P05LogP1 = N3.frac (2696654734406032389889) (4610012349116748122388225) := rfl
  have hBridge2 : q11EdgeS004G028082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082P05LogY = N3.frac (-51929324417) (2147093931135) := rfl
  have hInt4 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51929324417 : Int) * (-51929324417 : Int) * (4610012349116748122388225 : Int) = (2696654734406032389889 : Int) * 2147093931135 * 2147093931135 := rfl
  have hBridge8 : (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogY) = N3.frac (2696654734406032389889) (4610012349116748122388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P05LogY ^ 2) = (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogY) := pow_two q11EdgeS004G028082P05LogY
  have hBridge10 : (q11EdgeS004G028082P05LogY ^ 2) = N3.frac (2696654734406032389889) (4610012349116748122388225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2696654734406032389889 : Int) * (4610012349116748122388225 : Int) = (2696654734406032389889 : Int) * 1 * 4610012349116748122388225 := rfl
  have hBridge15 : (q11EdgeS004G028082P05LogP0 * (q11EdgeS004G028082P05LogY ^ 2)) = N3.frac (2696654734406032389889) (4610012349116748122388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2696654734406032389889 : Int) * 4610012349116748122388225 = (2696654734406032389889 : Int) * 4610012349116748122388225 := rfl
  have hBridge19 : (q11EdgeS004G028082P05LogP0 * (q11EdgeS004G028082P05LogY ^ 2)) = q11EdgeS004G028082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P05LogY ^ 2) 0 q11EdgeS004G028082P05LogP0 q11EdgeS004G028082P05LogP1 q11EdgeS004G028082P05LogP0_exact hBridge19
theorem q11EdgeS004G028082P05LogP2_exact : (q11EdgeS004G028082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G028082P05LogP2 := by
  have hBridge1 : q11EdgeS004G028082P05LogP2 = N3.frac (7271946756594469088867873470690972909432321) (21252213859008918372878191368462225963477618650625) := rfl
  have hBridge2 : q11EdgeS004G028082P05LogP1 = N3.frac (2696654734406032389889) (4610012349116748122388225) := rfl
  have hBridge3 : q11EdgeS004G028082P05LogY = N3.frac (-51929324417) (2147093931135) := rfl
  have hInt4 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51929324417 : Int) * (-51929324417 : Int) * (4610012349116748122388225 : Int) = (2696654734406032389889 : Int) * 2147093931135 * 2147093931135 := rfl
  have hBridge8 : (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogY) = N3.frac (2696654734406032389889) (4610012349116748122388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P05LogY ^ 2) = (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogY) := pow_two q11EdgeS004G028082P05LogY
  have hBridge10 : (q11EdgeS004G028082P05LogY ^ 2) = N3.frac (2696654734406032389889) (4610012349116748122388225) := hBridge9.trans hBridge8
  have hInt11 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21252213859008918372878191368462225963477618650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2696654734406032389889 : Int) * (2696654734406032389889 : Int) * (21252213859008918372878191368462225963477618650625 : Int) = (7271946756594469088867873470690972909432321 : Int) * 4610012349116748122388225 * 4610012349116748122388225 := rfl
  have hBridge15 : (q11EdgeS004G028082P05LogP1 * (q11EdgeS004G028082P05LogY ^ 2)) = N3.frac (7271946756594469088867873470690972909432321) (21252213859008918372878191368462225963477618650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21252213859008918372878191368462225963477618650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21252213859008918372878191368462225963477618650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7271946756594469088867873470690972909432321 : Int) * 21252213859008918372878191368462225963477618650625 = (7271946756594469088867873470690972909432321 : Int) * 21252213859008918372878191368462225963477618650625 := rfl
  have hBridge19 : (q11EdgeS004G028082P05LogP1 * (q11EdgeS004G028082P05LogY ^ 2)) = q11EdgeS004G028082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P05LogY ^ 2) 1 q11EdgeS004G028082P05LogP1 q11EdgeS004G028082P05LogP2 q11EdgeS004G028082P05LogP1_exact hBridge19
theorem q11EdgeS004G028082P05LogP3_exact : (q11EdgeS004G028082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G028082P05LogP3 := by
  have hBridge1 : q11EdgeS004G028082P05LogP3 = N3.frac (19609929649519066707437832150203981337944338403852974845930202369) (97972968336101214664733753608094632743995455717690866809288741376888890625) := rfl
  have hBridge2 : q11EdgeS004G028082P05LogP2 = N3.frac (7271946756594469088867873470690972909432321) (21252213859008918372878191368462225963477618650625) := rfl
  have hBridge3 : q11EdgeS004G028082P05LogY = N3.frac (-51929324417) (2147093931135) := rfl
  have hInt4 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51929324417 : Int) * (-51929324417 : Int) * (4610012349116748122388225 : Int) = (2696654734406032389889 : Int) * 2147093931135 * 2147093931135 := rfl
  have hBridge8 : (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogY) = N3.frac (2696654734406032389889) (4610012349116748122388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P05LogY ^ 2) = (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogY) := pow_two q11EdgeS004G028082P05LogY
  have hBridge10 : (q11EdgeS004G028082P05LogY ^ 2) = N3.frac (2696654734406032389889) (4610012349116748122388225) := hBridge9.trans hBridge8
  have hInt11 : (21252213859008918372878191368462225963477618650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97972968336101214664733753608094632743995455717690866809288741376888890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7271946756594469088867873470690972909432321 : Int) * (2696654734406032389889 : Int) * (97972968336101214664733753608094632743995455717690866809288741376888890625 : Int) = (19609929649519066707437832150203981337944338403852974845930202369 : Int) * 21252213859008918372878191368462225963477618650625 * 4610012349116748122388225 := rfl
  have hBridge15 : (q11EdgeS004G028082P05LogP2 * (q11EdgeS004G028082P05LogY ^ 2)) = N3.frac (19609929649519066707437832150203981337944338403852974845930202369) (97972968336101214664733753608094632743995455717690866809288741376888890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97972968336101214664733753608094632743995455717690866809288741376888890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97972968336101214664733753608094632743995455717690866809288741376888890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19609929649519066707437832150203981337944338403852974845930202369 : Int) * 97972968336101214664733753608094632743995455717690866809288741376888890625 = (19609929649519066707437832150203981337944338403852974845930202369 : Int) * 97972968336101214664733753608094632743995455717690866809288741376888890625 := rfl
  have hBridge19 : (q11EdgeS004G028082P05LogP2 * (q11EdgeS004G028082P05LogY ^ 2)) = q11EdgeS004G028082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P05LogY ^ 2) 2 q11EdgeS004G028082P05LogP2 q11EdgeS004G028082P05LogP3 q11EdgeS004G028082P05LogP2_exact hBridge19
theorem q11EdgeS004G028082P05LogP4_exact : (q11EdgeS004G028082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G028082P05LogP4 := by
  have hBridge1 : q11EdgeS004G028082P05LogP4 = N3.frac (52881209630744818661023409893238762700455816146736423938833987874417106479170479447041) (451656593909050742216363336176748982737410840324081268783947532326662178460691921929174845812890625) := rfl
  have hBridge2 : q11EdgeS004G028082P05LogP3 = N3.frac (19609929649519066707437832150203981337944338403852974845930202369) (97972968336101214664733753608094632743995455717690866809288741376888890625) := rfl
  have hBridge3 : q11EdgeS004G028082P05LogY = N3.frac (-51929324417) (2147093931135) := rfl
  have hInt4 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51929324417 : Int) * (-51929324417 : Int) * (4610012349116748122388225 : Int) = (2696654734406032389889 : Int) * 2147093931135 * 2147093931135 := rfl
  have hBridge8 : (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogY) = N3.frac (2696654734406032389889) (4610012349116748122388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P05LogY ^ 2) = (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogY) := pow_two q11EdgeS004G028082P05LogY
  have hBridge10 : (q11EdgeS004G028082P05LogY ^ 2) = N3.frac (2696654734406032389889) (4610012349116748122388225) := hBridge9.trans hBridge8
  have hInt11 : (97972968336101214664733753608094632743995455717690866809288741376888890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (451656593909050742216363336176748982737410840324081268783947532326662178460691921929174845812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19609929649519066707437832150203981337944338403852974845930202369 : Int) * (2696654734406032389889 : Int) * (451656593909050742216363336176748982737410840324081268783947532326662178460691921929174845812890625 : Int) = (52881209630744818661023409893238762700455816146736423938833987874417106479170479447041 : Int) * 97972968336101214664733753608094632743995455717690866809288741376888890625 * 4610012349116748122388225 := rfl
  have hBridge15 : (q11EdgeS004G028082P05LogP3 * (q11EdgeS004G028082P05LogY ^ 2)) = N3.frac (52881209630744818661023409893238762700455816146736423938833987874417106479170479447041) (451656593909050742216363336176748982737410840324081268783947532326662178460691921929174845812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (451656593909050742216363336176748982737410840324081268783947532326662178460691921929174845812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (451656593909050742216363336176748982737410840324081268783947532326662178460691921929174845812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52881209630744818661023409893238762700455816146736423938833987874417106479170479447041 : Int) * 451656593909050742216363336176748982737410840324081268783947532326662178460691921929174845812890625 = (52881209630744818661023409893238762700455816146736423938833987874417106479170479447041 : Int) * 451656593909050742216363336176748982737410840324081268783947532326662178460691921929174845812890625 := rfl
  have hBridge19 : (q11EdgeS004G028082P05LogP3 * (q11EdgeS004G028082P05LogY ^ 2)) = q11EdgeS004G028082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P05LogY ^ 2) 3 q11EdgeS004G028082P05LogP3 q11EdgeS004G028082P05LogP4 q11EdgeS004G028082P05LogP3_exact hBridge19
theorem q11EdgeS004G028082P05LogP5_exact : (q11EdgeS004G028082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G028082P05LogP5 := by
  have hBridge1 : q11EdgeS004G028082P05LogP5 = N3.frac (142602364311865891114812841505464004122014581731689842724596985161295722530307170740474591110234012439368449) (2082142475480732163788193303772459018657889558167703319747096019984708893374351701779272999516300626285576573375865712890625) := rfl
  have hBridge2 : q11EdgeS004G028082P05LogP4 = N3.frac (52881209630744818661023409893238762700455816146736423938833987874417106479170479447041) (451656593909050742216363336176748982737410840324081268783947532326662178460691921929174845812890625) := rfl
  have hBridge3 : q11EdgeS004G028082P05LogY = N3.frac (-51929324417) (2147093931135) := rfl
  have hInt4 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51929324417 : Int) * (-51929324417 : Int) * (4610012349116748122388225 : Int) = (2696654734406032389889 : Int) * 2147093931135 * 2147093931135 := rfl
  have hBridge8 : (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogY) = N3.frac (2696654734406032389889) (4610012349116748122388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P05LogY ^ 2) = (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogY) := pow_two q11EdgeS004G028082P05LogY
  have hBridge10 : (q11EdgeS004G028082P05LogY ^ 2) = N3.frac (2696654734406032389889) (4610012349116748122388225) := hBridge9.trans hBridge8
  have hInt11 : (451656593909050742216363336176748982737410840324081268783947532326662178460691921929174845812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2082142475480732163788193303772459018657889558167703319747096019984708893374351701779272999516300626285576573375865712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52881209630744818661023409893238762700455816146736423938833987874417106479170479447041 : Int) * (2696654734406032389889 : Int) * (2082142475480732163788193303772459018657889558167703319747096019984708893374351701779272999516300626285576573375865712890625 : Int) = (142602364311865891114812841505464004122014581731689842724596985161295722530307170740474591110234012439368449 : Int) * 451656593909050742216363336176748982737410840324081268783947532326662178460691921929174845812890625 * 4610012349116748122388225 := rfl
  have hBridge15 : (q11EdgeS004G028082P05LogP4 * (q11EdgeS004G028082P05LogY ^ 2)) = N3.frac (142602364311865891114812841505464004122014581731689842724596985161295722530307170740474591110234012439368449) (2082142475480732163788193303772459018657889558167703319747096019984708893374351701779272999516300626285576573375865712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2082142475480732163788193303772459018657889558167703319747096019984708893374351701779272999516300626285576573375865712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2082142475480732163788193303772459018657889558167703319747096019984708893374351701779272999516300626285576573375865712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (142602364311865891114812841505464004122014581731689842724596985161295722530307170740474591110234012439368449 : Int) * 2082142475480732163788193303772459018657889558167703319747096019984708893374351701779272999516300626285576573375865712890625 = (142602364311865891114812841505464004122014581731689842724596985161295722530307170740474591110234012439368449 : Int) * 2082142475480732163788193303772459018657889558167703319747096019984708893374351701779272999516300626285576573375865712890625 := rfl
  have hBridge19 : (q11EdgeS004G028082P05LogP4 * (q11EdgeS004G028082P05LogY ^ 2)) = q11EdgeS004G028082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P05LogY ^ 2) 4 q11EdgeS004G028082P05LogP4 q11EdgeS004G028082P05LogP5 q11EdgeS004G028082P05LogP4_exact hBridge19
theorem q11EdgeS004G028082P05LogP6_exact : (q11EdgeS004G028082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G028082P05LogP6 := by
  have hBridge1 : q11EdgeS004G028082P05LogP6 = N3.frac (384549340859086986433257337259911302107636657689316259980824665285310516864708462814300734293155737503006205882898092057293212161) (9598702524586691211182208040640919580384373720538600585920356506371554386221591209448331214292908784615035270591326266260015223631142126543212890625) := rfl
  have hBridge2 : q11EdgeS004G028082P05LogP5 = N3.frac (142602364311865891114812841505464004122014581731689842724596985161295722530307170740474591110234012439368449) (2082142475480732163788193303772459018657889558167703319747096019984708893374351701779272999516300626285576573375865712890625) := rfl
  have hBridge3 : q11EdgeS004G028082P05LogY = N3.frac (-51929324417) (2147093931135) := rfl
  have hInt4 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51929324417 : Int) * (-51929324417 : Int) * (4610012349116748122388225 : Int) = (2696654734406032389889 : Int) * 2147093931135 * 2147093931135 := rfl
  have hBridge8 : (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogY) = N3.frac (2696654734406032389889) (4610012349116748122388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P05LogY ^ 2) = (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogY) := pow_two q11EdgeS004G028082P05LogY
  have hBridge10 : (q11EdgeS004G028082P05LogY ^ 2) = N3.frac (2696654734406032389889) (4610012349116748122388225) := hBridge9.trans hBridge8
  have hInt11 : (2082142475480732163788193303772459018657889558167703319747096019984708893374351701779272999516300626285576573375865712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9598702524586691211182208040640919580384373720538600585920356506371554386221591209448331214292908784615035270591326266260015223631142126543212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (142602364311865891114812841505464004122014581731689842724596985161295722530307170740474591110234012439368449 : Int) * (2696654734406032389889 : Int) * (9598702524586691211182208040640919580384373720538600585920356506371554386221591209448331214292908784615035270591326266260015223631142126543212890625 : Int) = (384549340859086986433257337259911302107636657689316259980824665285310516864708462814300734293155737503006205882898092057293212161 : Int) * 2082142475480732163788193303772459018657889558167703319747096019984708893374351701779272999516300626285576573375865712890625 * 4610012349116748122388225 := rfl
  have hBridge15 : (q11EdgeS004G028082P05LogP5 * (q11EdgeS004G028082P05LogY ^ 2)) = N3.frac (384549340859086986433257337259911302107636657689316259980824665285310516864708462814300734293155737503006205882898092057293212161) (9598702524586691211182208040640919580384373720538600585920356506371554386221591209448331214292908784615035270591326266260015223631142126543212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9598702524586691211182208040640919580384373720538600585920356506371554386221591209448331214292908784615035270591326266260015223631142126543212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9598702524586691211182208040640919580384373720538600585920356506371554386221591209448331214292908784615035270591326266260015223631142126543212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (384549340859086986433257337259911302107636657689316259980824665285310516864708462814300734293155737503006205882898092057293212161 : Int) * 9598702524586691211182208040640919580384373720538600585920356506371554386221591209448331214292908784615035270591326266260015223631142126543212890625 = (384549340859086986433257337259911302107636657689316259980824665285310516864708462814300734293155737503006205882898092057293212161 : Int) * 9598702524586691211182208040640919580384373720538600585920356506371554386221591209448331214292908784615035270591326266260015223631142126543212890625 := rfl
  have hBridge19 : (q11EdgeS004G028082P05LogP5 * (q11EdgeS004G028082P05LogY ^ 2)) = q11EdgeS004G028082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P05LogY ^ 2) 5 q11EdgeS004G028082P05LogP5 q11EdgeS004G028082P05LogP6 q11EdgeS004G028082P05LogP5_exact hBridge19
def q11EdgeS004G028082P05LogPositive : QI := ⟨((708927730735 : Rat) / 1099511627776), ((708927730737 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G028082P05LogPositive_exact : logPos q11EdgeS004G028082P05LogArgument q11EdgeS004G028082P05LogK = q11EdgeS004G028082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G028082P05LogArgument q11EdgeS004G028082P05LogK q11EdgeS004G028082P05LogDown q11EdgeS004G028082P05LogUp q11EdgeS004G028082P05LogY q11EdgeS004G028082P05LogH0 q11EdgeS004G028082P05LogP6 q11EdgeS004G028082P05LogPositive
    q11EdgeS004G028082P05LogDown_exact q11EdgeS004G028082P05LogUp_exact q11EdgeS004G028082P05LogY_exact q11EdgeS004G028082P05LogH0_exact q11EdgeS004G028082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P05LogDown = N3.frac (1047582303359) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G028082P05LogUp = N3.frac (8184236745) (8589934592) := rfl
  have hBridge6 : q11EdgeS004G028082P05LogY = N3.frac (-51929324417) (2147093931135) := rfl
  have hBridge7 : q11EdgeS004G028082P05LogH0 = N3.frac (17817360290033301055980621265041146150287040284650772745275526435962406153098525217837618999799889433469446093372584962827452) (17813885623557375179076764932275482715184166219879239513391821504313620532202786781889335662528349802665488461104628876953125) := rfl
  have hBridge8 : q11EdgeS004G028082P05LogP6 = N3.frac (384549340859086986433257337259911302107636657689316259980824665285310516864708462814300734293155737503006205882898092057293212161) (9598702524586691211182208040640919580384373720538600585920356506371554386221591209448331214292908784615035270591326266260015223631142126543212890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1047582303359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1047582303358 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G028082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2147093931135 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147093931134 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-51929324417 : Int) * 1 < (0 : Int) * 2147093931135 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51929324416 rfl
  have hBridge16 : q11EdgeS004G028082P05LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G028082P05LogY) = N3.frac (51929324417) (2147093931135) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-51929324417) (2147093931135))
  have hInt18 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17813885623557375179076764932275482715184166219879239513391821504313620532202786781889335662528349802665488461104628876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38248085712273065436466005818377678223724515004547789151782670511254960868411932332528989530191544291189445121348119159962525357373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-51929324417 : Int) * (17817360290033301055980621265041146150287040284650772745275526435962406153098525217837618999799889433469446093372584962827452 : Int) * (38248085712273065436466005818377678223724515004547789151782670511254960868411932332528989530191544291189445121348119159962525357373046875 : Int) = (-925243482755712502269446359737530619291766352612378003439154516343551564740170285801345312267451516471365204040038238188562640501495484 : Int) * 2147093931135 * 17813885623557375179076764932275482715184166219879239513391821504313620532202786781889335662528349802665488461104628876953125 := rfl
  have hBridge22 : (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogH0) = N3.frac (-925243482755712502269446359737530619291766352612378003439154516343551564740170285801345312267451516471365204040038238188562640501495484) (38248085712273065436466005818377678223724515004547789151782670511254960868411932332528989530191544291189445121348119159962525357373046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (38248085712273065436466005818377678223724515004547789151782670511254960868411932332528989530191544291189445121348119159962525357373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38248085712273065436466005818377678223724515004547789151782670511254960868411932332528989530191544291189445121348119159962525357373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-925243482755712502269446359737530619291766352612378003439154516343551564740170285801345312267451516471365204040038238188562640501495484 : Int) * (38248085712273065436466005818377678223724515004547789151782670511254960868411932332528989530191544291189445121348119159962525357373046875 : Int) = (-1850486965511425004538892719475061238583532705224756006878309032687103129480340571602690624534903032942730408080076476377125281002990968 : Int) * 1 * 38248085712273065436466005818377678223724515004547789151782670511254960868411932332528989530191544291189445121348119159962525357373046875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogH0)) = N3.frac (-1850486965511425004538892719475061238583532705224756006878309032687103129480340571602690624534903032942730408080076476377125281002990968) (38248085712273065436466005818377678223724515004547789151782670511254960868411932332528989530191544291189445121348119159962525357373046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9598702524586691211182208040640919580384373720538600585920356506371554386221591209448331214292908784615035270591326266260015223631142126543212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20609315937310287823719561532749117866788879605956209821535352583285975382052968349109376621561689621713071086760609169057597800571135097689570593785238037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51929324417 : Int) * (384549340859086986433257337259911302107636657689316259980824665285310516864708462814300734293155737503006205882898092057293212161 : Int) * (20609315937310287823719561532749117866788879605956209821535352583285975382052968349109376621561689621713071086760609169057597800571135097689570593785238037109375 : Int) = (19969387475815041600915497984615515855792359850310081659457358242796327694849395463609203658110601475498502778057308934593510165200578635137 : Int) * 2147093931135 * 9598702524586691211182208040640919580384373720538600585920356506371554386221591209448331214292908784615035270591326266260015223631142126543212890625 := rfl
  have hBridge32 : ((-q11EdgeS004G028082P05LogY) * q11EdgeS004G028082P05LogP6) = N3.frac (19969387475815041600915497984615515855792359850310081659457358242796327694849395463609203658110601475498502778057308934593510165200578635137) (20609315937310287823719561532749117866788879605956209821535352583285975382052968349109376621561689621713071086760609169057597800571135097689570593785238037109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2147093931135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-51929324417 : Int) * (-51929324417 : Int) * (4610012349116748122388225 : Int) = (2696654734406032389889 : Int) * 2147093931135 * 2147093931135 := rfl
  have hBridge37 : (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogY) = N3.frac (2696654734406032389889) (4610012349116748122388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G028082P05LogY ^ 2) = (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogY) := pow_two q11EdgeS004G028082P05LogY
  have hBridge39 : (q11EdgeS004G028082P05LogY ^ 2) = N3.frac (2696654734406032389889) (4610012349116748122388225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4610012349116748122388225 - (2696654734406032389889 : Int) * 1) * (4610012349116748122388225 : Int) = (4607315694382342089998336 : Int) * 1 * 4610012349116748122388225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G028082P05LogY ^ 2)) = N3.frac (4607315694382342089998336) (4610012349116748122388225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20609315937310287823719561532749117866788879605956209821535352583285975382052968349109376621561689621713071086760609169057597800571135097689570593785238037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4610012349116748122388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20597260392728966785159258384624684246415735483460317360242846309863155547151502562478396181277568078369885091779670588611960962631752133595725666713600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4607315694382342089998336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (19969387475815041600915497984615515855792359850310081659457358242796327694849395463609203658110601475498502778057308934593510165200578635137 : Int) * 4610012349116748122388225 * (20597260392728966785159258384624684246415735483460317360242846309863155547151502562478396181277568078369885091779670588611960962631752133595725666713600000000000 : Int) = (19969387475815041600915497984615515855792359850310081659457358242796327694849395463609203658110601475498502778057308934593510165200578635137 : Int) * 20609315937310287823719561532749117866788879605956209821535352583285975382052968349109376621561689621713071086760609169057597800571135097689570593785238037109375 * (4607315694382342089998336 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G028082P05LogY) * q11EdgeS004G028082P05LogP6) / ((1 : Rat) - (q11EdgeS004G028082P05LogY ^ 2))) = N3.frac (19969387475815041600915497984615515855792359850310081659457358242796327694849395463609203658110601475498502778057308934593510165200578635137) (20597260392728966785159258384624684246415735483460317360242846309863155547151502562478396181277568078369885091779670588611960962631752133595725666713600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20597260392728966785159258384624684246415735483460317360242846309863155547151502562478396181277568078369885091779670588611960962631752133595725666713600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10298630196364483392579629192312342123207867741730158680121423154931577773575751281239198090638784039184942545889835294305980481315876066797862833356800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (19969387475815041600915497984615515855792359850310081659457358242796327694849395463609203658110601475498502778057308934593510165200578635137 : Int) * (10298630196364483392579629192312342123207867741730158680121423154931577773575751281239198090638784039184942545889835294305980481315876066797862833356800000000000 : Int) = (19969387475815041600915497984615515855792359850310081659457358242796327694849395463609203658110601475498502778057308934593510165200578635137 : Int) * 1 * 20597260392728966785159258384624684246415735483460317360242846309863155547151502562478396181277568078369885091779670588611960962631752133595725666713600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G028082P05LogY) * q11EdgeS004G028082P05LogP6) / ((1 : Rat) - (q11EdgeS004G028082P05LogY ^ 2)))) = N3.frac (19969387475815041600915497984615515855792359850310081659457358242796327694849395463609203658110601475498502778057308934593510165200578635137) (10298630196364483392579629192312342123207867741730158680121423154931577773575751281239198090638784039184942545889835294305980481315876066797862833356800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G028082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G028082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G028082P05LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G028082P05LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((8184236745 : Int) * 1099511627776 - (1047582303359 : Int) * 8589934592) * (1099511627776 : Int) = (1 : Int) * 8589934592 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G028082P05LogUp - q11EdgeS004G028082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1047582303359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1047582303359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1047582303359 : Int) = (1 : Int) * 1099511627776 * (1047582303359 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G028082P05LogUp - q11EdgeS004G028082P05LogDown) / q11EdgeS004G028082P05LogDown) = N3.frac (1) (1047582303359) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (38248085712273065436466005818377678223724515004547789151782670511254960868411932332528989530191544291189445121348119159962525357373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10298630196364483392579629192312342123207867741730158680121423154931577773575751281239198090638784039184942545889835294305980481315876066797862833356800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (158598905024013044245726289561610068697401163222644443673869916585946297713066569731083650595837274203448115206703463532312099412264491428687087633694720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1850486965511425004538892719475061238583532705224756006878309032687103129480340571602690624534903032942730408080076476377125281002990968 : Int) * 10298630196364483392579629192312342123207867741730158680121423154931577773575751281239198090638784039184942545889835294305980481315876066797862833356800000000000 - (19969387475815041600915497984615515855792359850310081659457358242796327694849395463609203658110601475498502778057308934593510165200578635137 : Int) * 38248085712273065436466005818377678223724515004547789151782670511254960868411932332528989530191544291189445121348119159962525357373046875) * (158598905024013044245726289561610068697401163222644443673869916585946297713066569731083650595837274203448115206703463532312099412264491428687087633694720000000000 : Int) = (-7673199874605669792569469311288105663875481684850472706187472700417471324927019617254666388448189751807538371184520629518536917119337285405173063183877639707433 : Int) * 38248085712273065436466005818377678223724515004547789151782670511254960868411932332528989530191544291189445121348119159962525357373046875 * 10298630196364483392579629192312342123207867741730158680121423154931577773575751281239198090638784039184942545889835294305980481315876066797862833356800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082P05LogY) * q11EdgeS004G028082P05LogP6) / ((1 : Rat) - (q11EdgeS004G028082P05LogY ^ 2))))) = N3.frac (-7673199874605669792569469311288105663875481684850472706187472700417471324927019617254666388448189751807538371184520629518536917119337285405173063183877639707433) (158598905024013044245726289561610068697401163222644443673869916585946297713066569731083650595837274203448115206703463532312099412264491428687087633694720000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G028082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (158598905024013044245726289561610068697401163222644443673869916585946297713066569731083650595837274203448115206703463532312099412264491428687087633694720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7744087159375636926060853982500491635615291172980685726263179520798159068020828600150568876749866904465240000327317555288676729114477120541361700864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7673199874605669792569469311288105663875481684850472706187472700417471324927019617254666388448189751807538371184520629518536917119337285405173063183877639707433 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 158598905024013044245726289561610068697401163222644443673869916585946297713066569731083650595837274203448115206703463532312099412264491428687087633694720000000000) * (7744087159375636926060853982500491635615291172980685726263179520798159068020828600150568876749866904465240000327317555288676729114477120541361700864000000000000000000000 : Int) = (4993124217904468606271450938741341225673901129546589651049983571382194885100156361855858605378524307460707415853941859954075560084840168229333854013809872280466374283163 : Int) * 158598905024013044245726289561610068697401163222644443673869916585946297713066569731083650595837274203448115206703463532312099412264491428687087633694720000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082P05LogY) * q11EdgeS004G028082P05LogP6) / ((1 : Rat) - (q11EdgeS004G028082P05LogY ^ 2))))) + ((q11EdgeS004G028082P05LogK : Rat) * L2.lo)) = N3.frac (4993124217904468606271450938741341225673901129546589651049983571382194885100156361855858605378524307460707415853941859954075560084840168229333854013809872280466374283163) (7744087159375636926060853982500491635615291172980685726263179520798159068020828600150568876749866904465240000327317555288676729114477120541361700864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (38248085712273065436466005818377678223724515004547789151782670511254960868411932332528989530191544291189445121348119159962525357373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10298630196364483392579629192312342123207867741730158680121423154931577773575751281239198090638784039184942545889835294305980481315876066797862833356800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (792994525120065221228631447808050343487005816113222218369349582929731488565332848655418252979186371017240576033517317661560497061322457143435438168473600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1850486965511425004538892719475061238583532705224756006878309032687103129480340571602690624534903032942730408080076476377125281002990968 : Int) * 10298630196364483392579629192312342123207867741730158680121423154931577773575751281239198090638784039184942545889835294305980481315876066797862833356800000000000 + (19969387475815041600915497984615515855792359850310081659457358242796327694849395463609203658110601475498502778057308934593510165200578635137 : Int) * 38248085712273065436466005818377678223724515004547789151782670511254960868411932332528989530191544291189445121348119159962525357373046875) * (792994525120065221228631447808050343487005816113222218369349582929731488565332848655418252979186371017240576033517317661560497061322457143435438168473600000000000 : Int) = (-38365999373028348959772060885165011912836421734621574089145340085139604049078664916882697477234141857641874492573570520365915157775860851098464750478499088726067 : Int) * 38248085712273065436466005818377678223724515004547789151782670511254960868411932332528989530191544291189445121348119159962525357373046875 * 10298630196364483392579629192312342123207867741730158680121423154931577773575751281239198090638784039184942545889835294305980481315876066797862833356800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P05LogY) * q11EdgeS004G028082P05LogP6) / ((1 : Rat) - (q11EdgeS004G028082P05LogY ^ 2))))) = N3.frac (-38365999373028348959772060885165011912836421734621574089145340085139604049078664916882697477234141857641874492573570520365915157775860851098464750478499088726067) (792994525120065221228631447808050343487005816113222218369349582929731488565332848655418252979186371017240576033517317661560497061322457143435438168473600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (792994525120065221228631447808050343487005816113222218369349582929731488565332848655418252979186371017240576033517317661560497061322457143435438168473600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1047582303359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (792994525120065221228631447808050343487005816113222218369349582929731488565332848655418252979186371017240576033517317661560497061322457143435438168473600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-38365999373028348959772060885165011912836421734621574089145340085139604049078664916882697477234141857641874492573570520365915157775860851098464750478499088726067 : Int) * 1047582303359 + (1 : Int) * 792994525120065221228631447808050343487005816113222218369349582929731488565332848655418252979186371017240576033517317661560497061322457143435438168473600000000000) * (792994525120065221228631447808050343487005816113222218369349582929731488565332848655418252979186371017240576033517317661560497061322457143435438168473600000000000 : Int) = (-38365999372271373090117349007102110077443858230633978072852503522664549278130337026129007324571412609366985898081386195435768695563585471407256282408099088726067 : Int) * 792994525120065221228631447808050343487005816113222218369349582929731488565332848655418252979186371017240576033517317661560497061322457143435438168473600000000000 * 1047582303359 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P05LogY) * q11EdgeS004G028082P05LogP6) / ((1 : Rat) - (q11EdgeS004G028082P05LogY ^ 2))))) + ((q11EdgeS004G028082P05LogUp - q11EdgeS004G028082P05LogDown) / q11EdgeS004G028082P05LogDown)) = N3.frac (-38365999372271373090117349007102110077443858230633978072852503522664549278130337026129007324571412609366985898081386195435768695563585471407256282408099088726067) (792994525120065221228631447808050343487005816113222218369349582929731488565332848655418252979186371017240576033517317661560497061322457143435438168473600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G028082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (792994525120065221228631447808050343487005816113222218369349582929731488565332848655418252979186371017240576033517317661560497061322457143435438168473600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7744087159375636926060853982500491635615291172980685726263179520798159068020828600150568876749866904465240000327317555288676729114477120541361700864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-38365999372271373090117349007102110077443858230633978072852503522664549278130337026129007324571412609366985898081386195435768695563585471407256282408099088726067 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 792994525120065221228631447808050343487005816113222218369349582929731488565332848655418252979186371017240576033517317661560497061322457143435438168473600000000000) * (7744087159375636926060853982500491635615291172980685726263179520798159068020828600150568876749866904465240000327317555288676729114477120541361700864000000000000000000000 : Int) = (4993124217911860948786323908218474853243844309638644688174708823291726423819630098604628684540974200022485972600234861156948181823771987304335509585808032114006739890277 : Int) * 792994525120065221228631447808050343487005816113222218369349582929731488565332848655418252979186371017240576033517317661560497061322457143435438168473600000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P05LogY) * q11EdgeS004G028082P05LogP6) / ((1 : Rat) - (q11EdgeS004G028082P05LogY ^ 2))))) + ((q11EdgeS004G028082P05LogUp - q11EdgeS004G028082P05LogDown) / q11EdgeS004G028082P05LogDown)) + ((q11EdgeS004G028082P05LogK : Rat) * L2.hi)) = N3.frac (4993124217911860948786323908218474853243844309638644688174708823291726423819630098604628684540974200022485972600234861156948181823771987304335509585808032114006739890277) (7744087159375636926060853982500491635615291172980685726263179520798159068020828600150568876749866904465240000327317555288676729114477120541361700864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7744087159375636926060853982500491635615291172980685726263179520798159068020828600150568876749866904465240000327317555288676729114477120541361700864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (708927730735 : Int) * 7744087159375636926060853982500491635615291172980685726263179520798159068020828600150568876749866904465240000327317555288676729114477120541361700864000000000000000000000 ≤ (4993124217904468606271450938741341225673901129546589651049983571382194885100156361855858605378524307460707415853941859954075560084840168229333854013809872280466374283163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5686635508220867442554415407569116780381958151522015043131344282565682997127698368237443133083879846846271803641156262052934929159940198512234999434244396513415279935488 rfl
  have hInt115 : (4993124217904468606271450938741341225673901129546589651049983571382194885100156361855858605378524307460707415853941859954075560084840168229333854013809872280466374283163 : Int) * 1099511627776 < ((708927730735 : Int)+1) * 7744087159375636926060853982500491635615291172980685726263179520798159068020828600150568876749866904465240000327317555288676729114477120541361700864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2057451651154769483506438574931374855233333021458670683131835238232476070893130231913125743665987057618968196686161293235741799954536922029126701429755603486584720064511 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082P05LogY) * q11EdgeS004G028082P05LogP6) / ((1 : Rat) - (q11EdgeS004G028082P05LogY ^ 2))))) + ((q11EdgeS004G028082P05LogK : Rat) * L2.lo))) = N3.frac (708927730735) 1099511627776 := root129_rdn_cert (708927730735 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7744087159375636926060853982500491635615291172980685726263179520798159068020828600150568876749866904465240000327317555288676729114477120541361700864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((708927730737 : Int)-1) * 7744087159375636926060853982500491635615291172980685726263179520798159068020828600150568876749866904465240000327317555288676729114477120541361700864000000000000000000000 < (4993124217911860948786323908218474853243844309638644688174708823291726423819630098604628684540974200022485972600234861156948181823771987304335509585808032114006739890277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6070514900450938676159519885164602379612018372528101780688839188826062851828369473956534362971468512149635809720641042121906302681260025833470382022832986193495905533951 rfl
  have hInt119 : (4993124217911860948786323908218474853243844309638644688174708823291726423819630098604628684540974200022485972600234861156948181823771987304335509585808032114006739890277 : Int) * 1099511627776 ≤ (708927730737 : Int) * 7744087159375636926060853982500491635615291172980685726263179520798159068020828600150568876749866904465240000327317555288676729114477120541361700864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1673572258924698249901334097335889256003272800452583945574340331972096216192459126194034513778398392315604190606676513166770426433217094707891318841167013806504094466048 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P05LogY) * q11EdgeS004G028082P05LogP6) / ((1 : Rat) - (q11EdgeS004G028082P05LogY ^ 2))))) + ((q11EdgeS004G028082P05LogUp - q11EdgeS004G028082P05LogDown) / q11EdgeS004G028082P05LogDown)) + ((q11EdgeS004G028082P05LogK : Rat) * L2.hi))) = N3.frac (708927730737) 1099511627776 := root129_rup_cert (708927730737 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G028082P05LogPositive.lo = N3.frac (708927730735) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G028082P05LogPositive.hi = N3.frac (708927730737) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (708927730735 : Int) * 1099511627776 = (708927730735 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082P05LogY) * q11EdgeS004G028082P05LogP6) / ((1 : Rat) - (q11EdgeS004G028082P05LogY ^ 2))))) + ((q11EdgeS004G028082P05LogK : Rat) * L2.lo))) = q11EdgeS004G028082P05LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (708927730737 : Int) * 1099511627776 = (708927730737 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G028082P05LogY * q11EdgeS004G028082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P05LogY) * q11EdgeS004G028082P05LogP6) / ((1 : Rat) - (q11EdgeS004G028082P05LogY ^ 2))))) + ((q11EdgeS004G028082P05LogUp - q11EdgeS004G028082P05LogDown) / q11EdgeS004G028082P05LogDown)) + ((q11EdgeS004G028082P05LogK : Rat) * L2.hi))) = q11EdgeS004G028082P05LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G028082P05LogValue : QI := ⟨((708927730735 : Rat) / 1099511627776), ((708927730737 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G028082P05LogValue_exact : logI q11EdgeS004G028082P05LogArgument = q11EdgeS004G028082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G028082P05LogArgument q11EdgeS004G028082P05LogK q11EdgeS004G028082P05LogPositive q11EdgeS004G028082P05LogValue q11EdgeS004G028082P05LogK_exact q11EdgeS004G028082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P05LogArgument = N3.frac (18043746194452470220597223461242067560615929) (9469093113647809207343020134934861506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9469093113647809207343020134934861506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9469093113647809207343020134934861506249999 rfl
  have hInt7 : (0 : Int) * 9469093113647809207343020134934861506250000 < (18043746194452470220597223461242067560615929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18043746194452470220597223461242067560615928 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G028082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082P05LogPositive.lo = N3.frac (708927730735) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G028082P05LogPositive.hi = N3.frac (708927730737) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G028082P05LogValue.lo = N3.frac (708927730735) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G028082P05LogValue.hi = N3.frac (708927730737) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (708927730735 : Int) * 1099511627776 = (708927730735 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G028082P05LogPositive.lo = q11EdgeS004G028082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (708927730737 : Int) * 1099511627776 = (708927730737 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G028082P05LogPositive.hi = q11EdgeS004G028082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G028082P05AtanMagnitude : Rat := ((3236765675295849941173 : Rat) / 2750835174575000000000)
def q11EdgeS004G028082P05AtanReduced : Rat := ((2750835174575000000000 : Rat) / 3236765675295849941173)
def q11EdgeS004G028082P05AtanRatio : Rat := ((1293043672412450176481 : Rat) / 21199568224908399764692)
def q11EdgeS004G028082P05AtanDown : Rat := ((67063467423 : Rat) / 1099511627776)
def q11EdgeS004G028082P05AtanUp : Rat := ((2095733357 : Rat) / 34359738368)
def q11EdgeS004G028082P05AtanIndex : Nat := 3
theorem q11EdgeS004G028082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G028082P05AtanArgument = q11EdgeS004G028082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G028082P05AtanArgument = N3.frac (3236765675295849941173) (2750835174575000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2750835174575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2750835174574999999999 rfl
  have hInt5 : (0 : Int) * 2750835174575000000000 ≤ (3236765675295849941173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3236765675295849941173 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G028082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G028082P05AtanMagnitude = N3.frac (3236765675295849941173) (2750835174575000000000) := rfl
  have hInt8 : (2750835174575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2750835174575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3236765675295849941173 : Int) * 2750835174575000000000 = (3236765675295849941173 : Int) * 2750835174575000000000 := rfl
  have hBridge11 : q11EdgeS004G028082P05AtanArgument = q11EdgeS004G028082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G028082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G028082P05AtanMagnitude = q11EdgeS004G028082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G028082P05AtanMagnitude = N3.frac (3236765675295849941173) (2750835174575000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2750835174575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2750835174574999999999 rfl
  have hInt5 : (1 : Int) * 2750835174575000000000 < (3236765675295849941173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 485930500720849941172 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G028082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2750835174575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3236765675295849941173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3236765675295849941173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2750835174575000000000 * (3236765675295849941173 : Int) = (2750835174575000000000 : Int) * 1 * (3236765675295849941173 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G028082P05AtanMagnitude) = N3.frac (2750835174575000000000) (3236765675295849941173) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G028082P05AtanReduced = N3.frac (2750835174575000000000) (3236765675295849941173) := rfl
  have hInt14 : (3236765675295849941173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3236765675295849941173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2750835174575000000000 : Int) * 3236765675295849941173 = (2750835174575000000000 : Int) * 3236765675295849941173 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G028082P05AtanMagnitude) = q11EdgeS004G028082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G028082P05AtanIndex_exact : atIdx q11EdgeS004G028082P05AtanReduced = q11EdgeS004G028082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G028082P05AtanReduced = N3.frac (2750835174575000000000) (3236765675295849941173) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3236765675295849941173 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3236765675295849941172 rfl
  have hInt12 : (1 : Int) * 3236765675295849941173 ≤ (2750835174575000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18769915721304150058827 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (3236765675295849941173 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3236765675295849941172 rfl
  have hInt24 : (3 : Int) * 3236765675295849941173 ≤ (2750835174575000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12296384370712450176481 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (3236765675295849941173 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3236765675295849941172 rfl
  have hInt36 : (5 : Int) * 3236765675295849941173 ≤ (2750835174575000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5822853020120750294135 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G028082P05AtanIndex]
theorem q11EdgeS004G028082P05AtanRatio_exact : (q11EdgeS004G028082P05AtanReduced - (q11EdgeS004G028082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G028082P05AtanReduced * ((q11EdgeS004G028082P05AtanIndex : Rat) / 4)) = q11EdgeS004G028082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G028082P05AtanReduced = N3.frac (2750835174575000000000) (3236765675295849941173) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G028082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G028082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G028082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G028082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3236765675295849941173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12947062701183399764692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2750835174575000000000 : Int) * 4 - (3 : Int) * 3236765675295849941173) * (12947062701183399764692 : Int) = (1293043672412450176481 : Int) * 3236765675295849941173 * 4 := rfl
  have hBridge16 : (q11EdgeS004G028082P05AtanReduced - ((q11EdgeS004G028082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1293043672412450176481) (12947062701183399764692) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3236765675295849941173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3236765675295849941173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2750835174575000000000 : Int) * (3 : Int) * (3236765675295849941173 : Int) = (2063126380931250000000 : Int) * 3236765675295849941173 * 4 := rfl
  have hBridge22 : (q11EdgeS004G028082P05AtanReduced * ((q11EdgeS004G028082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (2063126380931250000000) (3236765675295849941173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3236765675295849941173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3236765675295849941173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3236765675295849941173 + (2063126380931250000000 : Int) * 1) * (3236765675295849941173 : Int) = (5299892056227099941173 : Int) * 1 * 3236765675295849941173 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G028082P05AtanReduced * ((q11EdgeS004G028082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5299892056227099941173) (3236765675295849941173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12947062701183399764692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3236765675295849941173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21199568224908399764692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5299892056227099941173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1293043672412450176481 : Int) * 3236765675295849941173 * (21199568224908399764692 : Int) = (1293043672412450176481 : Int) * 12947062701183399764692 * (5299892056227099941173 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G028082P05AtanReduced - ((q11EdgeS004G028082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082P05AtanReduced * ((q11EdgeS004G028082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1293043672412450176481) (21199568224908399764692) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G028082P05AtanRatio = N3.frac (1293043672412450176481) (21199568224908399764692) := rfl
  have hInt35 : (21199568224908399764692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (21199568224908399764692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1293043672412450176481 : Int) * 21199568224908399764692 = (1293043672412450176481 : Int) * 21199568224908399764692 := rfl
  have hBridge38 : ((q11EdgeS004G028082P05AtanReduced - ((q11EdgeS004G028082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082P05AtanReduced * ((q11EdgeS004G028082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G028082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G028082P05AtanDown_exact : rdn q11EdgeS004G028082P05AtanRatio = q11EdgeS004G028082P05AtanDown := by
  have hBridge1 : q11EdgeS004G028082P05AtanRatio = N3.frac (1293043672412450176481) (21199568224908399764692) := rfl
  have hInt2 : 0 < (21199568224908399764692 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (67063467423 : Int) * 21199568224908399764692 ≤ (1293043672412450176481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6859593612639973907540 rfl
  have hInt4 : (1293043672412450176481 : Int) * 1099511627776 < ((67063467423 : Int)+1) * 21199568224908399764692 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14339974612268425857151 rfl
  have hBridge5 : (rdn q11EdgeS004G028082P05AtanRatio) = N3.frac (67063467423) 1099511627776 := root129_rdn_cert (67063467423 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082P05AtanDown = N3.frac (67063467423) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67063467423 : Int) * 1099511627776 = (67063467423 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G028082P05AtanRatio) = q11EdgeS004G028082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G028082P05AtanUp_exact : rup q11EdgeS004G028082P05AtanRatio = q11EdgeS004G028082P05AtanUp := by
  have hBridge1 : q11EdgeS004G028082P05AtanRatio = N3.frac (1293043672412450176481) (21199568224908399764692) := rfl
  have hInt2 : 0 < (21199568224908399764692 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((67063467424 : Int)-1) * 21199568224908399764692 < (1293043672412450176481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6859593612639973907539 rfl
  have hInt4 : (1293043672412450176481 : Int) * 1099511627776 ≤ (67063467424 : Int) * 21199568224908399764692 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14339974612268425857152 rfl
  have hBridge5 : (rup q11EdgeS004G028082P05AtanRatio) = N3.frac (67063467424) 1099511627776 := root129_rup_cert (67063467424 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082P05AtanUp = N3.frac (2095733357) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67063467424 : Int) * 34359738368 = (2095733357 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G028082P05AtanRatio) = q11EdgeS004G028082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G028082P05AtanH0 : Rat := ((992936098086490246864868429868753180257297614622712105501307454415050124829033923364056354619329564149011466643391545615517 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G028082P05AtanH1 : Rat := ((820524251889861466077897639111008355325443800780154973296643932194081455974866689962863620212964201 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G028082P05AtanH2 : Rat := ((135686745481505743671324919389116480916599435264389520837367199579796560157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G028082P05AtanH3 : Rat := ((16030141727654428893405094242118613842902141528711 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G028082P05AtanH4 : Rat := ((13257706437795758881419575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G028082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082P05AtanP1 : Rat := ((4497508662795782260929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G028082P05AtanP2 : Rat := ((20227584171923105467821512740805271039943041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G028082P05AtanP3 : Rat := ((90973735040655016704931438932832993022504573028407662234359745089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G028082P05AtanP4 : Rat := ((409155161432234144339992085643097026456003012288489803468991269559455626733668524327681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G028082P05AtanP5 : Rat := ((1840178882969079809616585947393865347379346662340450339263834869453545345072298647633072457488747025839475649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G028082P05AtanP6 : Rat := ((8276220467247302433922842220566717367335390235179087065816089538416379009929092057417086482009822010855052898713433954181059617921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G028082P05AtanH6_exact : hsum (-q11EdgeS004G028082P05AtanDown ^ 2) 6 0 = q11EdgeS004G028082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G028082P05AtanDown = N3.frac (67063467423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67063467423 : Int) * (67063467423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4497508662795782260929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanDown) = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P05AtanDown ^ 2) = (q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanDown) := pow_two q11EdgeS004G028082P05AtanDown
  have hBridge8 : (q11EdgeS004G028082P05AtanDown ^ 2) = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P05AtanDown ^ 2)) = N3.frac (-4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G028082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G028082P05AtanH5_exact : hsum (-q11EdgeS004G028082P05AtanDown ^ 2) 5 1 = q11EdgeS004G028082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G028082P05AtanDown = N3.frac (67063467423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67063467423 : Int) * (67063467423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4497508662795782260929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanDown) = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P05AtanDown ^ 2) = (q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanDown) := pow_two q11EdgeS004G028082P05AtanDown
  have hBridge8 : (q11EdgeS004G028082P05AtanDown ^ 2) = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P05AtanDown ^ 2)) = N3.frac (-4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4497508662795782260929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P05AtanDown ^ 2)) * q11EdgeS004G028082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082P05AtanDown ^ 2)) * q11EdgeS004G028082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082P05AtanDown ^ 2)) * q11EdgeS004G028082P05AtanH6)) = q11EdgeS004G028082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P05AtanDown ^ 2) 5 0 q11EdgeS004G028082P05AtanH6 q11EdgeS004G028082P05AtanH5 q11EdgeS004G028082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c2f00e42a07bbe3a : q11EdgeS004G028082P05AtanH4 = N3.frac (13257706437795758881419575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G028082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P05AtanH4_exact : hsum (-q11EdgeS004G028082P05AtanDown ^ 2) 4 2 = q11EdgeS004G028082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G028082P05AtanDown = N3.frac (67063467423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67063467423 : Int) * (67063467423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4497508662795782260929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanDown) = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P05AtanDown ^ 2) = (q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanDown) := pow_two q11EdgeS004G028082P05AtanDown
  have hBridge8 : (q11EdgeS004G028082P05AtanDown ^ 2) = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P05AtanDown ^ 2)) = N3.frac (-4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P05AtanH4 = N3.frac (13257706437795758881419575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c2f00e42a07bbe3a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4497508662795782260929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4497508662795782260929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P05AtanDown ^ 2)) * q11EdgeS004G028082P05AtanH5) = N3.frac (-4497508662795782260929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4497508662795782260929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13257706437795758881419575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082P05AtanDown ^ 2)) * q11EdgeS004G028082P05AtanH5)) = N3.frac (13257706437795758881419575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13257706437795758881419575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13257706437795758881419575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082P05AtanDown ^ 2)) * q11EdgeS004G028082P05AtanH5)) = q11EdgeS004G028082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P05AtanDown ^ 2) 4 1 q11EdgeS004G028082P05AtanH5 q11EdgeS004G028082P05AtanH4 q11EdgeS004G028082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_accdc34214eb43fa : q11EdgeS004G028082P05AtanH3 = N3.frac (16030141727654428893405094242118613842902141528711) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G028082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P05AtanH3_exact : hsum (-q11EdgeS004G028082P05AtanDown ^ 2) 3 3 = q11EdgeS004G028082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G028082P05AtanDown = N3.frac (67063467423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67063467423 : Int) * (67063467423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4497508662795782260929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanDown) = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P05AtanDown ^ 2) = (q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanDown) := pow_two q11EdgeS004G028082P05AtanDown
  have hBridge8 : (q11EdgeS004G028082P05AtanDown ^ 2) = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P05AtanDown ^ 2)) = N3.frac (-4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P05AtanH3 = N3.frac (16030141727654428893405094242118613842902141528711) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_accdc34214eb43fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P05AtanH4 = N3.frac (13257706437795758881419575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c2f00e42a07bbe3a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4497508662795782260929 : Int) * (13257706437795758881419575 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-6625183283643315262205559680071339044730920575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P05AtanDown ^ 2)) * q11EdgeS004G028082P05AtanH4) = N3.frac (-6625183283643315262205559680071339044730920575) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-6625183283643315262205559680071339044730920575 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16030141727654428893405094242118613842902141528711 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082P05AtanDown ^ 2)) * q11EdgeS004G028082P05AtanH4)) = N3.frac (16030141727654428893405094242118613842902141528711) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16030141727654428893405094242118613842902141528711 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16030141727654428893405094242118613842902141528711 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082P05AtanDown ^ 2)) * q11EdgeS004G028082P05AtanH4)) = q11EdgeS004G028082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P05AtanDown ^ 2) 3 2 q11EdgeS004G028082P05AtanH4 q11EdgeS004G028082P05AtanH3 q11EdgeS004G028082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b698f8f67e621edf : q11EdgeS004G028082P05AtanH2 = N3.frac (135686745481505743671324919389116480916599435264389520837367199579796560157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G028082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P05AtanH2_exact : hsum (-q11EdgeS004G028082P05AtanDown ^ 2) 2 4 = q11EdgeS004G028082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G028082P05AtanDown = N3.frac (67063467423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67063467423 : Int) * (67063467423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4497508662795782260929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanDown) = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P05AtanDown ^ 2) = (q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanDown) := pow_two q11EdgeS004G028082P05AtanDown
  have hBridge8 : (q11EdgeS004G028082P05AtanDown ^ 2) = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P05AtanDown ^ 2)) = N3.frac (-4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P05AtanH2 = N3.frac (135686745481505743671324919389116480916599435264389520837367199579796560157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b698f8f67e621edf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P05AtanH3 = N3.frac (16030141727654428893405094242118613842902141528711) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_accdc34214eb43fa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4497508662795782260929 : Int) * (16030141727654428893405094242118613842902141528711 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-72095701285969941317797633617648960423364959006627787599295583947032519 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P05AtanDown ^ 2)) * q11EdgeS004G028082P05AtanH3) = N3.frac (-72095701285969941317797633617648960423364959006627787599295583947032519) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-72095701285969941317797633617648960423364959006627787599295583947032519 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135686745481505743671324919389116480916599435264389520837367199579796560157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082P05AtanDown ^ 2)) * q11EdgeS004G028082P05AtanH3)) = N3.frac (135686745481505743671324919389116480916599435264389520837367199579796560157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135686745481505743671324919389116480916599435264389520837367199579796560157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135686745481505743671324919389116480916599435264389520837367199579796560157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082P05AtanDown ^ 2)) * q11EdgeS004G028082P05AtanH3)) = q11EdgeS004G028082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P05AtanDown ^ 2) 2 3 q11EdgeS004G028082P05AtanH3 q11EdgeS004G028082P05AtanH2 q11EdgeS004G028082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_952c6ec4d08c6813 : q11EdgeS004G028082P05AtanH1 = N3.frac (820524251889861466077897639111008355325443800780154973296643932194081455974866689962863620212964201) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G028082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P05AtanH1_exact : hsum (-q11EdgeS004G028082P05AtanDown ^ 2) 1 5 = q11EdgeS004G028082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G028082P05AtanDown = N3.frac (67063467423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67063467423 : Int) * (67063467423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4497508662795782260929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanDown) = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P05AtanDown ^ 2) = (q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanDown) := pow_two q11EdgeS004G028082P05AtanDown
  have hBridge8 : (q11EdgeS004G028082P05AtanDown ^ 2) = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P05AtanDown ^ 2)) = N3.frac (-4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P05AtanH1 = N3.frac (820524251889861466077897639111008355325443800780154973296643932194081455974866689962863620212964201) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_952c6ec4d08c6813
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P05AtanH2 = N3.frac (135686745481505743671324919389116480916599435264389520837367199579796560157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b698f8f67e621edf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4497508662795782260929 : Int) * (135686745481505743671324919389116480916599435264389520837367199579796560157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-610252313229638548061905921423069598865813442385447710989028939157712816893307265325594419205853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P05AtanDown ^ 2)) * q11EdgeS004G028082P05AtanH2) = N3.frac (-610252313229638548061905921423069598865813442385447710989028939157712816893307265325594419205853) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-610252313229638548061905921423069598865813442385447710989028939157712816893307265325594419205853 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820524251889861466077897639111008355325443800780154973296643932194081455974866689962863620212964201 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082P05AtanDown ^ 2)) * q11EdgeS004G028082P05AtanH2)) = N3.frac (820524251889861466077897639111008355325443800780154973296643932194081455974866689962863620212964201) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820524251889861466077897639111008355325443800780154973296643932194081455974866689962863620212964201 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820524251889861466077897639111008355325443800780154973296643932194081455974866689962863620212964201 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082P05AtanDown ^ 2)) * q11EdgeS004G028082P05AtanH2)) = q11EdgeS004G028082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P05AtanDown ^ 2) 1 4 q11EdgeS004G028082P05AtanH2 q11EdgeS004G028082P05AtanH1 q11EdgeS004G028082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2cd0b92a5738fe8e : q11EdgeS004G028082P05AtanH0 = N3.frac (992936098086490246864868429868753180257297614622712105501307454415050124829033923364056354619329564149011466643391545615517) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G028082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P05AtanH0_exact : hsum (-q11EdgeS004G028082P05AtanDown ^ 2) 0 6 = q11EdgeS004G028082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G028082P05AtanDown = N3.frac (67063467423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67063467423 : Int) * (67063467423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4497508662795782260929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanDown) = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P05AtanDown ^ 2) = (q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanDown) := pow_two q11EdgeS004G028082P05AtanDown
  have hBridge8 : (q11EdgeS004G028082P05AtanDown ^ 2) = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P05AtanDown ^ 2)) = N3.frac (-4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P05AtanH0 = N3.frac (992936098086490246864868429868753180257297614622712105501307454415050124829033923364056354619329564149011466643391545615517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2cd0b92a5738fe8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P05AtanH1 = N3.frac (820524251889861466077897639111008355325443800780154973296643932194081455974866689962863620212964201) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_952c6ec4d08c6813
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4497508662795782260929 : Int) * (820524251889861466077897639111008355325443800780154973296643932194081455974866689962863620212964201 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1230104976969560152660451352406391359639115616538946938496397853099209647449936568357106393523500953811254566116239334243 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P05AtanDown ^ 2)) * q11EdgeS004G028082P05AtanH1) = N3.frac (-1230104976969560152660451352406391359639115616538946938496397853099209647449936568357106393523500953811254566116239334243) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1230104976969560152660451352406391359639115616538946938496397853099209647449936568357106393523500953811254566116239334243 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992936098086490246864868429868753180257297614622712105501307454415050124829033923364056354619329564149011466643391545615517 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082P05AtanDown ^ 2)) * q11EdgeS004G028082P05AtanH1)) = N3.frac (992936098086490246864868429868753180257297614622712105501307454415050124829033923364056354619329564149011466643391545615517) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992936098086490246864868429868753180257297614622712105501307454415050124829033923364056354619329564149011466643391545615517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992936098086490246864868429868753180257297614622712105501307454415050124829033923364056354619329564149011466643391545615517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082P05AtanDown ^ 2)) * q11EdgeS004G028082P05AtanH1)) = q11EdgeS004G028082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P05AtanDown ^ 2) 0 5 q11EdgeS004G028082P05AtanH1 q11EdgeS004G028082P05AtanH0 q11EdgeS004G028082P05AtanH1_exact hBridge33
theorem q11EdgeS004G028082P05AtanP0_exact : (q11EdgeS004G028082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G028082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G028082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8c35768c7d98aba7 : q11EdgeS004G028082P05AtanP1 = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G028082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P05AtanP1_exact : (q11EdgeS004G028082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G028082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G028082P05AtanP1 = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8c35768c7d98aba7
  have hBridge2 : q11EdgeS004G028082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082P05AtanDown = N3.frac (67063467423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67063467423 : Int) * (67063467423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4497508662795782260929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanDown) = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P05AtanDown ^ 2) = (q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanDown) := pow_two q11EdgeS004G028082P05AtanDown
  have hBridge10 : (q11EdgeS004G028082P05AtanDown ^ 2) = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4497508662795782260929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4497508662795782260929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P05AtanP0 * (q11EdgeS004G028082P05AtanDown ^ 2)) = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4497508662795782260929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4497508662795782260929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P05AtanP0 * (q11EdgeS004G028082P05AtanDown ^ 2)) = q11EdgeS004G028082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P05AtanDown ^ 2) 0 q11EdgeS004G028082P05AtanP0 q11EdgeS004G028082P05AtanP1 q11EdgeS004G028082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6e9fe3006c635ebd : q11EdgeS004G028082P05AtanP2 = N3.frac (20227584171923105467821512740805271039943041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G028082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P05AtanP2_exact : (q11EdgeS004G028082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G028082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G028082P05AtanP2 = N3.frac (20227584171923105467821512740805271039943041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6e9fe3006c635ebd
  have hBridge2 : q11EdgeS004G028082P05AtanP1 = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8c35768c7d98aba7
  have hBridge3 : q11EdgeS004G028082P05AtanDown = N3.frac (67063467423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67063467423 : Int) * (67063467423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4497508662795782260929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanDown) = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P05AtanDown ^ 2) = (q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanDown) := pow_two q11EdgeS004G028082P05AtanDown
  have hBridge10 : (q11EdgeS004G028082P05AtanDown ^ 2) = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4497508662795782260929 : Int) * (4497508662795782260929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (20227584171923105467821512740805271039943041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P05AtanP1 * (q11EdgeS004G028082P05AtanDown ^ 2)) = N3.frac (20227584171923105467821512740805271039943041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20227584171923105467821512740805271039943041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (20227584171923105467821512740805271039943041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P05AtanP1 * (q11EdgeS004G028082P05AtanDown ^ 2)) = q11EdgeS004G028082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P05AtanDown ^ 2) 1 q11EdgeS004G028082P05AtanP1 q11EdgeS004G028082P05AtanP2 q11EdgeS004G028082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_81d657ca3a85d25a : q11EdgeS004G028082P05AtanP3 = N3.frac (90973735040655016704931438932832993022504573028407662234359745089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G028082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P05AtanP3_exact : (q11EdgeS004G028082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G028082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G028082P05AtanP3 = N3.frac (90973735040655016704931438932832993022504573028407662234359745089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_81d657ca3a85d25a
  have hBridge2 : q11EdgeS004G028082P05AtanP2 = N3.frac (20227584171923105467821512740805271039943041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6e9fe3006c635ebd
  have hBridge3 : q11EdgeS004G028082P05AtanDown = N3.frac (67063467423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67063467423 : Int) * (67063467423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4497508662795782260929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanDown) = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P05AtanDown ^ 2) = (q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanDown) := pow_two q11EdgeS004G028082P05AtanDown
  have hBridge10 : (q11EdgeS004G028082P05AtanDown ^ 2) = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20227584171923105467821512740805271039943041 : Int) * (4497508662795782260929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (90973735040655016704931438932832993022504573028407662234359745089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P05AtanP2 * (q11EdgeS004G028082P05AtanDown ^ 2)) = N3.frac (90973735040655016704931438932832993022504573028407662234359745089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90973735040655016704931438932832993022504573028407662234359745089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (90973735040655016704931438932832993022504573028407662234359745089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P05AtanP2 * (q11EdgeS004G028082P05AtanDown ^ 2)) = q11EdgeS004G028082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P05AtanDown ^ 2) 2 q11EdgeS004G028082P05AtanP2 q11EdgeS004G028082P05AtanP3 q11EdgeS004G028082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5eda817dd433fd9d : q11EdgeS004G028082P05AtanP4 = N3.frac (409155161432234144339992085643097026456003012288489803468991269559455626733668524327681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G028082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P05AtanP4_exact : (q11EdgeS004G028082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G028082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G028082P05AtanP4 = N3.frac (409155161432234144339992085643097026456003012288489803468991269559455626733668524327681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5eda817dd433fd9d
  have hBridge2 : q11EdgeS004G028082P05AtanP3 = N3.frac (90973735040655016704931438932832993022504573028407662234359745089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_81d657ca3a85d25a
  have hBridge3 : q11EdgeS004G028082P05AtanDown = N3.frac (67063467423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67063467423 : Int) * (67063467423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4497508662795782260929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanDown) = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P05AtanDown ^ 2) = (q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanDown) := pow_two q11EdgeS004G028082P05AtanDown
  have hBridge10 : (q11EdgeS004G028082P05AtanDown ^ 2) = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (90973735040655016704931438932832993022504573028407662234359745089 : Int) * (4497508662795782260929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (409155161432234144339992085643097026456003012288489803468991269559455626733668524327681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P05AtanP3 * (q11EdgeS004G028082P05AtanDown ^ 2)) = N3.frac (409155161432234144339992085643097026456003012288489803468991269559455626733668524327681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (409155161432234144339992085643097026456003012288489803468991269559455626733668524327681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (409155161432234144339992085643097026456003012288489803468991269559455626733668524327681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P05AtanP3 * (q11EdgeS004G028082P05AtanDown ^ 2)) = q11EdgeS004G028082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P05AtanDown ^ 2) 3 q11EdgeS004G028082P05AtanP3 q11EdgeS004G028082P05AtanP4 q11EdgeS004G028082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_11b10aa3c1d10a8a : q11EdgeS004G028082P05AtanP5 = N3.frac (1840178882969079809616585947393865347379346662340450339263834869453545345072298647633072457488747025839475649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G028082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P05AtanP5_exact : (q11EdgeS004G028082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G028082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G028082P05AtanP5 = N3.frac (1840178882969079809616585947393865347379346662340450339263834869453545345072298647633072457488747025839475649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_11b10aa3c1d10a8a
  have hBridge2 : q11EdgeS004G028082P05AtanP4 = N3.frac (409155161432234144339992085643097026456003012288489803468991269559455626733668524327681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5eda817dd433fd9d
  have hBridge3 : q11EdgeS004G028082P05AtanDown = N3.frac (67063467423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67063467423 : Int) * (67063467423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4497508662795782260929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanDown) = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P05AtanDown ^ 2) = (q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanDown) := pow_two q11EdgeS004G028082P05AtanDown
  have hBridge10 : (q11EdgeS004G028082P05AtanDown ^ 2) = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (409155161432234144339992085643097026456003012288489803468991269559455626733668524327681 : Int) * (4497508662795782260929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1840178882969079809616585947393865347379346662340450339263834869453545345072298647633072457488747025839475649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P05AtanP4 * (q11EdgeS004G028082P05AtanDown ^ 2)) = N3.frac (1840178882969079809616585947393865347379346662340450339263834869453545345072298647633072457488747025839475649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1840178882969079809616585947393865347379346662340450339263834869453545345072298647633072457488747025839475649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1840178882969079809616585947393865347379346662340450339263834869453545345072298647633072457488747025839475649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P05AtanP4 * (q11EdgeS004G028082P05AtanDown ^ 2)) = q11EdgeS004G028082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P05AtanDown ^ 2) 4 q11EdgeS004G028082P05AtanP4 q11EdgeS004G028082P05AtanP5 q11EdgeS004G028082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_41ceb652acf309e7 : q11EdgeS004G028082P05AtanP6 = N3.frac (8276220467247302433922842220566717367335390235179087065816089538416379009929092057417086482009822010855052898713433954181059617921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G028082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P05AtanP6_exact : (q11EdgeS004G028082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G028082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G028082P05AtanP6 = N3.frac (8276220467247302433922842220566717367335390235179087065816089538416379009929092057417086482009822010855052898713433954181059617921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_41ceb652acf309e7
  have hBridge2 : q11EdgeS004G028082P05AtanP5 = N3.frac (1840178882969079809616585947393865347379346662340450339263834869453545345072298647633072457488747025839475649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_11b10aa3c1d10a8a
  have hBridge3 : q11EdgeS004G028082P05AtanDown = N3.frac (67063467423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67063467423 : Int) * (67063467423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4497508662795782260929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanDown) = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P05AtanDown ^ 2) = (q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanDown) := pow_two q11EdgeS004G028082P05AtanDown
  have hBridge10 : (q11EdgeS004G028082P05AtanDown ^ 2) = N3.frac (4497508662795782260929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1840178882969079809616585947393865347379346662340450339263834869453545345072298647633072457488747025839475649 : Int) * (4497508662795782260929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8276220467247302433922842220566717367335390235179087065816089538416379009929092057417086482009822010855052898713433954181059617921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P05AtanP5 * (q11EdgeS004G028082P05AtanDown ^ 2)) = N3.frac (8276220467247302433922842220566717367335390235179087065816089538416379009929092057417086482009822010855052898713433954181059617921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8276220467247302433922842220566717367335390235179087065816089538416379009929092057417086482009822010855052898713433954181059617921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8276220467247302433922842220566717367335390235179087065816089538416379009929092057417086482009822010855052898713433954181059617921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P05AtanP5 * (q11EdgeS004G028082P05AtanDown ^ 2)) = q11EdgeS004G028082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P05AtanDown ^ 2) 5 q11EdgeS004G028082P05AtanP5 q11EdgeS004G028082P05AtanP6 q11EdgeS004G028082P05AtanP5_exact hBridge19
def q11EdgeS004G028082P05AtanSeries : QI := ⟨((1046526691433278573239994596702373208004299367883168130185492999926033808929530379789082938915945683363380698028700263961974224257884842567001361186915794835553 : Rat) / (5005 * 2 ^ 520)), ((1046526691448903352108998239740523153889531468243113550895387041518344676625698170347090237185155039479508578920673170827005049219250940671622273205547852605343 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G028082P05AtanShifted : QI := ⟨((1154073020795545244101899448945724280288550177515184577994714170727297821368051157688387712919485302970837866137579118290385594365853574300537670970107890686618727685481824401 : Rat) / (477313995361328125 * 2 ^ 520)), ((1154073020797035339134227367874121153447670194291235775736805426242484082495826105366440531225994510733228440248824101666780010124045949383684606413375841571526542331802025839 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G028082P05AtanPositive : QI := ⟨((1419412865698575430862769146333145341766711229478978286250725943387806712413585189367849018518437417209735651528715131045467680482590950105993590473136929999971782082880864401 : Rat) / (477313995361328125 * 2 ^ 520)), ((1419412865700065525903288725257802309955539253471340550871239345623215743177042073694562411650449323045721609046005689575132190167812544266841092100910959080995551369493479279 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G028082P05AtanValue : QI := ⟨((476295693169 : Rat) / 549755813888), ((238147846585 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_dda10efc2f64417d : q11EdgeS004G028082P05AtanSeries.lo = N3.frac (1046526691433278573239994596702373208004299367883168130185492999926033808929530379789082938915945683363380698028700263961974224257884842567001361186915794835553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b8d52094a9f2895 : q11EdgeS004G028082P05AtanSeries.hi = N3.frac (1046526691448903352108998239740523153889531468243113550895387041518344676625698170347090237185155039479508578920673170827005049219250940671622273205547852605343) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P05AtanSeries_exact : atser q11EdgeS004G028082P05AtanRatio = q11EdgeS004G028082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G028082P05AtanRatio q11EdgeS004G028082P05AtanDown q11EdgeS004G028082P05AtanUp q11EdgeS004G028082P05AtanH0 q11EdgeS004G028082P05AtanP6 q11EdgeS004G028082P05AtanSeries
    q11EdgeS004G028082P05AtanDown_exact q11EdgeS004G028082P05AtanUp_exact q11EdgeS004G028082P05AtanH0_exact q11EdgeS004G028082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P05AtanDown = N3.frac (67063467423) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G028082P05AtanUp = N3.frac (2095733357) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G028082P05AtanH0 = N3.frac (992936098086490246864868429868753180257297614622712105501307454415050124829033923364056354619329564149011466643391545615517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2cd0b92a5738fe8e
  have hBridge7 : q11EdgeS004G028082P05AtanP6 = N3.frac (8276220467247302433922842220566717367335390235179087065816089538416379009929092057417086482009822010855052898713433954181059617921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_41ceb652acf309e7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (67063467423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67063467423 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G028082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (67063467423 : Int) * (992936098086490246864868429868753180257297614622712105501307454415050124829033923364056354619329564149011466643391545615517 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (66589737667144071307029331829684289069812925336265861723194671553070771567383999964087271907149543791408019210892540077619842812802691 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanH0) = N3.frac (66589737667144071307029331829684289069812925336265861723194671553070771567383999964087271907149543791408019210892540077619842812802691) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (67063467423 : Int) * (8276220467247302433922842220566717367335390235179087065816089538416379009929092057417086482009822010855052898713433954181059617921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (555032041690805305262013139354545030762345267351925014009237977668837940742000658732558824809839373991006192447810096598683566330065810487583 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanP6) = N3.frac (555032041690805305262013139354545030762345267351925014009237977668837940742000658732558824809839373991006192447810096598683566330065810487583) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (555032041690805305262013139354545030762345267351925014009237977668837940742000658732558824809839373991006192447810096598683566330065810487583 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (555032041690805305262013139354545030762345267351925014009237977668837940742000658732558824809839373991006192447810096598683566330065810487583 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanP6) / (13 : Rat)) = N3.frac (555032041690805305262013139354545030762345267351925014009237977668837940742000658732558824809839373991006192447810096598683566330065810487583) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((66589737667144071307029331829684289069812925336265861723194671553070771567383999964087271907149543791408019210892540077619842812802691 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (555032041690805305262013139354545030762345267351925014009237977668837940742000658732558824809839373991006192447810096598683566330065810487583 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1046526691433278573239994596702373208004299367883168130185492999926033808929530379789082938915945683363380698028700263961974224257884842567001361186915794835553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanH0) - ((q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanP6) / (13 : Rat))) = N3.frac (1046526691433278573239994596702373208004299367883168130185492999926033808929530379789082938915945683363380698028700263961974224257884842567001361186915794835553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((66589737667144071307029331829684289069812925336265861723194671553070771567383999964087271907149543791408019210892540077619842812802691 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (555032041690805305262013139354545030762345267351925014009237977668837940742000658732558824809839373991006192447810096598683566330065810487583 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1046526691433279000614666698622458259754416670882841817191348860908294596042773184794297310256452907433675801605018237036742409071659223553347435337589870274463 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanH0) + ((q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanP6) / (13 : Rat))) = N3.frac (1046526691433279000614666698622458259754416670882841817191348860908294596042773184794297310256452907433675801605018237036742409071659223553347435337589870274463) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2095733357 : Int) * 1099511627776 - (67063467423 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G028082P05AtanUp - q11EdgeS004G028082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1046526691433279000614666698622458259754416670882841817191348860908294596042773184794297310256452907433675801605018237036742409071659223553347435337589870274463 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1046526691448903352108998239740523153889531468243113550895387041518344676625698170347090237185155039479508578920673170827005049219250940671622273205547852605343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanH0) + ((q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G028082P05AtanUp - q11EdgeS004G028082P05AtanDown)) = N3.frac (1046526691448903352108998239740523153889531468243113550895387041518344676625698170347090237185155039479508578920673170827005049219250940671622273205547852605343) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G028082P05AtanSeries.lo = N3.frac (1046526691433278573239994596702373208004299367883168130185492999926033808929530379789082938915945683363380698028700263961974224257884842567001361186915794835553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dda10efc2f64417d
  have hBridge52 : q11EdgeS004G028082P05AtanSeries.hi = N3.frac (1046526691448903352108998239740523153889531468243113550895387041518344676625698170347090237185155039479508578920673170827005049219250940671622273205547852605343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b8d52094a9f2895
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1046526691433278573239994596702373208004299367883168130185492999926033808929530379789082938915945683363380698028700263961974224257884842567001361186915794835553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1046526691433278573239994596702373208004299367883168130185492999926033808929530379789082938915945683363380698028700263961974224257884842567001361186915794835553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanH0) - ((q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanP6) / (13 : Rat))) = q11EdgeS004G028082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1046526691448903352108998239740523153889531468243113550895387041518344676625698170347090237185155039479508578920673170827005049219250940671622273205547852605343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1046526691448903352108998239740523153889531468243113550895387041518344676625698170347090237185155039479508578920673170827005049219250940671622273205547852605343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanH0) + ((q11EdgeS004G028082P05AtanDown * q11EdgeS004G028082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G028082P05AtanUp - q11EdgeS004G028082P05AtanDown)) = q11EdgeS004G028082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_237dbf32c60a1721 : q11EdgeS004G028082P05AtanShifted.lo = N3.frac (1154073020795545244101899448945724280288550177515184577994714170727297821368051157688387712919485302970837866137579118290385594365853574300537670970107890686618727685481824401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f897361e95e753ab : q11EdgeS004G028082P05AtanShifted.hi = N3.frac (1154073020797035339134227367874121153447670194291235775736805426242484082495826105366440531225994510733228440248824101666780010124045949383684606413375841571526542331802025839) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P05AtanShifted_exact : atanS q11EdgeS004G028082P05AtanReduced = q11EdgeS004G028082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G028082P05AtanReduced q11EdgeS004G028082P05AtanRatio q11EdgeS004G028082P05AtanIndex q11EdgeS004G028082P05AtanSeries q11EdgeS004G028082P05AtanShifted
    q11EdgeS004G028082P05AtanIndex_exact q11EdgeS004G028082P05AtanRatio_exact q11EdgeS004G028082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G028082P05AtanSeries.lo = N3.frac (1046526691433278573239994596702373208004299367883168130185492999926033808929530379789082938915945683363380698028700263961974224257884842567001361186915794835553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dda10efc2f64417d
  have hBridge9 : q11EdgeS004G028082P05AtanSeries.hi = N3.frac (1046526691448903352108998239740523153889531468243113550895387041518344676625698170347090237185155039479508578920673170827005049219250940671622273205547852605343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b8d52094a9f2895
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1046526691433278573239994596702373208004299367883168130185492999926033808929530379789082938915945683363380698028700263961974224257884842567001361186915794835553 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1154073020795545244101899448945724280288550177515184577994714170727297821368051157688387712919485302970837866137579118290385594365853574300537670970107890686618727685481824401 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G028082P05AtanSeries.lo) = N3.frac (1154073020795545244101899448945724280288550177515184577994714170727297821368051157688387712919485302970837866137579118290385594365853574300537670970107890686618727685481824401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1046526691448903352108998239740523153889531468243113550895387041518344676625698170347090237185155039479508578920673170827005049219250940671622273205547852605343 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1154073020797035339134227367874121153447670194291235775736805426242484082495826105366440531225994510733228440248824101666780010124045949383684606413375841571526542331802025839 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G028082P05AtanSeries.hi) = N3.frac (1154073020797035339134227367874121153447670194291235775736805426242484082495826105366440531225994510733228440248824101666780010124045949383684606413375841571526542331802025839) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G028082P05AtanShifted.lo = N3.frac (1154073020795545244101899448945724280288550177515184577994714170727297821368051157688387712919485302970837866137579118290385594365853574300537670970107890686618727685481824401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_237dbf32c60a1721
  have hBridge21 : q11EdgeS004G028082P05AtanShifted.hi = N3.frac (1154073020797035339134227367874121153447670194291235775736805426242484082495826105366440531225994510733228440248824101666780010124045949383684606413375841571526542331802025839) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f897361e95e753ab
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1154073020795545244101899448945724280288550177515184577994714170727297821368051157688387712919485302970837866137579118290385594365853574300537670970107890686618727685481824401 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1154073020795545244101899448945724280288550177515184577994714170727297821368051157688387712919485302970837866137579118290385594365853574300537670970107890686618727685481824401 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G028082P05AtanSeries.lo) = q11EdgeS004G028082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1154073020797035339134227367874121153447670194291235775736805426242484082495826105366440531225994510733228440248824101666780010124045949383684606413375841571526542331802025839 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1154073020797035339134227367874121153447670194291235775736805426242484082495826105366440531225994510733228440248824101666780010124045949383684606413375841571526542331802025839 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G028082P05AtanSeries.hi) = q11EdgeS004G028082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G028082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_71213b679208e585 : q11EdgeS004G028082P05AtanPositive.lo = N3.frac (1419412865698575430862769146333145341766711229478978286250725943387806712413585189367849018518437417209735651528715131045467680482590950105993590473136929999971782082880864401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0172d88ec4f6e025 : q11EdgeS004G028082P05AtanPositive.hi = N3.frac (1419412865700065525903288725257802309955539253471340550871239345623215743177042073694562411650449323045721609046005689575132190167812544266841092100910959080995551369493479279) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P05AtanPositive_exact : atanP q11EdgeS004G028082P05AtanMagnitude = q11EdgeS004G028082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G028082P05AtanMagnitude q11EdgeS004G028082P05AtanReduced q11EdgeS004G028082P05AtanShifted q11EdgeS004G028082P05AtanPositive
    q11EdgeS004G028082P05AtanReduced_exact q11EdgeS004G028082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P05AtanMagnitude = N3.frac (3236765675295849941173) (2750835174575000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2750835174575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2750835174574999999999 rfl
  have hInt7 : (1 : Int) * 2750835174575000000000 < (3236765675295849941173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 485930500720849941172 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G028082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G028082P05AtanShifted.lo = N3.frac (1154073020795545244101899448945724280288550177515184577994714170727297821368051157688387712919485302970837866137579118290385594365853574300537670970107890686618727685481824401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_237dbf32c60a1721
  have hBridge24 : q11EdgeS004G028082P05AtanShifted.hi = N3.frac (1154073020797035339134227367874121153447670194291235775736805426242484082495826105366440531225994510733228440248824101666780010124045949383684606413375841571526542331802025839) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f897361e95e753ab
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1154073020797035339134227367874121153447670194291235775736805426242484082495826105366440531225994510733228440248824101666780010124045949383684606413375841571526542331802025839 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1419412865698575430862769146333145341766711229478978286250725943387806712413585189367849018518437417209735651528715131045467680482590950105993590473136929999971782082880864401 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G028082P05AtanShifted.hi) = N3.frac (1419412865698575430862769146333145341766711229478978286250725943387806712413585189367849018518437417209735651528715131045467680482590950105993590473136929999971782082880864401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1154073020795545244101899448945724280288550177515184577994714170727297821368051157688387712919485302970837866137579118290385594365853574300537670970107890686618727685481824401 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1419412865700065525903288725257802309955539253471340550871239345623215743177042073694562411650449323045721609046005689575132190167812544266841092100910959080995551369493479279 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G028082P05AtanShifted.lo) = N3.frac (1419412865700065525903288725257802309955539253471340550871239345623215743177042073694562411650449323045721609046005689575132190167812544266841092100910959080995551369493479279) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G028082P05AtanPositive.lo = N3.frac (1419412865698575430862769146333145341766711229478978286250725943387806712413585189367849018518437417209735651528715131045467680482590950105993590473136929999971782082880864401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71213b679208e585
  have hBridge46 : q11EdgeS004G028082P05AtanPositive.hi = N3.frac (1419412865700065525903288725257802309955539253471340550871239345623215743177042073694562411650449323045721609046005689575132190167812544266841092100910959080995551369493479279) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0172d88ec4f6e025
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (1419412865698575430862769146333145341766711229478978286250725943387806712413585189367849018518437417209735651528715131045467680482590950105993590473136929999971782082880864401 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1419412865698575430862769146333145341766711229478978286250725943387806712413585189367849018518437417209735651528715131045467680482590950105993590473136929999971782082880864401 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G028082P05AtanShifted.hi) = q11EdgeS004G028082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1419412865700065525903288725257802309955539253471340550871239345623215743177042073694562411650449323045721609046005689575132190167812544266841092100910959080995551369493479279 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1419412865700065525903288725257802309955539253471340550871239345623215743177042073694562411650449323045721609046005689575132190167812544266841092100910959080995551369493479279 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G028082P05AtanShifted.lo) = q11EdgeS004G028082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G028082P05AtanValue_exact : atanI q11EdgeS004G028082P05AtanArgument = q11EdgeS004G028082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G028082P05AtanArgument q11EdgeS004G028082P05AtanMagnitude q11EdgeS004G028082P05AtanPositive q11EdgeS004G028082P05AtanValue
    q11EdgeS004G028082P05AtanMagnitude_exact q11EdgeS004G028082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P05AtanArgument = N3.frac (3236765675295849941173) (2750835174575000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2750835174575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2750835174574999999999 rfl
  have hInt7 : (0 : Int) * 2750835174575000000000 ≤ (3236765675295849941173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3236765675295849941173 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G028082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082P05AtanPositive.lo = N3.frac (1419412865698575430862769146333145341766711229478978286250725943387806712413585189367849018518437417209735651528715131045467680482590950105993590473136929999971782082880864401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71213b679208e585
  have hBridge10 : q11EdgeS004G028082P05AtanPositive.hi = N3.frac (1419412865700065525903288725257802309955539253471340550871239345623215743177042073694562411650449323045721609046005689575132190167812544266841092100910959080995551369493479279) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0172d88ec4f6e025
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (952591386338 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (1419412865698575430862769146333145341766711229478978286250725943387806712413585189367849018518437417209735651528715131045467680482590950105993590473136929999971782082880864401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1049583436809074254653087514311135130760102399241117241547261630400638160755236622692131331436560586149794329543305445379015855901116835646665402515625208015890961025441202176 rfl
  have hInt13 : (1419412865698575430862769146333145341766711229478978286250725943387806712413585189367849018518437417209735651528715131045467680482590950105993590473136929999971782082880864401 : Int) * 1099511627776 < ((952591386338 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 588748562442944751288513928951078244924326944803436685589125699331476804345302992026945349772554444504224455862538370161097381000098803576525525542857479984109038974558797823 rfl
  have hBridge14 : (rdn q11EdgeS004G028082P05AtanPositive.lo) = N3.frac (952591386338) 1099511627776 := root129_rdn_cert (952591386338 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((952591386340 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1419412865700065525903288725257802309955539253471340550871239345623215743177042073694562411650449323045721609046005689575132190167812544266841092100910959080995551369493479279 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1049628261099682148959172826768272952643488819574909127089294860567462098512681690771684089764399783209901218245087857013814986058994478880106840831548480886401430671016853503 rfl
  have hInt17 : (1419412865700065525903288725257802309955539253471340550871239345623215743177042073694562411650449323045721609046005689575132190167812544266841092100910959080995551369493479279 : Int) * 1099511627776 ≤ (952591386340 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 588703738152336856982428616493940423040940524469644800047092469164652866587857923947392591444715247444117567160755958526298250842221160343084087226934207113598569328983146496 rfl
  have hBridge18 : (rup q11EdgeS004G028082P05AtanPositive.hi) = N3.frac (952591386340) 1099511627776 := root129_rup_cert (952591386340 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G028082P05AtanValue.lo = N3.frac (476295693169) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G028082P05AtanValue.hi = N3.frac (238147846585) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (952591386338 : Int) * 549755813888 = (476295693169 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G028082P05AtanPositive.lo) = q11EdgeS004G028082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (952591386340 : Int) * 274877906944 = (238147846585 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G028082P05AtanPositive.hi) = q11EdgeS004G028082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G028082P05 : EV := ⟨⟨((16969778099 : Rat) / 274877906944), ((4242444525 : Rat) / 68719476736)⟩, ⟨((708927730735 : Rat) / 2199023255552), ((708927730737 : Rat) / 2199023255552)⟩, ⟨((476295693169 : Rat) / 549755813888), ((238147846585 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G028082P05AtU_exact : edge q11EdgeS004G028082P05U q11EdgeS004G028082Y = q11EdgeS004G028082P05 := by
  refine q11Edge082_exact q11EdgeS004G028082P05U q11EdgeS004G028082Y q11EdgeS004G028082P05LogArgument q11EdgeS004G028082P05AtanArgument q11EdgeS004G028082P05LogValue q11EdgeS004G028082P05AtanValue q11EdgeS004G028082P05
    q11EdgeS004G028082P05LogArgument_exact q11EdgeS004G028082P05AtanArgument_exact q11EdgeS004G028082P05LogValue_exact q11EdgeS004G028082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P05U = N3.frac (3236765675295849941173) (3077189157924453822500) := rfl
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
  have hInt18 : (0 : Int) * 3077189157924453822500 ≤ (3236765675295849941173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3236765675295849941173 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G028082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1230875663169781529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1230875663169781528 rfl
  have hInt22 : (0 : Int) * 1230875663169781529 ≤ (1100334069830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1100334069830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G028082P05LogValue.lo = N3.frac (708927730735) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G028082P05LogValue.hi = N3.frac (708927730737) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (708927730735 : Int) * (2199023255552 : Int) = (708927730735 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P05LogValue.lo) = N3.frac (708927730735) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (708927730737 : Int) * (2199023255552 : Int) = (708927730737 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P05LogValue.hi) = N3.frac (708927730737) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G028082P05AtanValue.lo = N3.frac (476295693169) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G028082P05AtanValue.hi = N3.frac (238147846585) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((708927730735 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1490095524817 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1490095524817) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3077189157924453822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6766810520008349904025440747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3236765675295849941173 : Int) * (-1490095524817 : Int) * (6766810520008349904025440747520000 : Int) = (-4823090047639620929834260011590341 : Int) * 3077189157924453822500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4823090047639620929834260011590341) (6766810520008349904025440747520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5286570718756523362519875584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1100334069830000000 : Int) * (476295693169 : Int) * (5286570718756523362519875584 : Int) = (4094409207087083593681796875 : Int) * 1230875663169781529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G028082Y * q11EdgeS004G028082P05AtanValue.lo) = N3.frac (4094409207087083593681796875) (5286570718756523362519875584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6766810520008349904025440747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5286570718756523362519875584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6766810520008349904025440747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4823090047639620929834260011590341 : Int) * 5286570718756523362519875584 + (4094409207087083593681796875 : Int) * 6766810520008349904025440747520000) * (6766810520008349904025440747520000 : Int) = (417753737431846070078439988409659 : Int) * 6766810520008349904025440747520000 * 5286570718756523362519875584 := rfl
  have hBridge57 : ((q11EdgeS004G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P05AtanValue.lo)) = N3.frac (417753737431846070078439988409659) (6766810520008349904025440747520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((708927730737 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1490095524815 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1490095524815) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3077189157924453822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1353362104001669980805088149504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3236765675295849941173 : Int) * (-1490095524815 : Int) * (1353362104001669980805088149504000 : Int) = (-964618009526629479696733662341599 : Int) * 3077189157924453822500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P05LogValue.hi) - (1 : Rat))) = N3.frac (-964618009526629479696733662341599) (1353362104001669980805088149504000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2643285359378261681259937792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1100334069830000000 : Int) * (238147846585 : Int) * (2643285359378261681259937792 : Int) = (2047204603547839976801171875 : Int) * 1230875663169781529 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G028082Y * q11EdgeS004G028082P05AtanValue.hi) = N3.frac (2047204603547839976801171875) (2643285359378261681259937792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1353362104001669980805088149504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2643285359378261681259937792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1353362104001669980805088149504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-964618009526629479696733662341599 : Int) * 2643285359378261681259937792 + (2047204603547839976801171875 : Int) * 1353362104001669980805088149504000) * (1353362104001669980805088149504000 : Int) = (83550747489864588425466337658401 : Int) * 1353362104001669980805088149504000 * 2643285359378261681259937792 := rfl
  have hBridge77 : ((q11EdgeS004G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P05AtanValue.hi)) = N3.frac (83550747489864588425466337658401) (1353362104001669980805088149504000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6766810520008349904025440747520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (67879112396 : Int) * 6766810520008349904025440747520000 ≤ (417753737431846070078439988409659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3114784378775414314686402353168384 rfl
  have hInt80 : (417753737431846070078439988409659 : Int) * 1099511627776 < ((67879112396 : Int)+1) * 6766810520008349904025440747520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3652026141232935589339038394351615 rfl
  have hBridge81 : (rdn ((q11EdgeS004G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P05AtanValue.lo))) = N3.frac (67879112396) 1099511627776 := root129_rdn_cert (67879112396 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1353362104001669980805088149504000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((67879112400 : Int)-1) * 1353362104001669980805088149504000 < (83550747489864588425466337658401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406075370732030759396799651250175 rfl
  have hInt84 : (83550747489864588425466337658401 : Int) * 1099511627776 ≤ (67879112400 : Int) * 1353362104001669980805088149504000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 947286733269639221408288498253824 rfl
  have hBridge85 : (rup ((q11EdgeS004G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P05AtanValue.hi))) = N3.frac (67879112400) 1099511627776 := root129_rup_cert (67879112400 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G028082P05.g.lo = N3.frac (16969778099) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (67879112396 : Int) * 274877906944 = (16969778099 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P05AtanValue.lo))) = q11EdgeS004G028082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G028082P05.g.hi = N3.frac (4242444525) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (67879112400 : Int) * 68719476736 = (4242444525 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P05AtanValue.hi))) = q11EdgeS004G028082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G028082P05.l.lo = N3.frac (708927730735) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (708927730735 : Int) * 2199023255552 = (708927730735 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P05LogValue.lo) = q11EdgeS004G028082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G028082P05.l.hi = N3.frac (708927730737) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (708927730737 : Int) * 2199023255552 = (708927730737 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P05LogValue.hi) = q11EdgeS004G028082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G028082P05.a.lo = N3.frac (476295693169) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (476295693169 : Int) * 549755813888 = (476295693169 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G028082P05AtanValue.lo = q11EdgeS004G028082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G028082P05.a.hi = N3.frac (238147846585) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (238147846585 : Int) * 274877906944 = (238147846585 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G028082P05AtanValue.hi = q11EdgeS004G028082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G028082P05_exact : edge (q11EdgeS004G028082X - pinnedEdge 5) q11EdgeS004G028082Y = q11EdgeS004G028082P05 := by
  rw [q11EdgeS004G028082P05U_exact]
  exact q11EdgeS004G028082P05AtU_exact

end Li2Lean.P0.Q11Data
end
