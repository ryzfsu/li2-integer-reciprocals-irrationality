/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G017.Coordinates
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
def q11EdgeS003G017082F01U : Rat := ((19642597854911081164109 : Rat) / 5081936475708313205000)
def q11EdgeS003G017082F01LogArgument : Rat := ((387980065851067233546427099331766210589763881 : Rat) / 25826078343134631049929012346377372025000000)
def q11EdgeS003G017082F01AtanArgument : Rat := ((19642597854911081164109 : Rat) / 1465747372950000000000)
theorem q11EdgeS003G017082F01U_exact : q11EdgeS003G017082X + frequencyEdge 1 = q11EdgeS003G017082F01U := by
  have hBridge1 : q11EdgeS003G017082X = N3.frac (12019693141348611356609) (5081936475708313205000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019693141348611356609 : Int) * 2 + (3 : Int) * 5081936475708313205000) * (5081936475708313205000 : Int) = (19642597854911081164109 : Int) * 5081936475708313205000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G017082X + frequencyEdge 1) = N3.frac (19642597854911081164109) (5081936475708313205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G017082F01U = N3.frac (19642597854911081164109) (5081936475708313205000) := rfl
  have hInt9 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19642597854911081164109 : Int) * 5081936475708313205000 = (19642597854911081164109 : Int) * 5081936475708313205000 := rfl
  have hBridge12 : (q11EdgeS003G017082X + frequencyEdge 1) = q11EdgeS003G017082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G017082F01LogArgument_exact : q11EdgeS003G017082F01U ^ 2 + q11EdgeS003G017082Y ^ 2 = q11EdgeS003G017082F01LogArgument := by
  have hBridge1 : q11EdgeS003G017082F01U = N3.frac (19642597854911081164109) (5081936475708313205000) := rfl
  have hInt2 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19642597854911081164109 : Int) * (19642597854911081164109 : Int) * (25826078343134631049929012346377372025000000 : Int) = (385831650489757407154724599331766210589763881 : Int) * 5081936475708313205000 * 5081936475708313205000 := rfl
  have hBridge6 : (q11EdgeS003G017082F01U * q11EdgeS003G017082F01U) = N3.frac (385831650489757407154724599331766210589763881) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F01U ^ 2) = (q11EdgeS003G017082F01U * q11EdgeS003G017082F01U) := pow_two q11EdgeS003G017082F01U
  have hBridge8 : (q11EdgeS003G017082F01U ^ 2) = N3.frac (385831650489757407154724599331766210589763881) (25826078343134631049929012346377372025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
  have hInt10 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1033043133725385241997160493855094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (293149474590000000 : Int) * (293149474590000000 : Int) * (1033043133725385241997160493855094881 : Int) = (85936614452393055668100000000000000 : Int) * 1016387295141662641 * 1016387295141662641 := rfl
  have hBridge14 : (q11EdgeS003G017082Y * q11EdgeS003G017082Y) = N3.frac (85936614452393055668100000000000000) (1033043133725385241997160493855094881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G017082Y ^ 2) = (q11EdgeS003G017082Y * q11EdgeS003G017082Y) := pow_two q11EdgeS003G017082Y
  have hBridge16 : (q11EdgeS003G017082Y ^ 2) = N3.frac (85936614452393055668100000000000000) (1033043133725385241997160493855094881) := hBridge15.trans hBridge14
  have hInt17 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1033043133725385241997160493855094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((385831650489757407154724599331766210589763881 : Int) * 1033043133725385241997160493855094881 + (85936614452393055668100000000000000 : Int) * 25826078343134631049929012346377372025000000) * (25826078343134631049929012346377372025000000 : Int) = (387980065851067233546427099331766210589763881 : Int) * 25826078343134631049929012346377372025000000 * 1033043133725385241997160493855094881 := rfl
  have hBridge21 : ((q11EdgeS003G017082F01U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = N3.frac (387980065851067233546427099331766210589763881) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G017082F01LogArgument = N3.frac (387980065851067233546427099331766210589763881) (25826078343134631049929012346377372025000000) := rfl
  have hInt23 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (387980065851067233546427099331766210589763881 : Int) * 25826078343134631049929012346377372025000000 = (387980065851067233546427099331766210589763881 : Int) * 25826078343134631049929012346377372025000000 := rfl
  have hBridge26 : ((q11EdgeS003G017082F01U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = q11EdgeS003G017082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G017082F01AtanArgument_exact : q11EdgeS003G017082F01U / q11EdgeS003G017082Y = q11EdgeS003G017082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G017082F01U = N3.frac (19642597854911081164109) (5081936475708313205000) := rfl
  have hBridge2 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (293149474590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19642597854911081164109 : Int) * 1016387295141662641 * (1465747372950000000000 : Int) = (19642597854911081164109 : Int) * 5081936475708313205000 * (293149474590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G017082F01U / q11EdgeS003G017082Y) = N3.frac (19642597854911081164109) (1465747372950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G017082F01AtanArgument = N3.frac (19642597854911081164109) (1465747372950000000000) := rfl
  have hInt10 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19642597854911081164109 : Int) * 1465747372950000000000 = (19642597854911081164109 : Int) * 1465747372950000000000 := rfl
  have hBridge13 : (q11EdgeS003G017082F01U / q11EdgeS003G017082Y) = q11EdgeS003G017082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G017082F01LogK : Int := 4
def q11EdgeS003G017082F01LogDown : Rat := ((1032359104431 : Rat) / 1099511627776)
def q11EdgeS003G017082F01LogUp : Rat := ((64522444027 : Rat) / 68719476736)
def q11EdgeS003G017082F01LogY : Rat := ((-67152523345 : Rat) / 2131870732207)
theorem q11EdgeS003G017082F01LogK_exact : logRed q11EdgeS003G017082F01LogArgument = q11EdgeS003G017082F01LogK := by
  have hBridge1 : q11EdgeS003G017082F01LogArgument = N3.frac (387980065851067233546427099331766210589763881) (25826078343134631049929012346377372025000000) := rfl
  have hInt2 : (25826078343134631049929012346377372025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12043088539808105645878232118073902006378521 : Int) * 387980065851067233546427099331766210589763881 + (-180920936684414222884706951552523467472340372 : Int) * 25826078343134631049929012346377372025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G017082F01LogArgument.num = (387980065851067233546427099331766210589763881 : Int) ∧ q11EdgeS003G017082F01LogArgument.den = (25826078343134631049929012346377372025000000 : Nat) := N3.canonical hInt2 (12043088539808105645878232118073902006378521) (-180920936684414222884706951552523467472340372) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 387980065851067233546427099331766210589763881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (387980065851067233546427099331766210589763881 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 387980065851067233546427099331766210589763881 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25826078343134631049929012346377372025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25826078343134631049929012346377372025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25826078343134631049929012346377372025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (413217253490154096798864197542037952400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (387980065851067233546427099331766210589763881 : Int) * 1 * (413217253490154096798864197542037952400000000 : Int) = (387980065851067233546427099331766210589763881 : Int) * 25826078343134631049929012346377372025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G017082F01LogArgument / pow2z (4 : Int)) = N3.frac (387980065851067233546427099331766210589763881) (413217253490154096798864197542037952400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (413217253490154096798864197542037952400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 413217253490154096798864197542037952399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (387980065851067233546427099331766210589763881 : Int) * 3 ≤ (4 : Int) * 413217253490154096798864197542037952400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 488928816407414686556175492172853177830708357 rfl
  have hBridge42 : (q11EdgeS003G017082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (413217253490154096798864197542037952400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 413217253490154096798864197542037952399999999 rfl
  have hInt45 : (2 : Int) * 413217253490154096798864197542037952400000000 ≤ (387980065851067233546427099331766210589763881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 337505690572893507041552902911222726969291643 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G017082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G017082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G017082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 387980065851067233546427099331766210589763881 : Int) - (Nat.log2 25826078343134631049929012346377372025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G017082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G017082F01LogDown_exact : rdn (q11EdgeS003G017082F01LogArgument / pow2z q11EdgeS003G017082F01LogK) = q11EdgeS003G017082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G017082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G017082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F01LogArgument = N3.frac (387980065851067233546427099331766210589763881) (25826078343134631049929012346377372025000000) := rfl
  have hInt10 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (413217253490154096798864197542037952400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (387980065851067233546427099331766210589763881 : Int) * 1 * (413217253490154096798864197542037952400000000 : Int) = (387980065851067233546427099331766210589763881 : Int) * 25826078343134631049929012346377372025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F01LogArgument / pow2z q11EdgeS003G017082F01LogK) = N3.frac (387980065851067233546427099331766210589763881) (413217253490154096798864197542037952400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (413217253490154096798864197542037952400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1032359104431 : Int) * 413217253490154096798864197542037952400000000 ≤ (387980065851067233546427099331766210589763881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13612295988086342700536056349486677401158656 rfl
  have hInt18 : (387980065851067233546427099331766210589763881 : Int) * 1099511627776 < ((1032359104431 : Int)+1) * 413217253490154096798864197542037952400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399604957502067754098328141192551274998841343 rfl
  have hBridge19 : (rdn (q11EdgeS003G017082F01LogArgument / pow2z q11EdgeS003G017082F01LogK)) = N3.frac (1032359104431) 1099511627776 := root129_rdn_cert (1032359104431 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082F01LogDown = N3.frac (1032359104431) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1032359104431 : Int) * 1099511627776 = (1032359104431 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G017082F01LogArgument / pow2z q11EdgeS003G017082F01LogK)) = q11EdgeS003G017082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082F01LogUp_exact : rup (q11EdgeS003G017082F01LogArgument / pow2z q11EdgeS003G017082F01LogK) = q11EdgeS003G017082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G017082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G017082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F01LogArgument = N3.frac (387980065851067233546427099331766210589763881) (25826078343134631049929012346377372025000000) := rfl
  have hInt10 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (413217253490154096798864197542037952400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (387980065851067233546427099331766210589763881 : Int) * 1 * (413217253490154096798864197542037952400000000 : Int) = (387980065851067233546427099331766210589763881 : Int) * 25826078343134631049929012346377372025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F01LogArgument / pow2z q11EdgeS003G017082F01LogK) = N3.frac (387980065851067233546427099331766210589763881) (413217253490154096798864197542037952400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (413217253490154096798864197542037952400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1032359104432 : Int)-1) * 413217253490154096798864197542037952400000000 < (387980065851067233546427099331766210589763881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13612295988086342700536056349486677401158655 rfl
  have hInt18 : (387980065851067233546427099331766210589763881 : Int) * 1099511627776 ≤ (1032359104432 : Int) * 413217253490154096798864197542037952400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 399604957502067754098328141192551274998841344 rfl
  have hBridge19 : (rup (q11EdgeS003G017082F01LogArgument / pow2z q11EdgeS003G017082F01LogK)) = N3.frac (1032359104432) 1099511627776 := root129_rup_cert (1032359104432 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082F01LogUp = N3.frac (64522444027) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1032359104432 : Int) * 68719476736 = (64522444027 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G017082F01LogArgument / pow2z q11EdgeS003G017082F01LogK)) = q11EdgeS003G017082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082F01LogY_exact : logCoordinate q11EdgeS003G017082F01LogDown = q11EdgeS003G017082F01LogY := by
  have hBridge1 : q11EdgeS003G017082F01LogDown = N3.frac (1032359104431) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1032359104431 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-67152523345 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G017082F01LogDown - (1 : Rat)) = N3.frac (-67152523345) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1032359104431 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2131870732207 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G017082F01LogDown + (1 : Rat)) = N3.frac (2131870732207) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-67152523345 : Int) * 1099511627776 * (2131870732207 : Int) = (-67152523345 : Int) * 1099511627776 * (2131870732207 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G017082F01LogDown - (1 : Rat)) / (q11EdgeS003G017082F01LogDown + (1 : Rat))) = N3.frac (-67152523345) (2131870732207) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G017082F01LogDown = ((q11EdgeS003G017082F01LogDown - (1 : Rat)) / (q11EdgeS003G017082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G017082F01LogDown = N3.frac (-67152523345) (2131870732207) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G017082F01LogY = N3.frac (-67152523345) (2131870732207) := rfl
  have hInt23 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-67152523345 : Int) * 2131870732207 = (-67152523345 : Int) * 2131870732207 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G017082F01LogDown = q11EdgeS003G017082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G017082F01LogH0 : Rat := ((1344267214431849813713865758997810043762123694502442398333351438578525776461133141152727868143813083202857887036322696830958332 : Rat) / 1343822498954539698049915126518019945702460689128980731699960141991418859412543745843646434547203397604419325502712466815369557)
def q11EdgeS003G017082F01LogH1 : Rat := ((98618313517093984322639900317685670299626756312627691048295062270979255687322373188970998695775403591 : Rat) / 295678790698765362732364880645129141022387720634688018041550172298075679295199817145490044662999069493)
def q11EdgeS003G017082F01LogH2 : Rat := ((65103803322159983736298800902902046461943725904604350253725033922700230228832 : Rat) / 325288300118131283238570524488125986372757830852344437215923516606094582119785)
def q11EdgeS003G017082F01LogH3 : Rat := ((2046510415619596925163665875604862936504969913709999 : Rat) / 14314517175030542970392849782376054057517490901775093)
def q11EdgeS003G017082F01LogH4 : Rat := ((50034186159773320307900564 : Rat) / 449942409065240220401994051)
def q11EdgeS003G017082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082F01LogP1 : Rat := ((4509461391600769989025 : Rat) / 4544872818840810307090849)
def q11EdgeS003G017082F01LogP2 : Rat := ((20335242042337953022120387047263098620450625 : Rat) / 20655868939438012944289826525795171800169539540801)
def q11EdgeS003G017082F01LogP3 : Rat := ((91700988878779789665819744966049665956560460373814989621804390625 : Rat) / 93878297292389980732632185999459159126337036321022925603441130333649230049)
def q11EdgeS003G017082F01LogP4 : Rat := ((413522068920469042771401113582793911020438436027231866982118369990191772031478062890625 : Rat) / 426664921643240061662864185635106985602291083166937976971933870559993765216738552879495013943721601)
def q11EdgeS003G017082F01LogP5 : Rat := ((1864761804371727846795306441099641726247564415509811154523478730190600357672082361509739671156704041025390625 : Rat) / 1939137805129205913491941019506522288170938945352064547907590392484009898142198767451149256200870703613880700581114670729249)
def q11EdgeS003G017082F01LogP6 : Rat := ((8409071361346094665829639611691953080486926608336156311363572123887111279874473960837093512415295568489099269912856450527587890625 : Rat) / 8813134702518355987576544730861958519891264693568683290444433598534815083357015411556592087920198238220505972315390815007983570118839452290524542401)
theorem q11EdgeS003G017082F01LogH6_exact : hsum (q11EdgeS003G017082F01LogY ^ 2) 6 0 = q11EdgeS003G017082F01LogH6 := by
  have hBridge1 : q11EdgeS003G017082F01LogY = N3.frac (-67152523345) (2131870732207) := rfl
  have hInt2 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-67152523345 : Int) * (-67152523345 : Int) * (4544872818840810307090849 : Int) = (4509461391600769989025 : Int) * 2131870732207 * 2131870732207 := rfl
  have hBridge6 : (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogY) = N3.frac (4509461391600769989025) (4544872818840810307090849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F01LogY ^ 2) = (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogY) := pow_two q11EdgeS003G017082F01LogY
  have hBridge8 : (q11EdgeS003G017082F01LogY ^ 2) = N3.frac (4509461391600769989025) (4544872818840810307090849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G017082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G017082F01LogH5_exact : hsum (q11EdgeS003G017082F01LogY ^ 2) 5 1 = q11EdgeS003G017082F01LogH5 := by
  have hBridge1 : q11EdgeS003G017082F01LogY = N3.frac (-67152523345) (2131870732207) := rfl
  have hInt2 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-67152523345 : Int) * (-67152523345 : Int) * (4544872818840810307090849 : Int) = (4509461391600769989025 : Int) * 2131870732207 * 2131870732207 := rfl
  have hBridge6 : (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogY) = N3.frac (4509461391600769989025) (4544872818840810307090849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F01LogY ^ 2) = (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogY) := pow_two q11EdgeS003G017082F01LogY
  have hBridge8 : (q11EdgeS003G017082F01LogY ^ 2) = N3.frac (4509461391600769989025) (4544872818840810307090849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4509461391600769989025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4544872818840810307090849 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G017082F01LogY ^ 2) * q11EdgeS003G017082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082F01LogY ^ 2) * q11EdgeS003G017082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082F01LogY ^ 2) * q11EdgeS003G017082F01LogH6)) = q11EdgeS003G017082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F01LogY ^ 2) 5 0 q11EdgeS003G017082F01LogH6 q11EdgeS003G017082F01LogH5 q11EdgeS003G017082F01LogH6_exact hBridge32
theorem q11EdgeS003G017082F01LogH4_exact : hsum (q11EdgeS003G017082F01LogY ^ 2) 4 2 = q11EdgeS003G017082F01LogH4 := by
  have hBridge1 : q11EdgeS003G017082F01LogY = N3.frac (-67152523345) (2131870732207) := rfl
  have hInt2 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-67152523345 : Int) * (-67152523345 : Int) * (4544872818840810307090849 : Int) = (4509461391600769989025 : Int) * 2131870732207 * 2131870732207 := rfl
  have hBridge6 : (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogY) = N3.frac (4509461391600769989025) (4544872818840810307090849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F01LogY ^ 2) = (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogY) := pow_two q11EdgeS003G017082F01LogY
  have hBridge8 : (q11EdgeS003G017082F01LogY ^ 2) = N3.frac (4509461391600769989025) (4544872818840810307090849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F01LogH4 = N3.frac (50034186159773320307900564) (449942409065240220401994051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49993601007248913377999339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4509461391600769989025 : Int) * (1 : Int) * (49993601007248913377999339 : Int) = (4509461391600769989025 : Int) * 4544872818840810307090849 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G017082F01LogY ^ 2) * q11EdgeS003G017082F01LogH5) = N3.frac (4509461391600769989025) (49993601007248913377999339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49993601007248913377999339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (449942409065240220401994051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49993601007248913377999339 + (4509461391600769989025 : Int) * 9) * (449942409065240220401994051 : Int) = (50034186159773320307900564 : Int) * 9 * 49993601007248913377999339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082F01LogY ^ 2) * q11EdgeS003G017082F01LogH5)) = N3.frac (50034186159773320307900564) (449942409065240220401994051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (449942409065240220401994051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (449942409065240220401994051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50034186159773320307900564 : Int) * 449942409065240220401994051 = (50034186159773320307900564 : Int) * 449942409065240220401994051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082F01LogY ^ 2) * q11EdgeS003G017082F01LogH5)) = q11EdgeS003G017082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F01LogY ^ 2) 4 1 q11EdgeS003G017082F01LogH5 q11EdgeS003G017082F01LogH4 q11EdgeS003G017082F01LogH5_exact hBridge32
theorem q11EdgeS003G017082F01LogH3_exact : hsum (q11EdgeS003G017082F01LogY ^ 2) 3 3 = q11EdgeS003G017082F01LogH3 := by
  have hBridge1 : q11EdgeS003G017082F01LogY = N3.frac (-67152523345) (2131870732207) := rfl
  have hInt2 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-67152523345 : Int) * (-67152523345 : Int) * (4544872818840810307090849 : Int) = (4509461391600769989025 : Int) * 2131870732207 * 2131870732207 := rfl
  have hBridge6 : (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogY) = N3.frac (4509461391600769989025) (4544872818840810307090849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F01LogY ^ 2) = (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogY) := pow_two q11EdgeS003G017082F01LogY
  have hBridge8 : (q11EdgeS003G017082F01LogY ^ 2) = N3.frac (4509461391600769989025) (4544872818840810307090849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F01LogH3 = N3.frac (2046510415619596925163665875604862936504969913709999) (14314517175030542970392849782376054057517490901775093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F01LogH4 = N3.frac (50034186159773320307900564) (449942409065240220401994051) := rfl
  have hInt19 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (449942409065240220401994051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2044931025004363281484692826053722008216784414539299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4509461391600769989025 : Int) * (50034186159773320307900564 : Int) * (2044931025004363281484692826053722008216784414539299 : Int) = (225627230747663382710435650162989755455071310100 : Int) * 4544872818840810307090849 * 449942409065240220401994051 := rfl
  have hBridge23 : ((q11EdgeS003G017082F01LogY ^ 2) * q11EdgeS003G017082F01LogH4) = N3.frac (225627230747663382710435650162989755455071310100) (2044931025004363281484692826053722008216784414539299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2044931025004363281484692826053722008216784414539299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14314517175030542970392849782376054057517490901775093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2044931025004363281484692826053722008216784414539299 + (225627230747663382710435650162989755455071310100 : Int) * 7) * (14314517175030542970392849782376054057517490901775093 : Int) = (2046510415619596925163665875604862936504969913709999 : Int) * 7 * 2044931025004363281484692826053722008216784414539299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082F01LogY ^ 2) * q11EdgeS003G017082F01LogH4)) = N3.frac (2046510415619596925163665875604862936504969913709999) (14314517175030542970392849782376054057517490901775093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14314517175030542970392849782376054057517490901775093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14314517175030542970392849782376054057517490901775093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2046510415619596925163665875604862936504969913709999 : Int) * 14314517175030542970392849782376054057517490901775093 = (2046510415619596925163665875604862936504969913709999 : Int) * 14314517175030542970392849782376054057517490901775093 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082F01LogY ^ 2) * q11EdgeS003G017082F01LogH4)) = q11EdgeS003G017082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F01LogY ^ 2) 3 2 q11EdgeS003G017082F01LogH4 q11EdgeS003G017082F01LogH3 q11EdgeS003G017082F01LogH4_exact hBridge32
theorem q11EdgeS003G017082F01LogH2_exact : hsum (q11EdgeS003G017082F01LogY ^ 2) 2 4 = q11EdgeS003G017082F01LogH2 := by
  have hBridge1 : q11EdgeS003G017082F01LogY = N3.frac (-67152523345) (2131870732207) := rfl
  have hInt2 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-67152523345 : Int) * (-67152523345 : Int) * (4544872818840810307090849 : Int) = (4509461391600769989025 : Int) * 2131870732207 * 2131870732207 := rfl
  have hBridge6 : (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogY) = N3.frac (4509461391600769989025) (4544872818840810307090849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F01LogY ^ 2) = (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogY) := pow_two q11EdgeS003G017082F01LogY
  have hBridge8 : (q11EdgeS003G017082F01LogY ^ 2) = N3.frac (4509461391600769989025) (4544872818840810307090849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F01LogH2 = N3.frac (65103803322159983736298800902902046461943725904604350253725033922700230228832) (325288300118131283238570524488125986372757830852344437215923516606094582119785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F01LogH3 = N3.frac (2046510415619596925163665875604862936504969913709999) (14314517175030542970392849782376054057517490901775093) := rfl
  have hInt19 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14314517175030542970392849782376054057517490901775093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65057660023626256647714104897625197274551566170468887443184703321218916423957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4509461391600769989025 : Int) * (2046510415619596925163665875604862936504969913709999 : Int) * (65057660023626256647714104897625197274551566170468887443184703321218916423957 : Int) = (9228659706745417716939201055369837478431946827092562108066120296262760975 : Int) * 4544872818840810307090849 * 14314517175030542970392849782376054057517490901775093 := rfl
  have hBridge23 : ((q11EdgeS003G017082F01LogY ^ 2) * q11EdgeS003G017082F01LogH3) = N3.frac (9228659706745417716939201055369837478431946827092562108066120296262760975) (65057660023626256647714104897625197274551566170468887443184703321218916423957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65057660023626256647714104897625197274551566170468887443184703321218916423957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (325288300118131283238570524488125986372757830852344437215923516606094582119785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65057660023626256647714104897625197274551566170468887443184703321218916423957 + (9228659706745417716939201055369837478431946827092562108066120296262760975 : Int) * 5) * (325288300118131283238570524488125986372757830852344437215923516606094582119785 : Int) = (65103803322159983736298800902902046461943725904604350253725033922700230228832 : Int) * 5 * 65057660023626256647714104897625197274551566170468887443184703321218916423957 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082F01LogY ^ 2) * q11EdgeS003G017082F01LogH3)) = N3.frac (65103803322159983736298800902902046461943725904604350253725033922700230228832) (325288300118131283238570524488125986372757830852344437215923516606094582119785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (325288300118131283238570524488125986372757830852344437215923516606094582119785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (325288300118131283238570524488125986372757830852344437215923516606094582119785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65103803322159983736298800902902046461943725904604350253725033922700230228832 : Int) * 325288300118131283238570524488125986372757830852344437215923516606094582119785 = (65103803322159983736298800902902046461943725904604350253725033922700230228832 : Int) * 325288300118131283238570524488125986372757830852344437215923516606094582119785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082F01LogY ^ 2) * q11EdgeS003G017082F01LogH3)) = q11EdgeS003G017082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F01LogY ^ 2) 2 3 q11EdgeS003G017082F01LogH3 q11EdgeS003G017082F01LogH2 q11EdgeS003G017082F01LogH3_exact hBridge32
theorem q11EdgeS003G017082F01LogH1_exact : hsum (q11EdgeS003G017082F01LogY ^ 2) 1 5 = q11EdgeS003G017082F01LogH1 := by
  have hBridge1 : q11EdgeS003G017082F01LogY = N3.frac (-67152523345) (2131870732207) := rfl
  have hInt2 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-67152523345 : Int) * (-67152523345 : Int) * (4544872818840810307090849 : Int) = (4509461391600769989025 : Int) * 2131870732207 * 2131870732207 := rfl
  have hBridge6 : (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogY) = N3.frac (4509461391600769989025) (4544872818840810307090849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F01LogY ^ 2) = (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogY) := pow_two q11EdgeS003G017082F01LogY
  have hBridge8 : (q11EdgeS003G017082F01LogY ^ 2) = N3.frac (4509461391600769989025) (4544872818840810307090849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F01LogH1 = N3.frac (98618313517093984322639900317685670299626756312627691048295062270979255687322373188970998695775403591) (295678790698765362732364880645129141022387720634688018041550172298075679295199817145490044662999069493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F01LogH2 = N3.frac (65103803322159983736298800902902046461943725904604350253725033922700230228832) (325288300118131283238570524488125986372757830852344437215923516606094582119785) := rfl
  have hInt19 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (325288300118131283238570524488125986372757830852344437215923516606094582119785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (295678790698765362732364880645129141022387720634688018041550172298075679295199817145490044662999069493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4509461391600769989025 : Int) * (65103803322159983736298800902902046461943725904604350253725033922700230228832 : Int) * (295678790698765362732364880645129141022387720634688018041550172298075679295199817145490044662999069493 : Int) = (58716617505530078518273435975956625497516101065018367778338171620695922255767473807650474775713760 : Int) * 4544872818840810307090849 * 325288300118131283238570524488125986372757830852344437215923516606094582119785 := rfl
  have hBridge23 : ((q11EdgeS003G017082F01LogY ^ 2) * q11EdgeS003G017082F01LogH2) = N3.frac (58716617505530078518273435975956625497516101065018367778338171620695922255767473807650474775713760) (295678790698765362732364880645129141022387720634688018041550172298075679295199817145490044662999069493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (295678790698765362732364880645129141022387720634688018041550172298075679295199817145490044662999069493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (295678790698765362732364880645129141022387720634688018041550172298075679295199817145490044662999069493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 295678790698765362732364880645129141022387720634688018041550172298075679295199817145490044662999069493 + (58716617505530078518273435975956625497516101065018367778338171620695922255767473807650474775713760 : Int) * 3) * (295678790698765362732364880645129141022387720634688018041550172298075679295199817145490044662999069493 : Int) = (98618313517093984322639900317685670299626756312627691048295062270979255687322373188970998695775403591 : Int) * 3 * 295678790698765362732364880645129141022387720634688018041550172298075679295199817145490044662999069493 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082F01LogY ^ 2) * q11EdgeS003G017082F01LogH2)) = N3.frac (98618313517093984322639900317685670299626756312627691048295062270979255687322373188970998695775403591) (295678790698765362732364880645129141022387720634688018041550172298075679295199817145490044662999069493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (295678790698765362732364880645129141022387720634688018041550172298075679295199817145490044662999069493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (295678790698765362732364880645129141022387720634688018041550172298075679295199817145490044662999069493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98618313517093984322639900317685670299626756312627691048295062270979255687322373188970998695775403591 : Int) * 295678790698765362732364880645129141022387720634688018041550172298075679295199817145490044662999069493 = (98618313517093984322639900317685670299626756312627691048295062270979255687322373188970998695775403591 : Int) * 295678790698765362732364880645129141022387720634688018041550172298075679295199817145490044662999069493 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082F01LogY ^ 2) * q11EdgeS003G017082F01LogH2)) = q11EdgeS003G017082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F01LogY ^ 2) 1 4 q11EdgeS003G017082F01LogH2 q11EdgeS003G017082F01LogH1 q11EdgeS003G017082F01LogH2_exact hBridge32
theorem q11EdgeS003G017082F01LogH0_exact : hsum (q11EdgeS003G017082F01LogY ^ 2) 0 6 = q11EdgeS003G017082F01LogH0 := by
  have hBridge1 : q11EdgeS003G017082F01LogY = N3.frac (-67152523345) (2131870732207) := rfl
  have hInt2 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-67152523345 : Int) * (-67152523345 : Int) * (4544872818840810307090849 : Int) = (4509461391600769989025 : Int) * 2131870732207 * 2131870732207 := rfl
  have hBridge6 : (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogY) = N3.frac (4509461391600769989025) (4544872818840810307090849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F01LogY ^ 2) = (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogY) := pow_two q11EdgeS003G017082F01LogY
  have hBridge8 : (q11EdgeS003G017082F01LogY ^ 2) = N3.frac (4509461391600769989025) (4544872818840810307090849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F01LogH0 = N3.frac (1344267214431849813713865758997810043762123694502442398333351438578525776461133141152727868143813083202857887036322696830958332) (1343822498954539698049915126518019945702460689128980731699960141991418859412543745843646434547203397604419325502712466815369557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F01LogH1 = N3.frac (98618313517093984322639900317685670299626756312627691048295062270979255687322373188970998695775403591) (295678790698765362732364880645129141022387720634688018041550172298075679295199817145490044662999069493) := rfl
  have hInt19 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (295678790698765362732364880645129141022387720634688018041550172298075679295199817145490044662999069493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1343822498954539698049915126518019945702460689128980731699960141991418859412543745843646434547203397604419325502712466815369557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4509461391600769989025 : Int) * (98618313517093984322639900317685670299626756312627691048295062270979255687322373188970998695775403591 : Int) * (1343822498954539698049915126518019945702460689128980731699960141991418859412543745843646434547203397604419325502712466815369557 : Int) = (444715477310115663950632479790098059663005373461666633391296587106917048589395309081433596609685598438561533610230015588775 : Int) * 4544872818840810307090849 * 295678790698765362732364880645129141022387720634688018041550172298075679295199817145490044662999069493 := rfl
  have hBridge23 : ((q11EdgeS003G017082F01LogY ^ 2) * q11EdgeS003G017082F01LogH1) = N3.frac (444715477310115663950632479790098059663005373461666633391296587106917048589395309081433596609685598438561533610230015588775) (1343822498954539698049915126518019945702460689128980731699960141991418859412543745843646434547203397604419325502712466815369557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1343822498954539698049915126518019945702460689128980731699960141991418859412543745843646434547203397604419325502712466815369557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1343822498954539698049915126518019945702460689128980731699960141991418859412543745843646434547203397604419325502712466815369557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1343822498954539698049915126518019945702460689128980731699960141991418859412543745843646434547203397604419325502712466815369557 + (444715477310115663950632479790098059663005373461666633391296587106917048589395309081433596609685598438561533610230015588775 : Int) * 1) * (1343822498954539698049915126518019945702460689128980731699960141991418859412543745843646434547203397604419325502712466815369557 : Int) = (1344267214431849813713865758997810043762123694502442398333351438578525776461133141152727868143813083202857887036322696830958332 : Int) * 1 * 1343822498954539698049915126518019945702460689128980731699960141991418859412543745843646434547203397604419325502712466815369557 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082F01LogY ^ 2) * q11EdgeS003G017082F01LogH1)) = N3.frac (1344267214431849813713865758997810043762123694502442398333351438578525776461133141152727868143813083202857887036322696830958332) (1343822498954539698049915126518019945702460689128980731699960141991418859412543745843646434547203397604419325502712466815369557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1343822498954539698049915126518019945702460689128980731699960141991418859412543745843646434547203397604419325502712466815369557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1343822498954539698049915126518019945702460689128980731699960141991418859412543745843646434547203397604419325502712466815369557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1344267214431849813713865758997810043762123694502442398333351438578525776461133141152727868143813083202857887036322696830958332 : Int) * 1343822498954539698049915126518019945702460689128980731699960141991418859412543745843646434547203397604419325502712466815369557 = (1344267214431849813713865758997810043762123694502442398333351438578525776461133141152727868143813083202857887036322696830958332 : Int) * 1343822498954539698049915126518019945702460689128980731699960141991418859412543745843646434547203397604419325502712466815369557 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082F01LogY ^ 2) * q11EdgeS003G017082F01LogH1)) = q11EdgeS003G017082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F01LogY ^ 2) 0 5 q11EdgeS003G017082F01LogH1 q11EdgeS003G017082F01LogH0 q11EdgeS003G017082F01LogH1_exact hBridge32
theorem q11EdgeS003G017082F01LogP0_exact : (q11EdgeS003G017082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G017082F01LogP0 := by
  have hBridge1 : q11EdgeS003G017082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G017082F01LogP1_exact : (q11EdgeS003G017082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G017082F01LogP1 := by
  have hBridge1 : q11EdgeS003G017082F01LogP1 = N3.frac (4509461391600769989025) (4544872818840810307090849) := rfl
  have hBridge2 : q11EdgeS003G017082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082F01LogY = N3.frac (-67152523345) (2131870732207) := rfl
  have hInt4 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-67152523345 : Int) * (-67152523345 : Int) * (4544872818840810307090849 : Int) = (4509461391600769989025 : Int) * 2131870732207 * 2131870732207 := rfl
  have hBridge8 : (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogY) = N3.frac (4509461391600769989025) (4544872818840810307090849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F01LogY ^ 2) = (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogY) := pow_two q11EdgeS003G017082F01LogY
  have hBridge10 : (q11EdgeS003G017082F01LogY ^ 2) = N3.frac (4509461391600769989025) (4544872818840810307090849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4509461391600769989025 : Int) * (4544872818840810307090849 : Int) = (4509461391600769989025 : Int) * 1 * 4544872818840810307090849 := rfl
  have hBridge15 : (q11EdgeS003G017082F01LogP0 * (q11EdgeS003G017082F01LogY ^ 2)) = N3.frac (4509461391600769989025) (4544872818840810307090849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4509461391600769989025 : Int) * 4544872818840810307090849 = (4509461391600769989025 : Int) * 4544872818840810307090849 := rfl
  have hBridge19 : (q11EdgeS003G017082F01LogP0 * (q11EdgeS003G017082F01LogY ^ 2)) = q11EdgeS003G017082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F01LogY ^ 2) 0 q11EdgeS003G017082F01LogP0 q11EdgeS003G017082F01LogP1 q11EdgeS003G017082F01LogP0_exact hBridge19
theorem q11EdgeS003G017082F01LogP2_exact : (q11EdgeS003G017082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G017082F01LogP2 := by
  have hBridge1 : q11EdgeS003G017082F01LogP2 = N3.frac (20335242042337953022120387047263098620450625) (20655868939438012944289826525795171800169539540801) := rfl
  have hBridge2 : q11EdgeS003G017082F01LogP1 = N3.frac (4509461391600769989025) (4544872818840810307090849) := rfl
  have hBridge3 : q11EdgeS003G017082F01LogY = N3.frac (-67152523345) (2131870732207) := rfl
  have hInt4 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-67152523345 : Int) * (-67152523345 : Int) * (4544872818840810307090849 : Int) = (4509461391600769989025 : Int) * 2131870732207 * 2131870732207 := rfl
  have hBridge8 : (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogY) = N3.frac (4509461391600769989025) (4544872818840810307090849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F01LogY ^ 2) = (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogY) := pow_two q11EdgeS003G017082F01LogY
  have hBridge10 : (q11EdgeS003G017082F01LogY ^ 2) = N3.frac (4509461391600769989025) (4544872818840810307090849) := hBridge9.trans hBridge8
  have hInt11 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20655868939438012944289826525795171800169539540801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4509461391600769989025 : Int) * (4509461391600769989025 : Int) * (20655868939438012944289826525795171800169539540801 : Int) = (20335242042337953022120387047263098620450625 : Int) * 4544872818840810307090849 * 4544872818840810307090849 := rfl
  have hBridge15 : (q11EdgeS003G017082F01LogP1 * (q11EdgeS003G017082F01LogY ^ 2)) = N3.frac (20335242042337953022120387047263098620450625) (20655868939438012944289826525795171800169539540801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20655868939438012944289826525795171800169539540801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20655868939438012944289826525795171800169539540801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20335242042337953022120387047263098620450625 : Int) * 20655868939438012944289826525795171800169539540801 = (20335242042337953022120387047263098620450625 : Int) * 20655868939438012944289826525795171800169539540801 := rfl
  have hBridge19 : (q11EdgeS003G017082F01LogP1 * (q11EdgeS003G017082F01LogY ^ 2)) = q11EdgeS003G017082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F01LogY ^ 2) 1 q11EdgeS003G017082F01LogP1 q11EdgeS003G017082F01LogP2 q11EdgeS003G017082F01LogP1_exact hBridge19
theorem q11EdgeS003G017082F01LogP3_exact : (q11EdgeS003G017082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G017082F01LogP3 := by
  have hBridge1 : q11EdgeS003G017082F01LogP3 = N3.frac (91700988878779789665819744966049665956560460373814989621804390625) (93878297292389980732632185999459159126337036321022925603441130333649230049) := rfl
  have hBridge2 : q11EdgeS003G017082F01LogP2 = N3.frac (20335242042337953022120387047263098620450625) (20655868939438012944289826525795171800169539540801) := rfl
  have hBridge3 : q11EdgeS003G017082F01LogY = N3.frac (-67152523345) (2131870732207) := rfl
  have hInt4 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-67152523345 : Int) * (-67152523345 : Int) * (4544872818840810307090849 : Int) = (4509461391600769989025 : Int) * 2131870732207 * 2131870732207 := rfl
  have hBridge8 : (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogY) = N3.frac (4509461391600769989025) (4544872818840810307090849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F01LogY ^ 2) = (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogY) := pow_two q11EdgeS003G017082F01LogY
  have hBridge10 : (q11EdgeS003G017082F01LogY ^ 2) = N3.frac (4509461391600769989025) (4544872818840810307090849) := hBridge9.trans hBridge8
  have hInt11 : (20655868939438012944289826525795171800169539540801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (93878297292389980732632185999459159126337036321022925603441130333649230049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20335242042337953022120387047263098620450625 : Int) * (4509461391600769989025 : Int) * (93878297292389980732632185999459159126337036321022925603441130333649230049 : Int) = (91700988878779789665819744966049665956560460373814989621804390625 : Int) * 20655868939438012944289826525795171800169539540801 * 4544872818840810307090849 := rfl
  have hBridge15 : (q11EdgeS003G017082F01LogP2 * (q11EdgeS003G017082F01LogY ^ 2)) = N3.frac (91700988878779789665819744966049665956560460373814989621804390625) (93878297292389980732632185999459159126337036321022925603441130333649230049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (93878297292389980732632185999459159126337036321022925603441130333649230049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (93878297292389980732632185999459159126337036321022925603441130333649230049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91700988878779789665819744966049665956560460373814989621804390625 : Int) * 93878297292389980732632185999459159126337036321022925603441130333649230049 = (91700988878779789665819744966049665956560460373814989621804390625 : Int) * 93878297292389980732632185999459159126337036321022925603441130333649230049 := rfl
  have hBridge19 : (q11EdgeS003G017082F01LogP2 * (q11EdgeS003G017082F01LogY ^ 2)) = q11EdgeS003G017082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F01LogY ^ 2) 2 q11EdgeS003G017082F01LogP2 q11EdgeS003G017082F01LogP3 q11EdgeS003G017082F01LogP2_exact hBridge19
theorem q11EdgeS003G017082F01LogP4_exact : (q11EdgeS003G017082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G017082F01LogP4 := by
  have hBridge1 : q11EdgeS003G017082F01LogP4 = N3.frac (413522068920469042771401113582793911020438436027231866982118369990191772031478062890625) (426664921643240061662864185635106985602291083166937976971933870559993765216738552879495013943721601) := rfl
  have hBridge2 : q11EdgeS003G017082F01LogP3 = N3.frac (91700988878779789665819744966049665956560460373814989621804390625) (93878297292389980732632185999459159126337036321022925603441130333649230049) := rfl
  have hBridge3 : q11EdgeS003G017082F01LogY = N3.frac (-67152523345) (2131870732207) := rfl
  have hInt4 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-67152523345 : Int) * (-67152523345 : Int) * (4544872818840810307090849 : Int) = (4509461391600769989025 : Int) * 2131870732207 * 2131870732207 := rfl
  have hBridge8 : (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogY) = N3.frac (4509461391600769989025) (4544872818840810307090849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F01LogY ^ 2) = (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogY) := pow_two q11EdgeS003G017082F01LogY
  have hBridge10 : (q11EdgeS003G017082F01LogY ^ 2) = N3.frac (4509461391600769989025) (4544872818840810307090849) := hBridge9.trans hBridge8
  have hInt11 : (93878297292389980732632185999459159126337036321022925603441130333649230049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (426664921643240061662864185635106985602291083166937976971933870559993765216738552879495013943721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91700988878779789665819744966049665956560460373814989621804390625 : Int) * (4509461391600769989025 : Int) * (426664921643240061662864185635106985602291083166937976971933870559993765216738552879495013943721601 : Int) = (413522068920469042771401113582793911020438436027231866982118369990191772031478062890625 : Int) * 93878297292389980732632185999459159126337036321022925603441130333649230049 * 4544872818840810307090849 := rfl
  have hBridge15 : (q11EdgeS003G017082F01LogP3 * (q11EdgeS003G017082F01LogY ^ 2)) = N3.frac (413522068920469042771401113582793911020438436027231866982118369990191772031478062890625) (426664921643240061662864185635106985602291083166937976971933870559993765216738552879495013943721601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (426664921643240061662864185635106985602291083166937976971933870559993765216738552879495013943721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (426664921643240061662864185635106985602291083166937976971933870559993765216738552879495013943721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (413522068920469042771401113582793911020438436027231866982118369990191772031478062890625 : Int) * 426664921643240061662864185635106985602291083166937976971933870559993765216738552879495013943721601 = (413522068920469042771401113582793911020438436027231866982118369990191772031478062890625 : Int) * 426664921643240061662864185635106985602291083166937976971933870559993765216738552879495013943721601 := rfl
  have hBridge19 : (q11EdgeS003G017082F01LogP3 * (q11EdgeS003G017082F01LogY ^ 2)) = q11EdgeS003G017082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F01LogY ^ 2) 3 q11EdgeS003G017082F01LogP3 q11EdgeS003G017082F01LogP4 q11EdgeS003G017082F01LogP3_exact hBridge19
theorem q11EdgeS003G017082F01LogP5_exact : (q11EdgeS003G017082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G017082F01LogP5 := by
  have hBridge1 : q11EdgeS003G017082F01LogP5 = N3.frac (1864761804371727846795306441099641726247564415509811154523478730190600357672082361509739671156704041025390625) (1939137805129205913491941019506522288170938945352064547907590392484009898142198767451149256200870703613880700581114670729249) := rfl
  have hBridge2 : q11EdgeS003G017082F01LogP4 = N3.frac (413522068920469042771401113582793911020438436027231866982118369990191772031478062890625) (426664921643240061662864185635106985602291083166937976971933870559993765216738552879495013943721601) := rfl
  have hBridge3 : q11EdgeS003G017082F01LogY = N3.frac (-67152523345) (2131870732207) := rfl
  have hInt4 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-67152523345 : Int) * (-67152523345 : Int) * (4544872818840810307090849 : Int) = (4509461391600769989025 : Int) * 2131870732207 * 2131870732207 := rfl
  have hBridge8 : (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogY) = N3.frac (4509461391600769989025) (4544872818840810307090849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F01LogY ^ 2) = (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogY) := pow_two q11EdgeS003G017082F01LogY
  have hBridge10 : (q11EdgeS003G017082F01LogY ^ 2) = N3.frac (4509461391600769989025) (4544872818840810307090849) := hBridge9.trans hBridge8
  have hInt11 : (426664921643240061662864185635106985602291083166937976971933870559993765216738552879495013943721601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1939137805129205913491941019506522288170938945352064547907590392484009898142198767451149256200870703613880700581114670729249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (413522068920469042771401113582793911020438436027231866982118369990191772031478062890625 : Int) * (4509461391600769989025 : Int) * (1939137805129205913491941019506522288170938945352064547907590392484009898142198767451149256200870703613880700581114670729249 : Int) = (1864761804371727846795306441099641726247564415509811154523478730190600357672082361509739671156704041025390625 : Int) * 426664921643240061662864185635106985602291083166937976971933870559993765216738552879495013943721601 * 4544872818840810307090849 := rfl
  have hBridge15 : (q11EdgeS003G017082F01LogP4 * (q11EdgeS003G017082F01LogY ^ 2)) = N3.frac (1864761804371727846795306441099641726247564415509811154523478730190600357672082361509739671156704041025390625) (1939137805129205913491941019506522288170938945352064547907590392484009898142198767451149256200870703613880700581114670729249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1939137805129205913491941019506522288170938945352064547907590392484009898142198767451149256200870703613880700581114670729249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1939137805129205913491941019506522288170938945352064547907590392484009898142198767451149256200870703613880700581114670729249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1864761804371727846795306441099641726247564415509811154523478730190600357672082361509739671156704041025390625 : Int) * 1939137805129205913491941019506522288170938945352064547907590392484009898142198767451149256200870703613880700581114670729249 = (1864761804371727846795306441099641726247564415509811154523478730190600357672082361509739671156704041025390625 : Int) * 1939137805129205913491941019506522288170938945352064547907590392484009898142198767451149256200870703613880700581114670729249 := rfl
  have hBridge19 : (q11EdgeS003G017082F01LogP4 * (q11EdgeS003G017082F01LogY ^ 2)) = q11EdgeS003G017082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F01LogY ^ 2) 4 q11EdgeS003G017082F01LogP4 q11EdgeS003G017082F01LogP5 q11EdgeS003G017082F01LogP4_exact hBridge19
theorem q11EdgeS003G017082F01LogP6_exact : (q11EdgeS003G017082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G017082F01LogP6 := by
  have hBridge1 : q11EdgeS003G017082F01LogP6 = N3.frac (8409071361346094665829639611691953080486926608336156311363572123887111279874473960837093512415295568489099269912856450527587890625) (8813134702518355987576544730861958519891264693568683290444433598534815083357015411556592087920198238220505972315390815007983570118839452290524542401) := rfl
  have hBridge2 : q11EdgeS003G017082F01LogP5 = N3.frac (1864761804371727846795306441099641726247564415509811154523478730190600357672082361509739671156704041025390625) (1939137805129205913491941019506522288170938945352064547907590392484009898142198767451149256200870703613880700581114670729249) := rfl
  have hBridge3 : q11EdgeS003G017082F01LogY = N3.frac (-67152523345) (2131870732207) := rfl
  have hInt4 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-67152523345 : Int) * (-67152523345 : Int) * (4544872818840810307090849 : Int) = (4509461391600769989025 : Int) * 2131870732207 * 2131870732207 := rfl
  have hBridge8 : (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogY) = N3.frac (4509461391600769989025) (4544872818840810307090849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F01LogY ^ 2) = (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogY) := pow_two q11EdgeS003G017082F01LogY
  have hBridge10 : (q11EdgeS003G017082F01LogY ^ 2) = N3.frac (4509461391600769989025) (4544872818840810307090849) := hBridge9.trans hBridge8
  have hInt11 : (1939137805129205913491941019506522288170938945352064547907590392484009898142198767451149256200870703613880700581114670729249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8813134702518355987576544730861958519891264693568683290444433598534815083357015411556592087920198238220505972315390815007983570118839452290524542401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1864761804371727846795306441099641726247564415509811154523478730190600357672082361509739671156704041025390625 : Int) * (4509461391600769989025 : Int) * (8813134702518355987576544730861958519891264693568683290444433598534815083357015411556592087920198238220505972315390815007983570118839452290524542401 : Int) = (8409071361346094665829639611691953080486926608336156311363572123887111279874473960837093512415295568489099269912856450527587890625 : Int) * 1939137805129205913491941019506522288170938945352064547907590392484009898142198767451149256200870703613880700581114670729249 * 4544872818840810307090849 := rfl
  have hBridge15 : (q11EdgeS003G017082F01LogP5 * (q11EdgeS003G017082F01LogY ^ 2)) = N3.frac (8409071361346094665829639611691953080486926608336156311363572123887111279874473960837093512415295568489099269912856450527587890625) (8813134702518355987576544730861958519891264693568683290444433598534815083357015411556592087920198238220505972315390815007983570118839452290524542401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8813134702518355987576544730861958519891264693568683290444433598534815083357015411556592087920198238220505972315390815007983570118839452290524542401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8813134702518355987576544730861958519891264693568683290444433598534815083357015411556592087920198238220505972315390815007983570118839452290524542401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8409071361346094665829639611691953080486926608336156311363572123887111279874473960837093512415295568489099269912856450527587890625 : Int) * 8813134702518355987576544730861958519891264693568683290444433598534815083357015411556592087920198238220505972315390815007983570118839452290524542401 = (8409071361346094665829639611691953080486926608336156311363572123887111279874473960837093512415295568489099269912856450527587890625 : Int) * 8813134702518355987576544730861958519891264693568683290444433598534815083357015411556592087920198238220505972315390815007983570118839452290524542401 := rfl
  have hBridge19 : (q11EdgeS003G017082F01LogP5 * (q11EdgeS003G017082F01LogY ^ 2)) = q11EdgeS003G017082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F01LogY ^ 2) 5 q11EdgeS003G017082F01LogP5 q11EdgeS003G017082F01LogP6 q11EdgeS003G017082F01LogP5_exact hBridge19
def q11EdgeS003G017082F01LogPositive : QI := ⟨((2979202832551 : Rat) / 1099511627776), ((2979202832553 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G017082F01LogPositive_exact : logPos q11EdgeS003G017082F01LogArgument q11EdgeS003G017082F01LogK = q11EdgeS003G017082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G017082F01LogArgument q11EdgeS003G017082F01LogK q11EdgeS003G017082F01LogDown q11EdgeS003G017082F01LogUp q11EdgeS003G017082F01LogY q11EdgeS003G017082F01LogH0 q11EdgeS003G017082F01LogP6 q11EdgeS003G017082F01LogPositive
    q11EdgeS003G017082F01LogDown_exact q11EdgeS003G017082F01LogUp_exact q11EdgeS003G017082F01LogY_exact q11EdgeS003G017082F01LogH0_exact q11EdgeS003G017082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F01LogDown = N3.frac (1032359104431) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G017082F01LogUp = N3.frac (64522444027) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G017082F01LogY = N3.frac (-67152523345) (2131870732207) := rfl
  have hBridge7 : q11EdgeS003G017082F01LogH0 = N3.frac (1344267214431849813713865758997810043762123694502442398333351438578525776461133141152727868143813083202857887036322696830958332) (1343822498954539698049915126518019945702460689128980731699960141991418859412543745843646434547203397604419325502712466815369557) := rfl
  have hBridge8 : q11EdgeS003G017082F01LogP6 = N3.frac (8409071361346094665829639611691953080486926608336156311363572123887111279874473960837093512415295568489099269912856450527587890625) (8813134702518355987576544730861958519891264693568683290444433598534815083357015411556592087920198238220505972315390815007983570118839452290524542401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1032359104431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1032359104430 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G017082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2131870732207 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2131870732206 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-67152523345 : Int) * 1 < (0 : Int) * 2131870732207 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67152523344 rfl
  have hBridge16 : q11EdgeS003G017082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G017082F01LogY) = N3.frac (67152523345) (2131870732207) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-67152523345) (2131870732207))
  have hInt18 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1343822498954539698049915126518019945702460689128980731699960141991418859412543745843646434547203397604419325502712466815369557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2864855854802455038088321250804176224024535252295033957552788643739961810926648429332113037356971407755091577198528694994269086962887222299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-67152523345 : Int) * (1344267214431849813713865758997810043762123694502442398333351438578525776461133141152727868143813083202857887036322696830958332 : Int) * (2864855854802455038088321250804176224024535252295033957552788643739961810926648429332113037356971407755091577198528694994269086962887222299 : Int) = (-90270935499052915526954271531296582767611483021852911313598171571233785819490494746411738375959489887096341629924032761894286908352260540 : Int) * 2131870732207 * 1343822498954539698049915126518019945702460689128980731699960141991418859412543745843646434547203397604419325502712466815369557 := rfl
  have hBridge22 : (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogH0) = N3.frac (-90270935499052915526954271531296582767611483021852911313598171571233785819490494746411738375959489887096341629924032761894286908352260540) (2864855854802455038088321250804176224024535252295033957552788643739961810926648429332113037356971407755091577198528694994269086962887222299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2864855854802455038088321250804176224024535252295033957552788643739961810926648429332113037356971407755091577198528694994269086962887222299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2864855854802455038088321250804176224024535252295033957552788643739961810926648429332113037356971407755091577198528694994269086962887222299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-90270935499052915526954271531296582767611483021852911313598171571233785819490494746411738375959489887096341629924032761894286908352260540 : Int) * (2864855854802455038088321250804176224024535252295033957552788643739961810926648429332113037356971407755091577198528694994269086962887222299 : Int) = (-180541870998105831053908543062593165535222966043705822627196343142467571638980989492823476751918979774192683259848065523788573816704521080 : Int) * 1 * 2864855854802455038088321250804176224024535252295033957552788643739961810926648429332113037356971407755091577198528694994269086962887222299 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogH0)) = N3.frac (-180541870998105831053908543062593165535222966043705822627196343142467571638980989492823476751918979774192683259848065523788573816704521080) (2864855854802455038088321250804176224024535252295033957552788643739961810926648429332113037356971407755091577198528694994269086962887222299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8813134702518355987576544730861958519891264693568683290444433598534815083357015411556592087920198238220505972315390815007983570118839452290524542401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18788463931296728706092691010841771260042652436301516330244660702155808114137668185025335424092055937899741479922028687926432418179876189159679399496523487809007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67152523345 : Int) * (8409071361346094665829639611691953080486926608336156311363572123887111279874473960837093512415295568489099269912856450527587890625 : Int) * (18788463931296728706092691010841771260042652436301516330244660702155808114137668185025335424092055937899741479922028687926432418179876189159679399496523487809007 : Int) = (564690360902564552671704847817080614186043003033595408306411365831920472366383441324707537834416182998039285100845548909687683391734619140625 : Int) * 2131870732207 * 8813134702518355987576544730861958519891264693568683290444433598534815083357015411556592087920198238220505972315390815007983570118839452290524542401 := rfl
  have hBridge32 : ((-q11EdgeS003G017082F01LogY) * q11EdgeS003G017082F01LogP6) = N3.frac (564690360902564552671704847817080614186043003033595408306411365831920472366383441324707537834416182998039285100845548909687683391734619140625) (18788463931296728706092691010841771260042652436301516330244660702155808114137668185025335424092055937899741479922028687926432418179876189159679399496523487809007) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2131870732207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-67152523345 : Int) * (-67152523345 : Int) * (4544872818840810307090849 : Int) = (4509461391600769989025 : Int) * 2131870732207 * 2131870732207 := rfl
  have hBridge37 : (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogY) = N3.frac (4509461391600769989025) (4544872818840810307090849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G017082F01LogY ^ 2) = (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogY) := pow_two q11EdgeS003G017082F01LogY
  have hBridge39 : (q11EdgeS003G017082F01LogY ^ 2) = N3.frac (4509461391600769989025) (4544872818840810307090849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4544872818840810307090849 - (4509461391600769989025 : Int) * 1) * (4544872818840810307090849 : Int) = (4540363357449209537101824 : Int) * 1 * 4544872818840810307090849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G017082F01LogY ^ 2)) = N3.frac (4540363357449209537101824) (4544872818840810307090849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (18788463931296728706092691010841771260042652436301516330244660702155808114137668185025335424092055937899741479922028687926432418179876189159679399496523487809007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4544872818840810307090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (18769821857891630448738115834744683760621836985248883883264184156138391659910329130887949742475347582509416067831566456672747423319469528278500228811051795218432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4540363357449209537101824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (564690360902564552671704847817080614186043003033595408306411365831920472366383441324707537834416182998039285100845548909687683391734619140625 : Int) * 4544872818840810307090849 * (18769821857891630448738115834744683760621836985248883883264184156138391659910329130887949742475347582509416067831566456672747423319469528278500228811051795218432 : Int) = (564690360902564552671704847817080614186043003033595408306411365831920472366383441324707537834416182998039285100845548909687683391734619140625 : Int) * 18788463931296728706092691010841771260042652436301516330244660702155808114137668185025335424092055937899741479922028687926432418179876189159679399496523487809007 * (4540363357449209537101824 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G017082F01LogY) * q11EdgeS003G017082F01LogP6) / ((1 : Rat) - (q11EdgeS003G017082F01LogY ^ 2))) = N3.frac (564690360902564552671704847817080614186043003033595408306411365831920472366383441324707537834416182998039285100845548909687683391734619140625) (18769821857891630448738115834744683760621836985248883883264184156138391659910329130887949742475347582509416067831566456672747423319469528278500228811051795218432) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18769821857891630448738115834744683760621836985248883883264184156138391659910329130887949742475347582509416067831566456672747423319469528278500228811051795218432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9384910928945815224369057917372341880310918492624441941632092078069195829955164565443974871237673791254708033915783228336373711659734764139250114405525897609216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (564690360902564552671704847817080614186043003033595408306411365831920472366383441324707537834416182998039285100845548909687683391734619140625 : Int) * (9384910928945815224369057917372341880310918492624441941632092078069195829955164565443974871237673791254708033915783228336373711659734764139250114405525897609216 : Int) = (564690360902564552671704847817080614186043003033595408306411365831920472366383441324707537834416182998039285100845548909687683391734619140625 : Int) * 1 * 18769821857891630448738115834744683760621836985248883883264184156138391659910329130887949742475347582509416067831566456672747423319469528278500228811051795218432 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G017082F01LogY) * q11EdgeS003G017082F01LogP6) / ((1 : Rat) - (q11EdgeS003G017082F01LogY ^ 2)))) = N3.frac (564690360902564552671704847817080614186043003033595408306411365831920472366383441324707537834416182998039285100845548909687683391734619140625) (9384910928945815224369057917372341880310918492624441941632092078069195829955164565443974871237673791254708033915783228336373711659734764139250114405525897609216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G017082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G017082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G017082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G017082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((64522444027 : Int) * 1099511627776 - (1032359104431 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G017082F01LogUp - q11EdgeS003G017082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1032359104431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1032359104431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1032359104431 : Int) = (1 : Int) * 1099511627776 * (1032359104431 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G017082F01LogUp - q11EdgeS003G017082F01LogDown) / q11EdgeS003G017082F01LogDown) = N3.frac (1) (1032359104431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2864855854802455038088321250804176224024535252295033957552788643739961810926648429332113037356971407755091577198528694994269086962887222299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9384910928945815224369057917372341880310918492624441941632092078069195829955164565443974871237673791254708033915783228336373711659734764139250114405525897609216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (722638141528827772276417459637670324783940723932082029505671090011328078906547671539186065085300881926612518611515308581900775797799576838722258809225494115909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-180541870998105831053908543062593165535222966043705822627196343142467571638980989492823476751918979774192683259848065523788573816704521080 : Int) * 9384910928945815224369057917372341880310918492624441941632092078069195829955164565443974871237673791254708033915783228336373711659734764139250114405525897609216 - (564690360902564552671704847817080614186043003033595408306411365831920472366383441324707537834416182998039285100845548909687683391734619140625 : Int) * 2864855854802455038088321250804176224024535252295033957552788643739961810926648429332113037356971407755091577198528694994269086962887222299) * (722638141528827772276417459637670324783940723932082029505671090011328078906547671539186065085300881926612518611515308581900775797799576838722258809225494115909632 : Int) = (-45540316420284547933689790248824813500470543795689903392313205994112362407633360771858839026111247998010571512871508539961027639275792775037755736744991291297565 : Int) * 2864855854802455038088321250804176224024535252295033957552788643739961810926648429332113037356971407755091577198528694994269086962887222299 * 9384910928945815224369057917372341880310918492624441941632092078069195829955164565443974871237673791254708033915783228336373711659734764139250114405525897609216 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082F01LogY) * q11EdgeS003G017082F01LogP6) / ((1 : Rat) - (q11EdgeS003G017082F01LogY ^ 2))))) = N3.frac (-45540316420284547933689790248824813500470543795689903392313205994112362407633360771858839026111247998010571512871508539961027639275792775037755736744991291297565) (722638141528827772276417459637670324783940723932082029505671090011328078906547671539186065085300881926612518611515308581900775797799576838722258809225494115909632) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G017082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (722638141528827772276417459637670324783940723932082029505671090011328078906547671539186065085300881926612518611515308581900775797799576838722258809225494115909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (344580717815793882501801233118853723899813043561974539521060509687103309109948955316155464689875069583231219583280233660650623225116527957306985287297007616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-45540316420284547933689790248824813500470543795689903392313205994112362407633360771858839026111247998010571512871508539961027639275792775037755736744991291297565 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 722638141528827772276417459637670324783940723932082029505671090011328078906547671539186065085300881926612518611515308581900775797799576838722258809225494115909632) * (344580717815793882501801233118853723899813043561974539521060509687103309109948955316155464689875069583231219583280233660650623225116527957306985287297007616000000000000000000000 : Int) = (933665297051838988934600447580395112815153894142038854154951205167633929061140863510924144210654029109888637884123810493420935740209091353007199560868384024776242413512214188863 : Int) * 722638141528827772276417459637670324783940723932082029505671090011328078906547671539186065085300881926612518611515308581900775797799576838722258809225494115909632 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082F01LogY) * q11EdgeS003G017082F01LogP6) / ((1 : Rat) - (q11EdgeS003G017082F01LogY ^ 2))))) + ((q11EdgeS003G017082F01LogK : Rat) * L2.lo)) = N3.frac (933665297051838988934600447580395112815153894142038854154951205167633929061140863510924144210654029109888637884123810493420935740209091353007199560868384024776242413512214188863) (344580717815793882501801233118853723899813043561974539521060509687103309109948955316155464689875069583231219583280233660650623225116527957306985287297007616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2864855854802455038088321250804176224024535252295033957552788643739961810926648429332113037356971407755091577198528694994269086962887222299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9384910928945815224369057917372341880310918492624441941632092078069195829955164565443974871237673791254708033915783228336373711659734764139250114405525897609216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (240879380509609257425472486545890108261313574644027343168557030003776026302182557179728688361766960642204172870505102860633591932599858946240752936408498038636544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-180541870998105831053908543062593165535222966043705822627196343142467571638980989492823476751918979774192683259848065523788573816704521080 : Int) * 9384910928945815224369057917372341880310918492624441941632092078069195829955164565443974871237673791254708033915783228336373711659734764139250114405525897609216 + (564690360902564552671704847817080614186043003033595408306411365831920472366383441324707537834416182998039285100845548909687683391734619140625 : Int) * 2864855854802455038088321250804176224024535252295033957552788643739961810926648429332113037356971407755091577198528694994269086962887222299) * (240879380509609257425472486545890108261313574644027343168557030003776026302182557179728688361766960642204172870505102860633591932599858946240752936408498038636544 : Int) = (-15180105473428182615575824889943290796342665743953162935887527842312889842815336811247695427229399344668536895457138786087659244581859414315284164805953314547105 : Int) * 2864855854802455038088321250804176224024535252295033957552788643739961810926648429332113037356971407755091577198528694994269086962887222299 * 9384910928945815224369057917372341880310918492624441941632092078069195829955164565443974871237673791254708033915783228336373711659734764139250114405525897609216 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082F01LogY) * q11EdgeS003G017082F01LogP6) / ((1 : Rat) - (q11EdgeS003G017082F01LogY ^ 2))))) = N3.frac (-15180105473428182615575824889943290796342665743953162935887527842312889842815336811247695427229399344668536895457138786087659244581859414315284164805953314547105) (240879380509609257425472486545890108261313574644027343168557030003776026302182557179728688361766960642204172870505102860633591932599858946240752936408498038636544) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (240879380509609257425472486545890108261313574644027343168557030003776026302182557179728688361766960642204172870505102860633591932599858946240752936408498038636544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1032359104431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (722638141528827772276417459637670324783940723932082029505671090011328078906547671539186065085300881926612518611515308581900775797799576838722258809225494115909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-15180105473428182615575824889943290796342665743953162935887527842312889842815336811247695427229399344668536895457138786087659244581859414315284164805953314547105 : Int) * 1032359104431 + (1 : Int) * 240879380509609257425472486545890108261313574644027343168557030003776026302182557179728688361766960642204172870505102860633591932599858946240752936408498038636544) * (722638141528827772276417459637670324783940723932082029505671090011328078906547671539186065085300881926612518611515308581900775797799576838722258809225494115909632 : Int) = (-45540316419584560663559152170752196349533127865393716809215292943278655765973429819700411624472414631735833990966462809374644077891046281435203287775485575868643 : Int) * 240879380509609257425472486545890108261313574644027343168557030003776026302182557179728688361766960642204172870505102860633591932599858946240752936408498038636544 * 1032359104431 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082F01LogY) * q11EdgeS003G017082F01LogP6) / ((1 : Rat) - (q11EdgeS003G017082F01LogY ^ 2))))) + ((q11EdgeS003G017082F01LogUp - q11EdgeS003G017082F01LogDown) / q11EdgeS003G017082F01LogDown)) = N3.frac (-45540316419584560663559152170752196349533127865393716809215292943278655765973429819700411624472414631735833990966462809374644077891046281435203287775485575868643) (722638141528827772276417459637670324783940723932082029505671090011328078906547671539186065085300881926612518611515308581900775797799576838722258809225494115909632) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G017082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (722638141528827772276417459637670324783940723932082029505671090011328078906547671539186065085300881926612518611515308581900775797799576838722258809225494115909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (344580717815793882501801233118853723899813043561974539521060509687103309109948955316155464689875069583231219583280233660650623225116527957306985287297007616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-45540316419584560663559152170752196349533127865393716809215292943278655765973429819700411624472414631735833990966462809374644077891046281435203287775485575868643 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 722638141528827772276417459637670324783940723932082029505671090011328078906547671539186065085300881926612518611515308581900775797799576838722258809225494115909632) * (344580717815793882501801233118853723899813043561974539521060509687103309109948955316155464689875069583231219583280233660650623225116527957306985287297007616000000000000000000000 : Int) = (933665297052172768876646227115778303084644653881364791369914009936464245013290548088963189409697791341921166657549031582923667843476192511115984976594427736812285120591578000577 : Int) * 722638141528827772276417459637670324783940723932082029505671090011328078906547671539186065085300881926612518611515308581900775797799576838722258809225494115909632 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082F01LogY) * q11EdgeS003G017082F01LogP6) / ((1 : Rat) - (q11EdgeS003G017082F01LogY ^ 2))))) + ((q11EdgeS003G017082F01LogUp - q11EdgeS003G017082F01LogDown) / q11EdgeS003G017082F01LogDown)) + ((q11EdgeS003G017082F01LogK : Rat) * L2.hi)) = N3.frac (933665297052172768876646227115778303084644653881364791369914009936464245013290548088963189409697791341921166657549031582923667843476192511115984976594427736812285120591578000577) (344580717815793882501801233118853723899813043561974539521060509687103309109948955316155464689875069583231219583280233660650623225116527957306985287297007616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (344580717815793882501801233118853723899813043561974539521060509687103309109948955316155464689875069583231219583280233660650623225116527957306985287297007616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2979202832551 : Int) * 344580717815793882501801233118853723899813043561974539521060509687103309109948955316155464689875069583231219583280233660650623225116527957306985287297007616000000000000000000000 ≤ (933665297051838988934600447580395112815153894142038854154951205167633929061140863510924144210654029109888637884123810493420935740209091353007199560868384024776242413512214188863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160095983600682060024704832067510428887428827660895144432171077976251893612758023562508115505872184377657381321530372623766470683479656043941703162980901837585520054720620658688 rfl
  have hInt115 : (933665297051838988934600447580395112815153894142038854154951205167633929061140863510924144210654029109888637884123810493420935740209091353007199560868384024776242413512214188863 : Int) * 1099511627776 < ((2979202832551 : Int)+1) * 344580717815793882501801233118853723899813043561974539521060509687103309109948955316155464689875069583231219583280233660650623225116527957306985287297007616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184484734215111822477096401051343295012384215901079395088889431710851415497190931753647349184002885205573838261749861036884152541636871913365282124316105778414479945279379341311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082F01LogY) * q11EdgeS003G017082F01LogP6) / ((1 : Rat) - (q11EdgeS003G017082F01LogY ^ 2))))) + ((q11EdgeS003G017082F01LogK : Rat) * L2.lo))) = N3.frac (2979202832551) 1099511627776 := root129_rdn_cert (2979202832551 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (344580717815793882501801233118853723899813043561974539521060509687103309109948955316155464689875069583231219583280233660650623225116527957306985287297007616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2979202832553 : Int)-1) * 344580717815793882501801233118853723899813043561974539521060509687103309109948955316155464689875069583231219583280233660650623225116527957306985287297007616000000000000000000000 < (933665297052172768876646227115778303084644653881364791369914009936464245013290548088963189409697791341921166657549031582923667843476192511115984976594427736812285120591578000577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182510193182622177982904120064366056564802452339450099582226648373627601307483357131797581217193835444747692870083300225578369519408522217865908572962614263870383490888737226751 rfl
  have hInt119 : (933665297052172768876646227115778303084644653881364791369914009936464245013290548088963189409697791341921166657549031582923667843476192511115984976594427736812285120591578000577 : Int) * 1099511627776 ≤ (2979202832553 : Int) * 344580717815793882501801233118853723899813043561974539521060509687103309109948955316155464689875069583231219583280233660650623225116527957306985287297007616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162070524633171704518897113054487667335010591222524439938833861313475707802465598184357883472681234138483526713196933435072253705708005739441076714334393352129616509111262773248 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082F01LogY) * q11EdgeS003G017082F01LogP6) / ((1 : Rat) - (q11EdgeS003G017082F01LogY ^ 2))))) + ((q11EdgeS003G017082F01LogUp - q11EdgeS003G017082F01LogDown) / q11EdgeS003G017082F01LogDown)) + ((q11EdgeS003G017082F01LogK : Rat) * L2.hi))) = N3.frac (2979202832553) 1099511627776 := root129_rup_cert (2979202832553 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G017082F01LogPositive.lo = N3.frac (2979202832551) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G017082F01LogPositive.hi = N3.frac (2979202832553) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2979202832551 : Int) * 1099511627776 = (2979202832551 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082F01LogY) * q11EdgeS003G017082F01LogP6) / ((1 : Rat) - (q11EdgeS003G017082F01LogY ^ 2))))) + ((q11EdgeS003G017082F01LogK : Rat) * L2.lo))) = q11EdgeS003G017082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2979202832553 : Int) * 1099511627776 = (2979202832553 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G017082F01LogY * q11EdgeS003G017082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082F01LogY) * q11EdgeS003G017082F01LogP6) / ((1 : Rat) - (q11EdgeS003G017082F01LogY ^ 2))))) + ((q11EdgeS003G017082F01LogUp - q11EdgeS003G017082F01LogDown) / q11EdgeS003G017082F01LogDown)) + ((q11EdgeS003G017082F01LogK : Rat) * L2.hi))) = q11EdgeS003G017082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G017082F01LogValue : QI := ⟨((2979202832551 : Rat) / 1099511627776), ((2979202832553 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G017082F01LogValue_exact : logI q11EdgeS003G017082F01LogArgument = q11EdgeS003G017082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G017082F01LogArgument q11EdgeS003G017082F01LogK q11EdgeS003G017082F01LogPositive q11EdgeS003G017082F01LogValue q11EdgeS003G017082F01LogK_exact q11EdgeS003G017082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F01LogArgument = N3.frac (387980065851067233546427099331766210589763881) (25826078343134631049929012346377372025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25826078343134631049929012346377372025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25826078343134631049929012346377372024999999 rfl
  have hInt7 : (0 : Int) * 25826078343134631049929012346377372025000000 < (387980065851067233546427099331766210589763881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 387980065851067233546427099331766210589763880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G017082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082F01LogPositive.lo = N3.frac (2979202832551) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G017082F01LogPositive.hi = N3.frac (2979202832553) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G017082F01LogValue.lo = N3.frac (2979202832551) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G017082F01LogValue.hi = N3.frac (2979202832553) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2979202832551 : Int) * 1099511627776 = (2979202832551 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G017082F01LogPositive.lo = q11EdgeS003G017082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2979202832553 : Int) * 1099511627776 = (2979202832553 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G017082F01LogPositive.hi = q11EdgeS003G017082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G017082F01AtanMagnitude : Rat := ((19642597854911081164109 : Rat) / 1465747372950000000000)
def q11EdgeS003G017082F01AtanReduced : Rat := ((1465747372950000000000 : Rat) / 19642597854911081164109)
def q11EdgeS003G017082F01AtanRatio : Rat := ((1465747372950000000000 : Rat) / 19642597854911081164109)
def q11EdgeS003G017082F01AtanDown : Rat := ((41023246819 : Rat) / 549755813888)
def q11EdgeS003G017082F01AtanUp : Rat := ((82046493639 : Rat) / 1099511627776)
def q11EdgeS003G017082F01AtanIndex : Nat := 0
theorem q11EdgeS003G017082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G017082F01AtanArgument = q11EdgeS003G017082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G017082F01AtanArgument = N3.frac (19642597854911081164109) (1465747372950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1465747372950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465747372949999999999 rfl
  have hInt5 : (0 : Int) * 1465747372950000000000 ≤ (19642597854911081164109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19642597854911081164109 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G017082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G017082F01AtanMagnitude = N3.frac (19642597854911081164109) (1465747372950000000000) := rfl
  have hInt8 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19642597854911081164109 : Int) * 1465747372950000000000 = (19642597854911081164109 : Int) * 1465747372950000000000 := rfl
  have hBridge11 : q11EdgeS003G017082F01AtanArgument = q11EdgeS003G017082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G017082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G017082F01AtanMagnitude = q11EdgeS003G017082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G017082F01AtanMagnitude = N3.frac (19642597854911081164109) (1465747372950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1465747372950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465747372949999999999 rfl
  have hInt5 : (1 : Int) * 1465747372950000000000 < (19642597854911081164109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18176850481961081164108 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G017082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19642597854911081164109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19642597854911081164109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1465747372950000000000 * (19642597854911081164109 : Int) = (1465747372950000000000 : Int) * 1 * (19642597854911081164109 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G017082F01AtanMagnitude) = N3.frac (1465747372950000000000) (19642597854911081164109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G017082F01AtanReduced = N3.frac (1465747372950000000000) (19642597854911081164109) := rfl
  have hInt14 : (19642597854911081164109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19642597854911081164109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1465747372950000000000 : Int) * 19642597854911081164109 = (1465747372950000000000 : Int) * 19642597854911081164109 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G017082F01AtanMagnitude) = q11EdgeS003G017082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G017082F01AtanIndex_exact : atIdx q11EdgeS003G017082F01AtanReduced = q11EdgeS003G017082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G017082F01AtanReduced = N3.frac (1465747372950000000000) (19642597854911081164109) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19642597854911081164109 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19642597854911081164108 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1465747372950000000000 : Int) * 8 < (1 : Int) * 19642597854911081164109 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7916618871311081164108 rfl
  have hBridge13 : q11EdgeS003G017082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G017082F01AtanIndex]
theorem q11EdgeS003G017082F01AtanRatio_exact : (q11EdgeS003G017082F01AtanReduced - (q11EdgeS003G017082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G017082F01AtanReduced * ((q11EdgeS003G017082F01AtanIndex : Rat) / 4)) = q11EdgeS003G017082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G017082F01AtanReduced = N3.frac (1465747372950000000000) (19642597854911081164109) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G017082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G017082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G017082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G017082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19642597854911081164109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19642597854911081164109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1465747372950000000000 : Int) * 1 - (0 : Int) * 19642597854911081164109) * (19642597854911081164109 : Int) = (1465747372950000000000 : Int) * 19642597854911081164109 * 1 := rfl
  have hBridge16 : (q11EdgeS003G017082F01AtanReduced - ((q11EdgeS003G017082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1465747372950000000000) (19642597854911081164109) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19642597854911081164109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1465747372950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19642597854911081164109 * 1 := rfl
  have hBridge22 : (q11EdgeS003G017082F01AtanReduced * ((q11EdgeS003G017082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G017082F01AtanReduced * ((q11EdgeS003G017082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19642597854911081164109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19642597854911081164109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1465747372950000000000 : Int) * 1 * (19642597854911081164109 : Int) = (1465747372950000000000 : Int) * 19642597854911081164109 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G017082F01AtanReduced - ((q11EdgeS003G017082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082F01AtanReduced * ((q11EdgeS003G017082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1465747372950000000000) (19642597854911081164109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G017082F01AtanRatio = N3.frac (1465747372950000000000) (19642597854911081164109) := rfl
  have hInt35 : (19642597854911081164109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19642597854911081164109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1465747372950000000000 : Int) * 19642597854911081164109 = (1465747372950000000000 : Int) * 19642597854911081164109 := rfl
  have hBridge38 : ((q11EdgeS003G017082F01AtanReduced - ((q11EdgeS003G017082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082F01AtanReduced * ((q11EdgeS003G017082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G017082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G017082F01AtanDown_exact : rdn q11EdgeS003G017082F01AtanRatio = q11EdgeS003G017082F01AtanDown := by
  have hBridge1 : q11EdgeS003G017082F01AtanRatio = N3.frac (1465747372950000000000) (19642597854911081164109) := rfl
  have hInt2 : 0 < (19642597854911081164109 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (82046493638 : Int) * 19642597854911081164109 ≤ (1465747372950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3895783272429297561458 rfl
  have hInt4 : (1465747372950000000000 : Int) * 1099511627776 < ((82046493638 : Int)+1) * 19642597854911081164109 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15746814582481783602650 rfl
  have hBridge5 : (rdn q11EdgeS003G017082F01AtanRatio) = N3.frac (82046493638) 1099511627776 := root129_rdn_cert (82046493638 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082F01AtanDown = N3.frac (41023246819) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82046493638 : Int) * 549755813888 = (41023246819 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G017082F01AtanRatio) = q11EdgeS003G017082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G017082F01AtanUp_exact : rup q11EdgeS003G017082F01AtanRatio = q11EdgeS003G017082F01AtanUp := by
  have hBridge1 : q11EdgeS003G017082F01AtanRatio = N3.frac (1465747372950000000000) (19642597854911081164109) := rfl
  have hInt2 : 0 < (19642597854911081164109 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((82046493639 : Int)-1) * 19642597854911081164109 < (1465747372950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3895783272429297561457 rfl
  have hInt4 : (1465747372950000000000 : Int) * 1099511627776 ≤ (82046493639 : Int) * 19642597854911081164109 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15746814582481783602651 rfl
  have hBridge5 : (rup q11EdgeS003G017082F01AtanRatio) = N3.frac (82046493639) 1099511627776 := root129_rup_cert (82046493639 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082F01AtanUp = N3.frac (82046493639) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82046493639 : Int) * 1099511627776 = (82046493639 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G017082F01AtanRatio) = q11EdgeS003G017082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G017082F01AtanH0 : Rat := ((8721624736900356086092419861735785542480747525329202921179239665463845786753604615522371083854095107469579017622326076237 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G017082F01AtanH1 : Rat := ((9604903496906002760498999323577314632071506746286647756975838721428641959538316274980522954121243 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G017082F01AtanH2 : Rat := ((19055875943072365710495795260073834544951832936619949694816863686489718717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G017082F01AtanH3 : Rat := ((9004055500961147968522958574792607260676815409519 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G017082F01AtanH4 : Rat := ((3309399842924076887873135 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G017082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082F01AtanP1 : Rat := ((1682906779572593618761 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G017082F01AtanP2 : Rat := ((2832175228731398206577920413883817411175121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G017082F01AtanP3 : Rat := ((4766286893369631075182998854615318923572431365127000214882045081 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G017082F01AtanP4 : Rat := ((8021216526239747749482169032499908228195331230918914518812818703586238898694129364641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G017082F01AtanP5 : Rat := ((13498959672428600264478690880169767704270414535446620124908517424052327928806913694702036611505063907629801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G017082F01AtanP6 : Rat := ((22717490749907128946917077166114954036620243374660196733007325652445138148029728868663812488293309339996816754867298192916296561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G017082F01AtanH6_exact : hsum (-q11EdgeS003G017082F01AtanDown ^ 2) 6 0 = q11EdgeS003G017082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G017082F01AtanDown = N3.frac (41023246819) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41023246819 : Int) * (41023246819 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1682906779572593618761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanDown) = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F01AtanDown ^ 2) = (q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanDown) := pow_two q11EdgeS003G017082F01AtanDown
  have hBridge8 : (q11EdgeS003G017082F01AtanDown ^ 2) = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F01AtanDown ^ 2)) = N3.frac (-1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G017082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G017082F01AtanH5_exact : hsum (-q11EdgeS003G017082F01AtanDown ^ 2) 5 1 = q11EdgeS003G017082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G017082F01AtanDown = N3.frac (41023246819) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41023246819 : Int) * (41023246819 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1682906779572593618761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanDown) = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F01AtanDown ^ 2) = (q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanDown) := pow_two q11EdgeS003G017082F01AtanDown
  have hBridge8 : (q11EdgeS003G017082F01AtanDown ^ 2) = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F01AtanDown ^ 2)) = N3.frac (-1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1682906779572593618761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F01AtanDown ^ 2)) * q11EdgeS003G017082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082F01AtanDown ^ 2)) * q11EdgeS003G017082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082F01AtanDown ^ 2)) * q11EdgeS003G017082F01AtanH6)) = q11EdgeS003G017082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F01AtanDown ^ 2) 5 0 q11EdgeS003G017082F01AtanH6 q11EdgeS003G017082F01AtanH5 q11EdgeS003G017082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d902f3d2288bbfd7 : q11EdgeS003G017082F01AtanH4 = N3.frac (3309399842924076887873135) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G017082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F01AtanH4_exact : hsum (-q11EdgeS003G017082F01AtanDown ^ 2) 4 2 = q11EdgeS003G017082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G017082F01AtanDown = N3.frac (41023246819) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41023246819 : Int) * (41023246819 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1682906779572593618761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanDown) = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F01AtanDown ^ 2) = (q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanDown) := pow_two q11EdgeS003G017082F01AtanDown
  have hBridge8 : (q11EdgeS003G017082F01AtanDown ^ 2) = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F01AtanDown ^ 2)) = N3.frac (-1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F01AtanH4 = N3.frac (3309399842924076887873135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d902f3d2288bbfd7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1682906779572593618761 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1682906779572593618761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F01AtanDown ^ 2)) * q11EdgeS003G017082F01AtanH5) = N3.frac (-1682906779572593618761) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1682906779572593618761 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3309399842924076887873135 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082F01AtanDown ^ 2)) * q11EdgeS003G017082F01AtanH5)) = N3.frac (3309399842924076887873135) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3309399842924076887873135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3309399842924076887873135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082F01AtanDown ^ 2)) * q11EdgeS003G017082F01AtanH5)) = q11EdgeS003G017082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F01AtanDown ^ 2) 4 1 q11EdgeS003G017082F01AtanH5 q11EdgeS003G017082F01AtanH4 q11EdgeS003G017082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3c2c7f5c2ba93efb : q11EdgeS003G017082F01AtanH3 = N3.frac (9004055500961147968522958574792607260676815409519) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G017082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F01AtanH3_exact : hsum (-q11EdgeS003G017082F01AtanDown ^ 2) 3 3 = q11EdgeS003G017082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G017082F01AtanDown = N3.frac (41023246819) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41023246819 : Int) * (41023246819 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1682906779572593618761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanDown) = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F01AtanDown ^ 2) = (q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanDown) := pow_two q11EdgeS003G017082F01AtanDown
  have hBridge8 : (q11EdgeS003G017082F01AtanDown ^ 2) = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F01AtanDown ^ 2)) = N3.frac (-1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F01AtanH3 = N3.frac (9004055500961147968522958574792607260676815409519) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3c2c7f5c2ba93efb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F01AtanH4 = N3.frac (3309399842924076887873135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d902f3d2288bbfd7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1682906779572593618761 : Int) * (3309399842924076887873135 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5569411431973405408905903948484846206323885735 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F01AtanDown ^ 2)) * q11EdgeS003G017082F01AtanH4) = N3.frac (-5569411431973405408905903948484846206323885735) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5569411431973405408905903948484846206323885735 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9004055500961147968522958574792607260676815409519 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082F01AtanDown ^ 2)) * q11EdgeS003G017082F01AtanH4)) = N3.frac (9004055500961147968522958574792607260676815409519) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9004055500961147968522958574792607260676815409519 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9004055500961147968522958574792607260676815409519 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082F01AtanDown ^ 2)) * q11EdgeS003G017082F01AtanH4)) = q11EdgeS003G017082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F01AtanDown ^ 2) 3 2 q11EdgeS003G017082F01AtanH4 q11EdgeS003G017082F01AtanH3 q11EdgeS003G017082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_33d3e986d61f952d : q11EdgeS003G017082F01AtanH2 = N3.frac (19055875943072365710495795260073834544951832936619949694816863686489718717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G017082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F01AtanH2_exact : hsum (-q11EdgeS003G017082F01AtanDown ^ 2) 2 4 = q11EdgeS003G017082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G017082F01AtanDown = N3.frac (41023246819) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41023246819 : Int) * (41023246819 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1682906779572593618761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanDown) = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F01AtanDown ^ 2) = (q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanDown) := pow_two q11EdgeS003G017082F01AtanDown
  have hBridge8 : (q11EdgeS003G017082F01AtanDown ^ 2) = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F01AtanDown ^ 2)) = N3.frac (-1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F01AtanH2 = N3.frac (19055875943072365710495795260073834544951832936619949694816863686489718717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_33d3e986d61f952d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F01AtanH3 = N3.frac (9004055500961147968522958574792607260676815409519) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3c2c7f5c2ba93efb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1682906779572593618761 : Int) * (9004055500961147968522958574792607260676815409519 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-15152986046215421654669598031616001848528226847272367218730692376385959 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F01AtanDown ^ 2)) * q11EdgeS003G017082F01AtanH3) = N3.frac (-15152986046215421654669598031616001848528226847272367218730692376385959) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-15152986046215421654669598031616001848528226847272367218730692376385959 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19055875943072365710495795260073834544951832936619949694816863686489718717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082F01AtanDown ^ 2)) * q11EdgeS003G017082F01AtanH3)) = N3.frac (19055875943072365710495795260073834544951832936619949694816863686489718717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19055875943072365710495795260073834544951832936619949694816863686489718717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19055875943072365710495795260073834544951832936619949694816863686489718717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082F01AtanDown ^ 2)) * q11EdgeS003G017082F01AtanH3)) = q11EdgeS003G017082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F01AtanDown ^ 2) 2 3 q11EdgeS003G017082F01AtanH3 q11EdgeS003G017082F01AtanH2 q11EdgeS003G017082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7435aa9cae578b1d : q11EdgeS003G017082F01AtanH1 = N3.frac (9604903496906002760498999323577314632071506746286647756975838721428641959538316274980522954121243) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G017082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F01AtanH1_exact : hsum (-q11EdgeS003G017082F01AtanDown ^ 2) 1 5 = q11EdgeS003G017082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G017082F01AtanDown = N3.frac (41023246819) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41023246819 : Int) * (41023246819 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1682906779572593618761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanDown) = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F01AtanDown ^ 2) = (q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanDown) := pow_two q11EdgeS003G017082F01AtanDown
  have hBridge8 : (q11EdgeS003G017082F01AtanDown ^ 2) = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F01AtanDown ^ 2)) = N3.frac (-1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F01AtanH1 = N3.frac (9604903496906002760498999323577314632071506746286647756975838721428641959538316274980522954121243) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7435aa9cae578b1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F01AtanH2 = N3.frac (19055875943072365710495795260073834544951832936619949694816863686489718717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_33d3e986d61f952d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1682906779572593618761 : Int) * (19055875943072365710495795260073834544951832936619949694816863686489718717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-32069262815290775306665014804844322483664047939656732433665407613013443886058081568388024049637 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F01AtanDown ^ 2)) * q11EdgeS003G017082F01AtanH2) = N3.frac (-32069262815290775306665014804844322483664047939656732433665407613013443886058081568388024049637) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-32069262815290775306665014804844322483664047939656732433665407613013443886058081568388024049637 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9604903496906002760498999323577314632071506746286647756975838721428641959538316274980522954121243 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082F01AtanDown ^ 2)) * q11EdgeS003G017082F01AtanH2)) = N3.frac (9604903496906002760498999323577314632071506746286647756975838721428641959538316274980522954121243) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9604903496906002760498999323577314632071506746286647756975838721428641959538316274980522954121243 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9604903496906002760498999323577314632071506746286647756975838721428641959538316274980522954121243 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082F01AtanDown ^ 2)) * q11EdgeS003G017082F01AtanH2)) = q11EdgeS003G017082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F01AtanDown ^ 2) 1 4 q11EdgeS003G017082F01AtanH2 q11EdgeS003G017082F01AtanH1 q11EdgeS003G017082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_11659c2e76d4bf0f : q11EdgeS003G017082F01AtanH0 = N3.frac (8721624736900356086092419861735785542480747525329202921179239665463845786753604615522371083854095107469579017622326076237) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G017082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F01AtanH0_exact : hsum (-q11EdgeS003G017082F01AtanDown ^ 2) 0 6 = q11EdgeS003G017082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G017082F01AtanDown = N3.frac (41023246819) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41023246819 : Int) * (41023246819 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1682906779572593618761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanDown) = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F01AtanDown ^ 2) = (q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanDown) := pow_two q11EdgeS003G017082F01AtanDown
  have hBridge8 : (q11EdgeS003G017082F01AtanDown ^ 2) = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F01AtanDown ^ 2)) = N3.frac (-1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F01AtanH0 = N3.frac (8721624736900356086092419861735785542480747525329202921179239665463845786753604615522371083854095107469579017622326076237) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_11659c2e76d4bf0f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F01AtanH1 = N3.frac (9604903496906002760498999323577314632071506746286647756975838721428641959538316274980522954121243) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7435aa9cae578b1d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1682906779572593618761 : Int) * (9604903496906002760498999323577314632071506746286647756975838721428641959538316274980522954121243 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-16164157212083624022580070872062254933735455289214531904973879861685473293616809664856600829183785035698805508113439923 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F01AtanDown ^ 2)) * q11EdgeS003G017082F01AtanH1) = N3.frac (-16164157212083624022580070872062254933735455289214531904973879861685473293616809664856600829183785035698805508113439923) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-16164157212083624022580070872062254933735455289214531904973879861685473293616809664856600829183785035698805508113439923 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8721624736900356086092419861735785542480747525329202921179239665463845786753604615522371083854095107469579017622326076237 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082F01AtanDown ^ 2)) * q11EdgeS003G017082F01AtanH1)) = N3.frac (8721624736900356086092419861735785542480747525329202921179239665463845786753604615522371083854095107469579017622326076237) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8721624736900356086092419861735785542480747525329202921179239665463845786753604615522371083854095107469579017622326076237 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8721624736900356086092419861735785542480747525329202921179239665463845786753604615522371083854095107469579017622326076237 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082F01AtanDown ^ 2)) * q11EdgeS003G017082F01AtanH1)) = q11EdgeS003G017082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F01AtanDown ^ 2) 0 5 q11EdgeS003G017082F01AtanH1 q11EdgeS003G017082F01AtanH0 q11EdgeS003G017082F01AtanH1_exact hBridge33
theorem q11EdgeS003G017082F01AtanP0_exact : (q11EdgeS003G017082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G017082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G017082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a981f0a3bc82a4a1 : q11EdgeS003G017082F01AtanP1 = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G017082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F01AtanP1_exact : (q11EdgeS003G017082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G017082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G017082F01AtanP1 = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a981f0a3bc82a4a1
  have hBridge2 : q11EdgeS003G017082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082F01AtanDown = N3.frac (41023246819) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41023246819 : Int) * (41023246819 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1682906779572593618761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanDown) = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F01AtanDown ^ 2) = (q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanDown) := pow_two q11EdgeS003G017082F01AtanDown
  have hBridge10 : (q11EdgeS003G017082F01AtanDown ^ 2) = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1682906779572593618761 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1682906779572593618761 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F01AtanP0 * (q11EdgeS003G017082F01AtanDown ^ 2)) = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1682906779572593618761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1682906779572593618761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F01AtanP0 * (q11EdgeS003G017082F01AtanDown ^ 2)) = q11EdgeS003G017082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F01AtanDown ^ 2) 0 q11EdgeS003G017082F01AtanP0 q11EdgeS003G017082F01AtanP1 q11EdgeS003G017082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_81746a43339ec364 : q11EdgeS003G017082F01AtanP2 = N3.frac (2832175228731398206577920413883817411175121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G017082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F01AtanP2_exact : (q11EdgeS003G017082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G017082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G017082F01AtanP2 = N3.frac (2832175228731398206577920413883817411175121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_81746a43339ec364
  have hBridge2 : q11EdgeS003G017082F01AtanP1 = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a981f0a3bc82a4a1
  have hBridge3 : q11EdgeS003G017082F01AtanDown = N3.frac (41023246819) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41023246819 : Int) * (41023246819 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1682906779572593618761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanDown) = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F01AtanDown ^ 2) = (q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanDown) := pow_two q11EdgeS003G017082F01AtanDown
  have hBridge10 : (q11EdgeS003G017082F01AtanDown ^ 2) = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1682906779572593618761 : Int) * (1682906779572593618761 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2832175228731398206577920413883817411175121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F01AtanP1 * (q11EdgeS003G017082F01AtanDown ^ 2)) = N3.frac (2832175228731398206577920413883817411175121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2832175228731398206577920413883817411175121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2832175228731398206577920413883817411175121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F01AtanP1 * (q11EdgeS003G017082F01AtanDown ^ 2)) = q11EdgeS003G017082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F01AtanDown ^ 2) 1 q11EdgeS003G017082F01AtanP1 q11EdgeS003G017082F01AtanP2 q11EdgeS003G017082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_09e7e39c8997605b : q11EdgeS003G017082F01AtanP3 = N3.frac (4766286893369631075182998854615318923572431365127000214882045081) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G017082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F01AtanP3_exact : (q11EdgeS003G017082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G017082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G017082F01AtanP3 = N3.frac (4766286893369631075182998854615318923572431365127000214882045081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_09e7e39c8997605b
  have hBridge2 : q11EdgeS003G017082F01AtanP2 = N3.frac (2832175228731398206577920413883817411175121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_81746a43339ec364
  have hBridge3 : q11EdgeS003G017082F01AtanDown = N3.frac (41023246819) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41023246819 : Int) * (41023246819 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1682906779572593618761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanDown) = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F01AtanDown ^ 2) = (q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanDown) := pow_two q11EdgeS003G017082F01AtanDown
  have hBridge10 : (q11EdgeS003G017082F01AtanDown ^ 2) = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2832175228731398206577920413883817411175121 : Int) * (1682906779572593618761 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4766286893369631075182998854615318923572431365127000214882045081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F01AtanP2 * (q11EdgeS003G017082F01AtanDown ^ 2)) = N3.frac (4766286893369631075182998854615318923572431365127000214882045081) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4766286893369631075182998854615318923572431365127000214882045081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4766286893369631075182998854615318923572431365127000214882045081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F01AtanP2 * (q11EdgeS003G017082F01AtanDown ^ 2)) = q11EdgeS003G017082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F01AtanDown ^ 2) 2 q11EdgeS003G017082F01AtanP2 q11EdgeS003G017082F01AtanP3 q11EdgeS003G017082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8bc760ce691d9ab2 : q11EdgeS003G017082F01AtanP4 = N3.frac (8021216526239747749482169032499908228195331230918914518812818703586238898694129364641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G017082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F01AtanP4_exact : (q11EdgeS003G017082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G017082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G017082F01AtanP4 = N3.frac (8021216526239747749482169032499908228195331230918914518812818703586238898694129364641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8bc760ce691d9ab2
  have hBridge2 : q11EdgeS003G017082F01AtanP3 = N3.frac (4766286893369631075182998854615318923572431365127000214882045081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_09e7e39c8997605b
  have hBridge3 : q11EdgeS003G017082F01AtanDown = N3.frac (41023246819) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41023246819 : Int) * (41023246819 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1682906779572593618761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanDown) = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F01AtanDown ^ 2) = (q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanDown) := pow_two q11EdgeS003G017082F01AtanDown
  have hBridge10 : (q11EdgeS003G017082F01AtanDown ^ 2) = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4766286893369631075182998854615318923572431365127000214882045081 : Int) * (1682906779572593618761 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (8021216526239747749482169032499908228195331230918914518812818703586238898694129364641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F01AtanP3 * (q11EdgeS003G017082F01AtanDown ^ 2)) = N3.frac (8021216526239747749482169032499908228195331230918914518812818703586238898694129364641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8021216526239747749482169032499908228195331230918914518812818703586238898694129364641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (8021216526239747749482169032499908228195331230918914518812818703586238898694129364641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F01AtanP3 * (q11EdgeS003G017082F01AtanDown ^ 2)) = q11EdgeS003G017082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F01AtanDown ^ 2) 3 q11EdgeS003G017082F01AtanP3 q11EdgeS003G017082F01AtanP4 q11EdgeS003G017082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b3e2f38d64087c2e : q11EdgeS003G017082F01AtanP5 = N3.frac (13498959672428600264478690880169767704270414535446620124908517424052327928806913694702036611505063907629801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G017082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F01AtanP5_exact : (q11EdgeS003G017082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G017082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G017082F01AtanP5 = N3.frac (13498959672428600264478690880169767704270414535446620124908517424052327928806913694702036611505063907629801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b3e2f38d64087c2e
  have hBridge2 : q11EdgeS003G017082F01AtanP4 = N3.frac (8021216526239747749482169032499908228195331230918914518812818703586238898694129364641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8bc760ce691d9ab2
  have hBridge3 : q11EdgeS003G017082F01AtanDown = N3.frac (41023246819) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41023246819 : Int) * (41023246819 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1682906779572593618761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanDown) = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F01AtanDown ^ 2) = (q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanDown) := pow_two q11EdgeS003G017082F01AtanDown
  have hBridge10 : (q11EdgeS003G017082F01AtanDown ^ 2) = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8021216526239747749482169032499908228195331230918914518812818703586238898694129364641 : Int) * (1682906779572593618761 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (13498959672428600264478690880169767704270414535446620124908517424052327928806913694702036611505063907629801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F01AtanP4 * (q11EdgeS003G017082F01AtanDown ^ 2)) = N3.frac (13498959672428600264478690880169767704270414535446620124908517424052327928806913694702036611505063907629801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13498959672428600264478690880169767704270414535446620124908517424052327928806913694702036611505063907629801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (13498959672428600264478690880169767704270414535446620124908517424052327928806913694702036611505063907629801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F01AtanP4 * (q11EdgeS003G017082F01AtanDown ^ 2)) = q11EdgeS003G017082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F01AtanDown ^ 2) 4 q11EdgeS003G017082F01AtanP4 q11EdgeS003G017082F01AtanP5 q11EdgeS003G017082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c34e3deb288df41e : q11EdgeS003G017082F01AtanP6 = N3.frac (22717490749907128946917077166114954036620243374660196733007325652445138148029728868663812488293309339996816754867298192916296561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G017082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F01AtanP6_exact : (q11EdgeS003G017082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G017082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G017082F01AtanP6 = N3.frac (22717490749907128946917077166114954036620243374660196733007325652445138148029728868663812488293309339996816754867298192916296561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c34e3deb288df41e
  have hBridge2 : q11EdgeS003G017082F01AtanP5 = N3.frac (13498959672428600264478690880169767704270414535446620124908517424052327928806913694702036611505063907629801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b3e2f38d64087c2e
  have hBridge3 : q11EdgeS003G017082F01AtanDown = N3.frac (41023246819) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41023246819 : Int) * (41023246819 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1682906779572593618761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanDown) = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F01AtanDown ^ 2) = (q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanDown) := pow_two q11EdgeS003G017082F01AtanDown
  have hBridge10 : (q11EdgeS003G017082F01AtanDown ^ 2) = N3.frac (1682906779572593618761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13498959672428600264478690880169767704270414535446620124908517424052327928806913694702036611505063907629801 : Int) * (1682906779572593618761 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (22717490749907128946917077166114954036620243374660196733007325652445138148029728868663812488293309339996816754867298192916296561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F01AtanP5 * (q11EdgeS003G017082F01AtanDown ^ 2)) = N3.frac (22717490749907128946917077166114954036620243374660196733007325652445138148029728868663812488293309339996816754867298192916296561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22717490749907128946917077166114954036620243374660196733007325652445138148029728868663812488293309339996816754867298192916296561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (22717490749907128946917077166114954036620243374660196733007325652445138148029728868663812488293309339996816754867298192916296561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F01AtanP5 * (q11EdgeS003G017082F01AtanDown ^ 2)) = q11EdgeS003G017082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F01AtanDown ^ 2) 5 q11EdgeS003G017082F01AtanP5 q11EdgeS003G017082F01AtanP6 q11EdgeS003G017082F01AtanP5_exact hBridge19
def q11EdgeS003G017082F01AtanSeries : QI := ⟨((1405757601360937140208830299428009038425120486568116517776225129538829043068089456052309166496150397613561739691363029111600267460549445388155173900401196981 : Rat) / (45045 * 2 ^ 507)), ((1405757601378109023814981220855604238705219992809961232150120755115585303335523093700789732048490094815157457419818657882396492923621531235434673251211329611 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G017082F01AtanShifted : QI := ⟨((1405757601360937140208830299428009038425120486568116517776225129538829043068089456052309166496150397613561739691363029111600267460549445388155173900401196981 : Rat) / (45045 * 2 ^ 507)), ((1405757601378109023814981220855604238705219992809961232150120755115585303335523093700789732048490094815157457419818657882396492923621531235434673251211329611 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G017082F01AtanPositive : QI := ⟨((538650509091402569705017445045702090953148918323953719366955578289515774803560162003292577381274523069148805234097162303213060433670722024644053552273097970822538323538721 : Rat) / (859165191650390625 * 2 ^ 507)), ((538650509091730097394007443759853692649589343231137332282248675896054977807834330930314565058698587305015629089804343366606991011949238596116031201891631171072320837274847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G017082F01AtanValue : QI := ⟨((1645214111489 : Rat) / 1099511627776), ((1645214111491 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f6f09b63d477ece0 : q11EdgeS003G017082F01AtanSeries.lo = N3.frac (1405757601360937140208830299428009038425120486568116517776225129538829043068089456052309166496150397613561739691363029111600267460549445388155173900401196981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_76617e2602687832 : q11EdgeS003G017082F01AtanSeries.hi = N3.frac (1405757601378109023814981220855604238705219992809961232150120755115585303335523093700789732048490094815157457419818657882396492923621531235434673251211329611) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F01AtanSeries_exact : atser q11EdgeS003G017082F01AtanRatio = q11EdgeS003G017082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G017082F01AtanRatio q11EdgeS003G017082F01AtanDown q11EdgeS003G017082F01AtanUp q11EdgeS003G017082F01AtanH0 q11EdgeS003G017082F01AtanP6 q11EdgeS003G017082F01AtanSeries
    q11EdgeS003G017082F01AtanDown_exact q11EdgeS003G017082F01AtanUp_exact q11EdgeS003G017082F01AtanH0_exact q11EdgeS003G017082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F01AtanDown = N3.frac (41023246819) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G017082F01AtanUp = N3.frac (82046493639) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G017082F01AtanH0 = N3.frac (8721624736900356086092419861735785542480747525329202921179239665463845786753604615522371083854095107469579017622326076237) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_11659c2e76d4bf0f
  have hBridge7 : q11EdgeS003G017082F01AtanP6 = N3.frac (22717490749907128946917077166114954036620243374660196733007325652445138148029728868663812488293309339996816754867298192916296561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c34e3deb288df41e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (41023246819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41023246819 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G017082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (41023246819 : Int) * (8721624736900356086092419861735785542480747525329202921179239665463845786753604615522371083854095107469579017622326076237 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (357789364244559244728758153232964984074039515287203345664071751335078335830946362880511827589055089377624870573944233150370261740103 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanH0) = N3.frac (357789364244559244728758153232964984074039515287203345664071751335078335830946362880511827589055089377624870573944233150370261740103) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (41023246819 : Int) * (22717490749907128946917077166114954036620243374660196733007325652445138148029728868663812488293309339996816754867298192916296561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (931945230141789552117038805711602822771112608530534740833256964375367113103176125928845214440790977121007402409235793359677911229303889459 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanP6) = N3.frac (931945230141789552117038805711602822771112608530534740833256964375367113103176125928845214440790977121007402409235793359677911229303889459) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (931945230141789552117038805711602822771112608530534740833256964375367113103176125928845214440790977121007402409235793359677911229303889459 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (931945230141789552117038805711602822771112608530534740833256964375367113103176125928845214440790977121007402409235793359677911229303889459 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanP6) / (13 : Rat)) = N3.frac (931945230141789552117038805711602822771112608530534740833256964375367113103176125928845214440790977121007402409235793359677911229303889459) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((357789364244559244728758153232964984074039515287203345664071751335078335830946362880511827589055089377624870573944233150370261740103 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (931945230141789552117038805711602822771112608530534740833256964375367113103176125928845214440790977121007402409235793359677911229303889459 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1405757601360937140208830299428009038425120486568116517776225129538829043068089456052309166496150397613561739691363029111600267460549445388155173900401196981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanH0) - ((q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanP6) / (13 : Rat))) = N3.frac (1405757601360937140208830299428009038425120486568116517776225129538829043068089456052309166496150397613561739691363029111600267460549445388155173900401196981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((357789364244559244728758153232964984074039515287203345664071751335078335830946362880511827589055089377624870573944233150370261740103 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (931945230141789552117038805711602822771112608530534740833256964375367113103176125928845214440790977121007402409235793359677911229303889459 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1405757601360943598589275182029605209504044067975678321586602246144583017538852577346402971506703084510897814372834477692898963464597427956079992976355147851 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanH0) + ((q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanP6) / (13 : Rat))) = N3.frac (1405757601360943598589275182029605209504044067975678321586602246144583017538852577346402971506703084510897814372834477692898963464597427956079992976355147851) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((82046493639 : Int) * 549755813888 - (41023246819 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G017082F01AtanUp - q11EdgeS003G017082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1405757601360943598589275182029605209504044067975678321586602246144583017538852577346402971506703084510897814372834477692898963464597427956079992976355147851 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1405757601378109023814981220855604238705219992809961232150120755115585303335523093700789732048490094815157457419818657882396492923621531235434673251211329611 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanH0) + ((q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G017082F01AtanUp - q11EdgeS003G017082F01AtanDown)) = N3.frac (1405757601378109023814981220855604238705219992809961232150120755115585303335523093700789732048490094815157457419818657882396492923621531235434673251211329611) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G017082F01AtanSeries.lo = N3.frac (1405757601360937140208830299428009038425120486568116517776225129538829043068089456052309166496150397613561739691363029111600267460549445388155173900401196981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f6f09b63d477ece0
  have hBridge52 : q11EdgeS003G017082F01AtanSeries.hi = N3.frac (1405757601378109023814981220855604238705219992809961232150120755115585303335523093700789732048490094815157457419818657882396492923621531235434673251211329611) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76617e2602687832
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1405757601360937140208830299428009038425120486568116517776225129538829043068089456052309166496150397613561739691363029111600267460549445388155173900401196981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1405757601360937140208830299428009038425120486568116517776225129538829043068089456052309166496150397613561739691363029111600267460549445388155173900401196981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanH0) - ((q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanP6) / (13 : Rat))) = q11EdgeS003G017082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1405757601378109023814981220855604238705219992809961232150120755115585303335523093700789732048490094815157457419818657882396492923621531235434673251211329611 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1405757601378109023814981220855604238705219992809961232150120755115585303335523093700789732048490094815157457419818657882396492923621531235434673251211329611 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanH0) + ((q11EdgeS003G017082F01AtanDown * q11EdgeS003G017082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G017082F01AtanUp - q11EdgeS003G017082F01AtanDown)) = q11EdgeS003G017082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3341aaa497a5c9ea : q11EdgeS003G017082F01AtanShifted.lo = N3.frac (1405757601360937140208830299428009038425120486568116517776225129538829043068089456052309166496150397613561739691363029111600267460549445388155173900401196981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_120e1d52373f5fb3 : q11EdgeS003G017082F01AtanShifted.hi = N3.frac (1405757601378109023814981220855604238705219992809961232150120755115585303335523093700789732048490094815157457419818657882396492923621531235434673251211329611) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F01AtanShifted_exact : atanS q11EdgeS003G017082F01AtanReduced = q11EdgeS003G017082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G017082F01AtanReduced q11EdgeS003G017082F01AtanRatio q11EdgeS003G017082F01AtanIndex q11EdgeS003G017082F01AtanSeries q11EdgeS003G017082F01AtanShifted
    q11EdgeS003G017082F01AtanIndex_exact q11EdgeS003G017082F01AtanRatio_exact q11EdgeS003G017082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F01AtanSeries.lo = N3.frac (1405757601360937140208830299428009038425120486568116517776225129538829043068089456052309166496150397613561739691363029111600267460549445388155173900401196981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f6f09b63d477ece0
  have hBridge5 : q11EdgeS003G017082F01AtanSeries.hi = N3.frac (1405757601378109023814981220855604238705219992809961232150120755115585303335523093700789732048490094815157457419818657882396492923621531235434673251211329611) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76617e2602687832
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1405757601360937140208830299428009038425120486568116517776225129538829043068089456052309166496150397613561739691363029111600267460549445388155173900401196981 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1405757601360937140208830299428009038425120486568116517776225129538829043068089456052309166496150397613561739691363029111600267460549445388155173900401196981 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G017082F01AtanSeries.lo) = N3.frac (1405757601360937140208830299428009038425120486568116517776225129538829043068089456052309166496150397613561739691363029111600267460549445388155173900401196981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1405757601378109023814981220855604238705219992809961232150120755115585303335523093700789732048490094815157457419818657882396492923621531235434673251211329611 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1405757601378109023814981220855604238705219992809961232150120755115585303335523093700789732048490094815157457419818657882396492923621531235434673251211329611 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G017082F01AtanSeries.hi) = N3.frac (1405757601378109023814981220855604238705219992809961232150120755115585303335523093700789732048490094815157457419818657882396492923621531235434673251211329611) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G017082F01AtanShifted.lo = N3.frac (1405757601360937140208830299428009038425120486568116517776225129538829043068089456052309166496150397613561739691363029111600267460549445388155173900401196981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3341aaa497a5c9ea
  have hBridge17 : q11EdgeS003G017082F01AtanShifted.hi = N3.frac (1405757601378109023814981220855604238705219992809961232150120755115585303335523093700789732048490094815157457419818657882396492923621531235434673251211329611) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_120e1d52373f5fb3
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1405757601360937140208830299428009038425120486568116517776225129538829043068089456052309166496150397613561739691363029111600267460549445388155173900401196981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1405757601360937140208830299428009038425120486568116517776225129538829043068089456052309166496150397613561739691363029111600267460549445388155173900401196981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G017082F01AtanSeries.lo) = q11EdgeS003G017082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1405757601378109023814981220855604238705219992809961232150120755115585303335523093700789732048490094815157457419818657882396492923621531235434673251211329611 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1405757601378109023814981220855604238705219992809961232150120755115585303335523093700789732048490094815157457419818657882396492923621531235434673251211329611 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G017082F01AtanSeries.hi) = q11EdgeS003G017082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G017082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d83fa2ec70580868 : q11EdgeS003G017082F01AtanPositive.lo = N3.frac (538650509091402569705017445045702090953148918323953719366955578289515774803560162003292577381274523069148805234097162303213060433670722024644053552273097970822538323538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a080438f19e88495 : q11EdgeS003G017082F01AtanPositive.hi = N3.frac (538650509091730097394007443759853692649589343231137332282248675896054977807834330930314565058698587305015629089804343366606991011949238596116031201891631171072320837274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F01AtanPositive_exact : atanP q11EdgeS003G017082F01AtanMagnitude = q11EdgeS003G017082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G017082F01AtanMagnitude q11EdgeS003G017082F01AtanReduced q11EdgeS003G017082F01AtanShifted q11EdgeS003G017082F01AtanPositive
    q11EdgeS003G017082F01AtanReduced_exact q11EdgeS003G017082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F01AtanMagnitude = N3.frac (19642597854911081164109) (1465747372950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1465747372950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465747372949999999999 rfl
  have hInt7 : (1 : Int) * 1465747372950000000000 < (19642597854911081164109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18176850481961081164108 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G017082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G017082F01AtanShifted.lo = N3.frac (1405757601360937140208830299428009038425120486568116517776225129538829043068089456052309166496150397613561739691363029111600267460549445388155173900401196981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3341aaa497a5c9ea
  have hBridge24 : q11EdgeS003G017082F01AtanShifted.hi = N3.frac (1405757601378109023814981220855604238705219992809961232150120755115585303335523093700789732048490094815157457419818657882396492923621531235434673251211329611) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_120e1d52373f5fb3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1405757601378109023814981220855604238705219992809961232150120755115585303335523093700789732048490094815157457419818657882396492923621531235434673251211329611 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (538650509091402569705017445045702090953148918323953719366955578289515774803560162003292577381274523069148805234097162303213060433670722024644053552273097970822538323538721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082F01AtanShifted.hi) = N3.frac (538650509091402569705017445045702090953148918323953719366955578289515774803560162003292577381274523069148805234097162303213060433670722024644053552273097970822538323538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1405757601360937140208830299428009038425120486568116517776225129538829043068089456052309166496150397613561739691363029111600267460549445388155173900401196981 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (538650509091730097394007443759853692649589343231137332282248675896054977807834330930314565058698587305015629089804343366606991011949238596116031201891631171072320837274847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082F01AtanShifted.lo) = N3.frac (538650509091730097394007443759853692649589343231137332282248675896054977807834330930314565058698587305015629089804343366606991011949238596116031201891631171072320837274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G017082F01AtanPositive.lo = N3.frac (538650509091402569705017445045702090953148918323953719366955578289515774803560162003292577381274523069148805234097162303213060433670722024644053552273097970822538323538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d83fa2ec70580868
  have hBridge46 : q11EdgeS003G017082F01AtanPositive.hi = N3.frac (538650509091730097394007443759853692649589343231137332282248675896054977807834330930314565058698587305015629089804343366606991011949238596116031201891631171072320837274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a080438f19e88495
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (538650509091402569705017445045702090953148918323953719366955578289515774803560162003292577381274523069148805234097162303213060433670722024644053552273097970822538323538721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (538650509091402569705017445045702090953148918323953719366955578289515774803560162003292577381274523069148805234097162303213060433670722024644053552273097970822538323538721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082F01AtanShifted.hi) = q11EdgeS003G017082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (538650509091730097394007443759853692649589343231137332282248675896054977807834330930314565058698587305015629089804343366606991011949238596116031201891631171072320837274847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (538650509091730097394007443759853692649589343231137332282248675896054977807834330930314565058698587305015629089804343366606991011949238596116031201891631171072320837274847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082F01AtanShifted.lo) = q11EdgeS003G017082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G017082F01AtanValue_exact : atanI q11EdgeS003G017082F01AtanArgument = q11EdgeS003G017082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G017082F01AtanArgument q11EdgeS003G017082F01AtanMagnitude q11EdgeS003G017082F01AtanPositive q11EdgeS003G017082F01AtanValue
    q11EdgeS003G017082F01AtanMagnitude_exact q11EdgeS003G017082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F01AtanArgument = N3.frac (19642597854911081164109) (1465747372950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1465747372950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465747372949999999999 rfl
  have hInt7 : (0 : Int) * 1465747372950000000000 ≤ (19642597854911081164109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19642597854911081164109 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G017082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082F01AtanPositive.lo = N3.frac (538650509091402569705017445045702090953148918323953719366955578289515774803560162003292577381274523069148805234097162303213060433670722024644053552273097970822538323538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d83fa2ec70580868
  have hBridge10 : q11EdgeS003G017082F01AtanPositive.hi = N3.frac (538650509091730097394007443759853692649589343231137332282248675896054977807834330930314565058698587305015629089804343366606991011949238596116031201891631171072320837274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a080438f19e88495
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1645214111489 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (538650509091402569705017445045702090953148918323953719366955578289515774803560162003292577381274523069148805234097162303213060433670722024644053552273097970822538323538721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 220182017111524593062718754297651969276221380103017967502734404996559366617415643365890380706122319353447179590125341090336424737547712597643666446838865742201263275114496 rfl
  have hInt13 : (538650509091402569705017445045702090953148918323953719366955578289515774803560162003292577381274523069148805234097162303213060433670722024644053552273097970822538323538721 : Int) * 1099511627776 < ((1645214111489 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 139803041317874114297496406575392961904439364438021713752819451634032300518933393071406741629864869999242494937525887910176737667504551880108246456636334257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G017082F01AtanPositive.lo) = N3.frac (1645214111489) 1099511627776 := root129_rdn_cert (1645214111489 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1645214111491 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (538650509091730097394007443759853692649589343231137332282248675896054977807834330930314565058698587305015629089804343366606991011949238596116031201891631171072320837274847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 220317461145230845283478101515421652802108587768588839750349225553168661820611630276139732981652229944428703687097369331576005722240238021855778007500607210190240871350271 rfl
  have hInt17 : (538650509091730097394007443759853692649589343231137332282248675896054977807834330930314565058698587305015629089804343366606991011949238596116031201891631171072320837274847 : Int) * 1099511627776 ≤ (1645214111491 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 139667597284167862076737059357623278378552156772450841505204631077423005315737406161157389354334959408260970840553859668937156682812026455896134895974592789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G017082F01AtanPositive.hi) = N3.frac (1645214111491) 1099511627776 := root129_rup_cert (1645214111491 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G017082F01AtanValue.lo = N3.frac (1645214111489) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G017082F01AtanValue.hi = N3.frac (1645214111491) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1645214111489 : Int) * 1099511627776 = (1645214111489 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G017082F01AtanPositive.lo) = q11EdgeS003G017082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1645214111491 : Int) * 1099511627776 = (1645214111491 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G017082F01AtanPositive.hi) = q11EdgeS003G017082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G017082F01 : EV := ⟨⟨((1982284735909 : Rat) / 1099511627776), ((991142367957 : Rat) / 549755813888)⟩, ⟨((2979202832551 : Rat) / 2199023255552), ((2979202832553 : Rat) / 2199023255552)⟩, ⟨((1645214111489 : Rat) / 1099511627776), ((1645214111491 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G017082F01AtU_exact : edge q11EdgeS003G017082F01U q11EdgeS003G017082Y = q11EdgeS003G017082F01 := by
  refine q11Edge082_exact q11EdgeS003G017082F01U q11EdgeS003G017082Y q11EdgeS003G017082F01LogArgument q11EdgeS003G017082F01AtanArgument q11EdgeS003G017082F01LogValue q11EdgeS003G017082F01AtanValue q11EdgeS003G017082F01
    q11EdgeS003G017082F01LogArgument_exact q11EdgeS003G017082F01AtanArgument_exact q11EdgeS003G017082F01LogValue_exact q11EdgeS003G017082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F01U = N3.frac (19642597854911081164109) (5081936475708313205000) := rfl
  have hBridge5 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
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
  have hInt17 : 0 < (5081936475708313205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5081936475708313204999 rfl
  have hInt18 : (0 : Int) * 5081936475708313205000 ≤ (19642597854911081164109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19642597854911081164109 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G017082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1016387295141662641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016387295141662640 rfl
  have hInt22 : (0 : Int) * 1016387295141662641 ≤ (293149474590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293149474590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G017082F01LogValue.lo = N3.frac (2979202832551) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G017082F01LogValue.hi = N3.frac (2979202832553) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2979202832551 : Int) * (2199023255552 : Int) = (2979202832551 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F01LogValue.lo) = N3.frac (2979202832551) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2979202832553 : Int) * (2199023255552 : Int) = (2979202832553 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F01LogValue.hi) = N3.frac (2979202832553) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G017082F01AtanValue.lo = N3.frac (1645214111489) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G017082F01AtanValue.hi = N3.frac (1645214111491) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2979202832551 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (780179576999 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F01LogValue.lo) - (1 : Rat)) = N3.frac (780179576999) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11175296493320552269209571164160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19642597854911081164109 : Int) * (780179576999 : Int) * (11175296493320552269209571164160000 : Int) = (15324753685605992077372316120728891 : Int) * 5081936475708313205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F01LogValue.lo) - (1 : Rat))) = N3.frac (15324753685605992077372316120728891) (11175296493320552269209571164160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8730700385406681460319977472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (293149474590000000 : Int) * (1645214111489 : Int) * (8730700385406681460319977472 : Int) = (3767919159148859629410234375 : Int) * 1016387295141662641 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G017082Y * q11EdgeS003G017082F01AtanValue.lo) = N3.frac (3767919159148859629410234375) (8730700385406681460319977472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11175296493320552269209571164160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8730700385406681460319977472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11175296493320552269209571164160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15324753685605992077372316120728891 : Int) * 8730700385406681460319977472 + (3767919159148859629410234375 : Int) * 11175296493320552269209571164160000) * (11175296493320552269209571164160000 : Int) = (20147690209316532403017416120728891 : Int) * 11175296493320552269209571164160000 * 8730700385406681460319977472 := rfl
  have hBridge57 : ((q11EdgeS003G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F01AtanValue.lo)) = N3.frac (20147690209316532403017416120728891) (11175296493320552269209571164160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2979202832553 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (780179577001 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F01LogValue.hi) - (1 : Rat)) = N3.frac (780179577001) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11175296493320552269209571164160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19642597854911081164109 : Int) * (780179577001 : Int) * (11175296493320552269209571164160000 : Int) = (15324753685645277273082138283057109 : Int) * 5081936475708313205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F01LogValue.hi) - (1 : Rat))) = N3.frac (15324753685645277273082138283057109) (11175296493320552269209571164160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8730700385406681460319977472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (293149474590000000 : Int) * (1645214111491 : Int) * (8730700385406681460319977472 : Int) = (3767919159153440089950703125 : Int) * 1016387295141662641 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G017082Y * q11EdgeS003G017082F01AtanValue.hi) = N3.frac (3767919159153440089950703125) (8730700385406681460319977472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11175296493320552269209571164160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8730700385406681460319977472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11175296493320552269209571164160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15324753685645277273082138283057109 : Int) * 8730700385406681460319977472 + (3767919159153440089950703125 : Int) * 11175296493320552269209571164160000) * (11175296493320552269209571164160000 : Int) = (20147690209361680588219038283057109 : Int) * 11175296493320552269209571164160000 * 8730700385406681460319977472 := rfl
  have hBridge77 : ((q11EdgeS003G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F01AtanValue.hi)) = N3.frac (20147690209361680588219038283057109) (11175296493320552269209571164160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11175296493320552269209571164160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1982284735909 : Int) * 11175296493320552269209571164160000 ≤ (20147690209316532403017416120728891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5493965417402605658118993179836416 rfl
  have hInt80 : (20147690209316532403017416120728891 : Int) * 1099511627776 < ((1982284735909 : Int)+1) * 11175296493320552269209571164160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5681331075917946611090577984323583 rfl
  have hBridge81 : (rdn ((q11EdgeS003G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F01AtanValue.lo))) = N3.frac (1982284735909) 1099511627776 := root129_rdn_cert (1982284735909 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11175296493320552269209571164160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1982284735914 : Int)-1) * 11175296493320552269209571164160000 < (20147690209361680588219038283057109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10433734046288295038496587680579583 rfl
  have hInt84 : (20147690209361680588219038283057109 : Int) * 1099511627776 ≤ (1982284735914 : Int) * 11175296493320552269209571164160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 741562447032257230712983483580416 rfl
  have hBridge85 : (rup ((q11EdgeS003G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F01AtanValue.hi))) = N3.frac (1982284735914) 1099511627776 := root129_rup_cert (1982284735914 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G017082F01.g.lo = N3.frac (1982284735909) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1982284735909 : Int) * 1099511627776 = (1982284735909 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F01AtanValue.lo))) = q11EdgeS003G017082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G017082F01.g.hi = N3.frac (991142367957) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1982284735914 : Int) * 549755813888 = (991142367957 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F01AtanValue.hi))) = q11EdgeS003G017082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G017082F01.l.lo = N3.frac (2979202832551) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2979202832551 : Int) * 2199023255552 = (2979202832551 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F01LogValue.lo) = q11EdgeS003G017082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G017082F01.l.hi = N3.frac (2979202832553) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2979202832553 : Int) * 2199023255552 = (2979202832553 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F01LogValue.hi) = q11EdgeS003G017082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G017082F01.a.lo = N3.frac (1645214111489) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1645214111489 : Int) * 1099511627776 = (1645214111489 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G017082F01AtanValue.lo = q11EdgeS003G017082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G017082F01.a.hi = N3.frac (1645214111491) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1645214111491 : Int) * 1099511627776 = (1645214111491 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G017082F01AtanValue.hi = q11EdgeS003G017082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G017082F01_exact : edge (q11EdgeS003G017082X + frequencyEdge 1) q11EdgeS003G017082Y = q11EdgeS003G017082F01 := by
  rw [q11EdgeS003G017082F01U_exact]
  exact q11EdgeS003G017082F01AtU_exact

end Li2Lean.P0.Q11Data
end
