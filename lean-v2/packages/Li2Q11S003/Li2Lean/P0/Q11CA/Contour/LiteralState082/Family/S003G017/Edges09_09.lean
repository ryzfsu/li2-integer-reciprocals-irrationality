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
def q11EdgeS003G017082F00U : Rat := ((14560661379202767959109 : Rat) / 5081936475708313205000)
def q11EdgeS003G017082F00LogArgument : Rat := ((214161275161116879214937749947863229096073881 : Rat) / 25826078343134631049929012346377372025000000)
def q11EdgeS003G017082F00AtanArgument : Rat := ((693364827581084188529 : Rat) / 69797493950000000000)
theorem q11EdgeS003G017082F00U_exact : q11EdgeS003G017082X + frequencyEdge 0 = q11EdgeS003G017082F00U := by
  have hBridge1 : q11EdgeS003G017082X = N3.frac (12019693141348611356609) (5081936475708313205000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019693141348611356609 : Int) * 2 + (1 : Int) * 5081936475708313205000) * (5081936475708313205000 : Int) = (14560661379202767959109 : Int) * 5081936475708313205000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G017082X + frequencyEdge 0) = N3.frac (14560661379202767959109) (5081936475708313205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G017082F00U = N3.frac (14560661379202767959109) (5081936475708313205000) := rfl
  have hInt9 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14560661379202767959109 : Int) * 5081936475708313205000 = (14560661379202767959109 : Int) * 5081936475708313205000 := rfl
  have hBridge12 : (q11EdgeS003G017082X + frequencyEdge 0) = q11EdgeS003G017082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G017082F00LogArgument_exact : q11EdgeS003G017082F00U ^ 2 + q11EdgeS003G017082Y ^ 2 = q11EdgeS003G017082F00LogArgument := by
  have hBridge1 : q11EdgeS003G017082F00U = N3.frac (14560661379202767959109) (5081936475708313205000) := rfl
  have hInt2 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14560661379202767959109 : Int) * (14560661379202767959109 : Int) * (25826078343134631049929012346377372025000000 : Int) = (212012859799807052823235249947863229096073881 : Int) * 5081936475708313205000 * 5081936475708313205000 := rfl
  have hBridge6 : (q11EdgeS003G017082F00U * q11EdgeS003G017082F00U) = N3.frac (212012859799807052823235249947863229096073881) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F00U ^ 2) = (q11EdgeS003G017082F00U * q11EdgeS003G017082F00U) := pow_two q11EdgeS003G017082F00U
  have hBridge8 : (q11EdgeS003G017082F00U ^ 2) = N3.frac (212012859799807052823235249947863229096073881) (25826078343134631049929012346377372025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((212012859799807052823235249947863229096073881 : Int) * 1033043133725385241997160493855094881 + (85936614452393055668100000000000000 : Int) * 25826078343134631049929012346377372025000000) * (25826078343134631049929012346377372025000000 : Int) = (214161275161116879214937749947863229096073881 : Int) * 25826078343134631049929012346377372025000000 * 1033043133725385241997160493855094881 := rfl
  have hBridge21 : ((q11EdgeS003G017082F00U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = N3.frac (214161275161116879214937749947863229096073881) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G017082F00LogArgument = N3.frac (214161275161116879214937749947863229096073881) (25826078343134631049929012346377372025000000) := rfl
  have hInt23 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (214161275161116879214937749947863229096073881 : Int) * 25826078343134631049929012346377372025000000 = (214161275161116879214937749947863229096073881 : Int) * 25826078343134631049929012346377372025000000 := rfl
  have hBridge26 : ((q11EdgeS003G017082F00U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = q11EdgeS003G017082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G017082F00AtanArgument_exact : q11EdgeS003G017082F00U / q11EdgeS003G017082Y = q11EdgeS003G017082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G017082F00U = N3.frac (14560661379202767959109) (5081936475708313205000) := rfl
  have hBridge2 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69797493950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (293149474590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14560661379202767959109 : Int) * 1016387295141662641 * (69797493950000000000 : Int) = (693364827581084188529 : Int) * 5081936475708313205000 * (293149474590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G017082F00U / q11EdgeS003G017082Y) = N3.frac (693364827581084188529) (69797493950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G017082F00AtanArgument = N3.frac (693364827581084188529) (69797493950000000000) := rfl
  have hInt10 : (69797493950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (69797493950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (693364827581084188529 : Int) * 69797493950000000000 = (693364827581084188529 : Int) * 69797493950000000000 := rfl
  have hBridge13 : (q11EdgeS003G017082F00U / q11EdgeS003G017082Y) = q11EdgeS003G017082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G017082F00LogK : Int := 3
def q11EdgeS003G017082F00LogDown : Rat := ((1139704648197 : Rat) / 1099511627776)
def q11EdgeS003G017082F00LogUp : Rat := ((569852324099 : Rat) / 549755813888)
def q11EdgeS003G017082F00LogY : Rat := ((40193020421 : Rat) / 2239216275973)
theorem q11EdgeS003G017082F00LogK_exact : logRed q11EdgeS003G017082F00LogArgument = q11EdgeS003G017082F00LogK := by
  have hBridge1 : q11EdgeS003G017082F00LogArgument = N3.frac (214161275161116879214937749947863229096073881) (25826078343134631049929012346377372025000000) := rfl
  have hInt2 : (25826078343134631049929012346377372025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4902490505117496997659782662415454628668521 : Int) * 214161275161116879214937749947863229096073881 + (-40653621664565780436297991929712717774824947 : Int) * 25826078343134631049929012346377372025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G017082F00LogArgument.num = (214161275161116879214937749947863229096073881 : Int) ∧ q11EdgeS003G017082F00LogArgument.den = (25826078343134631049929012346377372025000000 : Nat) := N3.canonical hInt2 (4902490505117496997659782662415454628668521) (-40653621664565780436297991929712717774824947) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 214161275161116879214937749947863229096073881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (214161275161116879214937749947863229096073881 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 214161275161116879214937749947863229096073881 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25826078343134631049929012346377372025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25826078343134631049929012346377372025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25826078343134631049929012346377372025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (206608626745077048399432098771018976200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (214161275161116879214937749947863229096073881 : Int) * 1 * (206608626745077048399432098771018976200000000 : Int) = (214161275161116879214937749947863229096073881 : Int) * 25826078343134631049929012346377372025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G017082F00LogArgument / pow2z (3 : Int)) = N3.frac (214161275161116879214937749947863229096073881) (206608626745077048399432098771018976200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (206608626745077048399432098771018976200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206608626745077048399432098771018976199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (214161275161116879214937749947863229096073881 : Int) * 3 ≤ (4 : Int) * 206608626745077048399432098771018976200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 183950681496957555952915145240486217511778357 rfl
  have hBridge42 : (q11EdgeS003G017082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (206608626745077048399432098771018976200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206608626745077048399432098771018976199999999 rfl
  have hInt45 : (2 : Int) * 206608626745077048399432098771018976200000000 ≤ (214161275161116879214937749947863229096073881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229266571993196540845949052301551734888221643 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G017082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G017082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G017082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 214161275161116879214937749947863229096073881 : Int) - (Nat.log2 25826078343134631049929012346377372025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G017082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G017082F00LogDown_exact : rdn (q11EdgeS003G017082F00LogArgument / pow2z q11EdgeS003G017082F00LogK) = q11EdgeS003G017082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G017082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G017082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F00LogArgument = N3.frac (214161275161116879214937749947863229096073881) (25826078343134631049929012346377372025000000) := rfl
  have hInt10 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (206608626745077048399432098771018976200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214161275161116879214937749947863229096073881 : Int) * 1 * (206608626745077048399432098771018976200000000 : Int) = (214161275161116879214937749947863229096073881 : Int) * 25826078343134631049929012346377372025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F00LogArgument / pow2z q11EdgeS003G017082F00LogK) = N3.frac (214161275161116879214937749947863229096073881) (206608626745077048399432098771018976200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (206608626745077048399432098771018976200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1139704648197 : Int) * 206608626745077048399432098771018976200000000 ≤ (214161275161116879214937749947863229096073881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20133880071484355272419827207682077667718656 rfl
  have hInt18 : (214161275161116879214937749947863229096073881 : Int) * 1099511627776 < ((1139704648197 : Int)+1) * 206608626745077048399432098771018976200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186474746673592693127012271563336898532281343 rfl
  have hBridge19 : (rdn (q11EdgeS003G017082F00LogArgument / pow2z q11EdgeS003G017082F00LogK)) = N3.frac (1139704648197) 1099511627776 := root129_rdn_cert (1139704648197 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082F00LogDown = N3.frac (1139704648197) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1139704648197 : Int) * 1099511627776 = (1139704648197 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G017082F00LogArgument / pow2z q11EdgeS003G017082F00LogK)) = q11EdgeS003G017082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082F00LogUp_exact : rup (q11EdgeS003G017082F00LogArgument / pow2z q11EdgeS003G017082F00LogK) = q11EdgeS003G017082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G017082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G017082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F00LogArgument = N3.frac (214161275161116879214937749947863229096073881) (25826078343134631049929012346377372025000000) := rfl
  have hInt10 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (206608626745077048399432098771018976200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214161275161116879214937749947863229096073881 : Int) * 1 * (206608626745077048399432098771018976200000000 : Int) = (214161275161116879214937749947863229096073881 : Int) * 25826078343134631049929012346377372025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F00LogArgument / pow2z q11EdgeS003G017082F00LogK) = N3.frac (214161275161116879214937749947863229096073881) (206608626745077048399432098771018976200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (206608626745077048399432098771018976200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1139704648198 : Int)-1) * 206608626745077048399432098771018976200000000 < (214161275161116879214937749947863229096073881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20133880071484355272419827207682077667718655 rfl
  have hInt18 : (214161275161116879214937749947863229096073881 : Int) * 1099511627776 ≤ (1139704648198 : Int) * 206608626745077048399432098771018976200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186474746673592693127012271563336898532281344 rfl
  have hBridge19 : (rup (q11EdgeS003G017082F00LogArgument / pow2z q11EdgeS003G017082F00LogK)) = N3.frac (1139704648198) 1099511627776 := root129_rup_cert (1139704648198 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082F00LogUp = N3.frac (569852324099) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1139704648198 : Int) * 549755813888 = (569852324099 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G017082F00LogArgument / pow2z q11EdgeS003G017082F00LogK)) = q11EdgeS003G017082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082F00LogY_exact : logCoordinate q11EdgeS003G017082F00LogDown = q11EdgeS003G017082F00LogY := by
  have hBridge1 : q11EdgeS003G017082F00LogDown = N3.frac (1139704648197) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1139704648197 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (40193020421 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G017082F00LogDown - (1 : Rat)) = N3.frac (40193020421) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1139704648197 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2239216275973 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G017082F00LogDown + (1 : Rat)) = N3.frac (2239216275973) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40193020421 : Int) * 1099511627776 * (2239216275973 : Int) = (40193020421 : Int) * 1099511627776 * (2239216275973 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G017082F00LogDown - (1 : Rat)) / (q11EdgeS003G017082F00LogDown + (1 : Rat))) = N3.frac (40193020421) (2239216275973) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G017082F00LogDown = ((q11EdgeS003G017082F00LogDown - (1 : Rat)) / (q11EdgeS003G017082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G017082F00LogDown = N3.frac (40193020421) (2239216275973) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G017082F00LogY = N3.frac (40193020421) (2239216275973) := rfl
  have hInt23 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40193020421 : Int) * 2239216275973 = (40193020421 : Int) * 2239216275973 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G017082F00LogDown = q11EdgeS003G017082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G017082F00LogH0 : Rat := ((10982730044380880926436379632601509531917632193778267291226862829270106096636268687960809923888776080695820526160463359965872652 : Rat) / 10981550442177695081429257589931889880146445004153519569348134639373221157352053593926506521779012603989305424544725982032158785)
def q11EdgeS003G017082F00LogH1 : Rat := ((730187320971310096939583206224238184043660722152315913540217944450552685912384769335838167739358617987 : Rat) / 2190138483806087770661477154786793589074127348713466832693762274279530099330897430429795523183807746665)
def q11EdgeS003G017082F00LogH2 : Rat := ((87379478270363202458554386988458615828956435550000080711486377448577718329952 : Rat) / 436796844262113014045320135382213983955165373814552104430954446260931209714385)
def q11EdgeS003G017082F00LogH3 : Rat := ((2489592164660524387936587349786588081973351813586815 : Rat) / 17422778017742284402030837959678497371076141872112613)
def q11EdgeS003G017082F00LogH4 : Rat := ((55169524146421361775219188 : Rat) / 496394863527656659212576171)
def q11EdgeS003G017082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082F00LogP1 : Rat := ((1615478890562923017241 : Rat) / 5014089530582390497096729)
def q11EdgeS003G017082F00LogP2 : Rat := ((2609772045854412602412765408319711183252081 : Rat) / 25141093820695937088067587243403315109777982499441)
def q11EdgeS003G017082F00LogP3 : Rat := ((4216031649259016326911368931626652607586703587320041703212128521 : Rat) / 126059695313741129594608985680292636062096788979668717007490460681365428489)
def q11EdgeS003G017082F00LogP4 : Rat := ((6810910131323126275075090322713339674296755405998446596346155202324541718507190830561 : Rat) / 632074598501035431648333955205423835230628383467089995005414797771870158537055535477574465565312481)
def q11EdgeS003G017082F00LogP5 : Rat := ((11002881542673656347469851367472802943528277517258711617150788370193160567734888941057509509984366912702201 : Rat) / 3169278626891109691610175350629694049104313132511838259552131209054320680332482999690189472374895412406725952249560167974649)
def q11EdgeS003G017082F00LogP6 : Rat := ((17774922867553701264799213124913226032459394525171423400323718953623376352567115017544169125038125636146329809276421035421647441 : Rat) / 15891046782593247309737261157535344740787379787275973824036771031864428819776154748386400561672688363111212145781723937166838665218277019998572823121)
theorem q11EdgeS003G017082F00LogH6_exact : hsum (q11EdgeS003G017082F00LogY ^ 2) 6 0 = q11EdgeS003G017082F00LogH6 := by
  have hBridge1 : q11EdgeS003G017082F00LogY = N3.frac (40193020421) (2239216275973) := rfl
  have hInt2 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40193020421 : Int) * (40193020421 : Int) * (5014089530582390497096729 : Int) = (1615478890562923017241 : Int) * 2239216275973 * 2239216275973 := rfl
  have hBridge6 : (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogY) = N3.frac (1615478890562923017241) (5014089530582390497096729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F00LogY ^ 2) = (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogY) := pow_two q11EdgeS003G017082F00LogY
  have hBridge8 : (q11EdgeS003G017082F00LogY ^ 2) = N3.frac (1615478890562923017241) (5014089530582390497096729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G017082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G017082F00LogH5_exact : hsum (q11EdgeS003G017082F00LogY ^ 2) 5 1 = q11EdgeS003G017082F00LogH5 := by
  have hBridge1 : q11EdgeS003G017082F00LogY = N3.frac (40193020421) (2239216275973) := rfl
  have hInt2 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40193020421 : Int) * (40193020421 : Int) * (5014089530582390497096729 : Int) = (1615478890562923017241 : Int) * 2239216275973 * 2239216275973 := rfl
  have hBridge6 : (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogY) = N3.frac (1615478890562923017241) (5014089530582390497096729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F00LogY ^ 2) = (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogY) := pow_two q11EdgeS003G017082F00LogY
  have hBridge8 : (q11EdgeS003G017082F00LogY ^ 2) = N3.frac (1615478890562923017241) (5014089530582390497096729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1615478890562923017241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5014089530582390497096729 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G017082F00LogY ^ 2) * q11EdgeS003G017082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082F00LogY ^ 2) * q11EdgeS003G017082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082F00LogY ^ 2) * q11EdgeS003G017082F00LogH6)) = q11EdgeS003G017082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F00LogY ^ 2) 5 0 q11EdgeS003G017082F00LogH6 q11EdgeS003G017082F00LogH5 q11EdgeS003G017082F00LogH6_exact hBridge32
theorem q11EdgeS003G017082F00LogH4_exact : hsum (q11EdgeS003G017082F00LogY ^ 2) 4 2 = q11EdgeS003G017082F00LogH4 := by
  have hBridge1 : q11EdgeS003G017082F00LogY = N3.frac (40193020421) (2239216275973) := rfl
  have hInt2 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40193020421 : Int) * (40193020421 : Int) * (5014089530582390497096729 : Int) = (1615478890562923017241 : Int) * 2239216275973 * 2239216275973 := rfl
  have hBridge6 : (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogY) = N3.frac (1615478890562923017241) (5014089530582390497096729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F00LogY ^ 2) = (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogY) := pow_two q11EdgeS003G017082F00LogY
  have hBridge8 : (q11EdgeS003G017082F00LogY ^ 2) = N3.frac (1615478890562923017241) (5014089530582390497096729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F00LogH4 = N3.frac (55169524146421361775219188) (496394863527656659212576171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55154984836406295468064019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1615478890562923017241 : Int) * (1 : Int) * (55154984836406295468064019 : Int) = (1615478890562923017241 : Int) * 5014089530582390497096729 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G017082F00LogY ^ 2) * q11EdgeS003G017082F00LogH5) = N3.frac (1615478890562923017241) (55154984836406295468064019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55154984836406295468064019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (496394863527656659212576171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55154984836406295468064019 + (1615478890562923017241 : Int) * 9) * (496394863527656659212576171 : Int) = (55169524146421361775219188 : Int) * 9 * 55154984836406295468064019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082F00LogY ^ 2) * q11EdgeS003G017082F00LogH5)) = N3.frac (55169524146421361775219188) (496394863527656659212576171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (496394863527656659212576171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (496394863527656659212576171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55169524146421361775219188 : Int) * 496394863527656659212576171 = (55169524146421361775219188 : Int) * 496394863527656659212576171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082F00LogY ^ 2) * q11EdgeS003G017082F00LogH5)) = q11EdgeS003G017082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F00LogY ^ 2) 4 1 q11EdgeS003G017082F00LogH5 q11EdgeS003G017082F00LogH4 q11EdgeS003G017082F00LogH5_exact hBridge32
theorem q11EdgeS003G017082F00LogH3_exact : hsum (q11EdgeS003G017082F00LogY ^ 2) 3 3 = q11EdgeS003G017082F00LogH3 := by
  have hBridge1 : q11EdgeS003G017082F00LogY = N3.frac (40193020421) (2239216275973) := rfl
  have hInt2 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40193020421 : Int) * (40193020421 : Int) * (5014089530582390497096729 : Int) = (1615478890562923017241 : Int) * 2239216275973 * 2239216275973 := rfl
  have hBridge6 : (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogY) = N3.frac (1615478890562923017241) (5014089530582390497096729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F00LogY ^ 2) = (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogY) := pow_two q11EdgeS003G017082F00LogY
  have hBridge8 : (q11EdgeS003G017082F00LogY ^ 2) = N3.frac (1615478890562923017241) (5014089530582390497096729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F00LogH3 = N3.frac (2489592164660524387936587349786588081973351813586815) (17422778017742284402030837959678497371076141872112613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F00LogH4 = N3.frac (55169524146421361775219188) (496394863527656659212576171) := rfl
  have hInt19 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (496394863527656659212576171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2488968288248897771718691137096928195868020267444659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1615478890562923017241 : Int) * (55169524146421361775219188 : Int) * (2488968288248897771718691137096928195868020267444659 : Int) = (89125201660945173985173241379983729333078020308 : Int) * 5014089530582390497096729 * 496394863527656659212576171 := rfl
  have hBridge23 : ((q11EdgeS003G017082F00LogY ^ 2) * q11EdgeS003G017082F00LogH4) = N3.frac (89125201660945173985173241379983729333078020308) (2488968288248897771718691137096928195868020267444659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2488968288248897771718691137096928195868020267444659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17422778017742284402030837959678497371076141872112613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2488968288248897771718691137096928195868020267444659 + (89125201660945173985173241379983729333078020308 : Int) * 7) * (17422778017742284402030837959678497371076141872112613 : Int) = (2489592164660524387936587349786588081973351813586815 : Int) * 7 * 2488968288248897771718691137096928195868020267444659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082F00LogY ^ 2) * q11EdgeS003G017082F00LogH4)) = N3.frac (2489592164660524387936587349786588081973351813586815) (17422778017742284402030837959678497371076141872112613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17422778017742284402030837959678497371076141872112613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17422778017742284402030837959678497371076141872112613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2489592164660524387936587349786588081973351813586815 : Int) * 17422778017742284402030837959678497371076141872112613 = (2489592164660524387936587349786588081973351813586815 : Int) * 17422778017742284402030837959678497371076141872112613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082F00LogY ^ 2) * q11EdgeS003G017082F00LogH4)) = q11EdgeS003G017082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F00LogY ^ 2) 3 2 q11EdgeS003G017082F00LogH4 q11EdgeS003G017082F00LogH3 q11EdgeS003G017082F00LogH4_exact hBridge32
theorem q11EdgeS003G017082F00LogH2_exact : hsum (q11EdgeS003G017082F00LogY ^ 2) 2 4 = q11EdgeS003G017082F00LogH2 := by
  have hBridge1 : q11EdgeS003G017082F00LogY = N3.frac (40193020421) (2239216275973) := rfl
  have hInt2 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40193020421 : Int) * (40193020421 : Int) * (5014089530582390497096729 : Int) = (1615478890562923017241 : Int) * 2239216275973 * 2239216275973 := rfl
  have hBridge6 : (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogY) = N3.frac (1615478890562923017241) (5014089530582390497096729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F00LogY ^ 2) = (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogY) := pow_two q11EdgeS003G017082F00LogY
  have hBridge8 : (q11EdgeS003G017082F00LogY ^ 2) = N3.frac (1615478890562923017241) (5014089530582390497096729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F00LogH2 = N3.frac (87379478270363202458554386988458615828956435550000080711486377448577718329952) (436796844262113014045320135382213983955165373814552104430954446260931209714385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F00LogH3 = N3.frac (2489592164660524387936587349786588081973351813586815) (17422778017742284402030837959678497371076141872112613) := rfl
  have hInt19 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17422778017742284402030837959678497371076141872112613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87359368852422602809064027076442796791033074762910420886190889252186241942877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1615478890562923017241 : Int) * (2489592164660524387936587349786588081973351813586815 : Int) * (87359368852422602809064027076442796791033074762910420886190889252186241942877 : Int) = (4021883588119929898071982403163807584672157417931965059097639278295277415 : Int) * 5014089530582390497096729 * 17422778017742284402030837959678497371076141872112613 := rfl
  have hBridge23 : ((q11EdgeS003G017082F00LogY ^ 2) * q11EdgeS003G017082F00LogH3) = N3.frac (4021883588119929898071982403163807584672157417931965059097639278295277415) (87359368852422602809064027076442796791033074762910420886190889252186241942877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (87359368852422602809064027076442796791033074762910420886190889252186241942877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (436796844262113014045320135382213983955165373814552104430954446260931209714385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 87359368852422602809064027076442796791033074762910420886190889252186241942877 + (4021883588119929898071982403163807584672157417931965059097639278295277415 : Int) * 5) * (436796844262113014045320135382213983955165373814552104430954446260931209714385 : Int) = (87379478270363202458554386988458615828956435550000080711486377448577718329952 : Int) * 5 * 87359368852422602809064027076442796791033074762910420886190889252186241942877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082F00LogY ^ 2) * q11EdgeS003G017082F00LogH3)) = N3.frac (87379478270363202458554386988458615828956435550000080711486377448577718329952) (436796844262113014045320135382213983955165373814552104430954446260931209714385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (436796844262113014045320135382213983955165373814552104430954446260931209714385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (436796844262113014045320135382213983955165373814552104430954446260931209714385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (87379478270363202458554386988458615828956435550000080711486377448577718329952 : Int) * 436796844262113014045320135382213983955165373814552104430954446260931209714385 = (87379478270363202458554386988458615828956435550000080711486377448577718329952 : Int) * 436796844262113014045320135382213983955165373814552104430954446260931209714385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082F00LogY ^ 2) * q11EdgeS003G017082F00LogH3)) = q11EdgeS003G017082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F00LogY ^ 2) 2 3 q11EdgeS003G017082F00LogH3 q11EdgeS003G017082F00LogH2 q11EdgeS003G017082F00LogH3_exact hBridge32
theorem q11EdgeS003G017082F00LogH1_exact : hsum (q11EdgeS003G017082F00LogY ^ 2) 1 5 = q11EdgeS003G017082F00LogH1 := by
  have hBridge1 : q11EdgeS003G017082F00LogY = N3.frac (40193020421) (2239216275973) := rfl
  have hInt2 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40193020421 : Int) * (40193020421 : Int) * (5014089530582390497096729 : Int) = (1615478890562923017241 : Int) * 2239216275973 * 2239216275973 := rfl
  have hBridge6 : (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogY) = N3.frac (1615478890562923017241) (5014089530582390497096729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F00LogY ^ 2) = (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogY) := pow_two q11EdgeS003G017082F00LogY
  have hBridge8 : (q11EdgeS003G017082F00LogY ^ 2) = N3.frac (1615478890562923017241) (5014089530582390497096729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F00LogH1 = N3.frac (730187320971310096939583206224238184043660722152315913540217944450552685912384769335838167739358617987) (2190138483806087770661477154786793589074127348713466832693762274279530099330897430429795523183807746665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F00LogH2 = N3.frac (87379478270363202458554386988458615828956435550000080711486377448577718329952) (436796844262113014045320135382213983955165373814552104430954446260931209714385) := rfl
  have hInt19 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (436796844262113014045320135382213983955165373814552104430954446260931209714385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2190138483806087770661477154786793589074127348713466832693762274279530099330897430429795523183807746665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1615478890562923017241 : Int) * (87379478270363202458554386988458615828956435550000080711486377448577718329952 : Int) * (2190138483806087770661477154786793589074127348713466832693762274279530099330897430429795523183807746665 : Int) = (141159702614173385757487961973654352284939247826969308963853024042652802085625859239660011422702432 : Int) * 5014089530582390497096729 * 436796844262113014045320135382213983955165373814552104430954446260931209714385 := rfl
  have hBridge23 : ((q11EdgeS003G017082F00LogY ^ 2) * q11EdgeS003G017082F00LogH2) = N3.frac (141159702614173385757487961973654352284939247826969308963853024042652802085625859239660011422702432) (2190138483806087770661477154786793589074127348713466832693762274279530099330897430429795523183807746665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2190138483806087770661477154786793589074127348713466832693762274279530099330897430429795523183807746665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2190138483806087770661477154786793589074127348713466832693762274279530099330897430429795523183807746665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2190138483806087770661477154786793589074127348713466832693762274279530099330897430429795523183807746665 + (141159702614173385757487961973654352284939247826969308963853024042652802085625859239660011422702432 : Int) * 3) * (2190138483806087770661477154786793589074127348713466832693762274279530099330897430429795523183807746665 : Int) = (730187320971310096939583206224238184043660722152315913540217944450552685912384769335838167739358617987 : Int) * 3 * 2190138483806087770661477154786793589074127348713466832693762274279530099330897430429795523183807746665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082F00LogY ^ 2) * q11EdgeS003G017082F00LogH2)) = N3.frac (730187320971310096939583206224238184043660722152315913540217944450552685912384769335838167739358617987) (2190138483806087770661477154786793589074127348713466832693762274279530099330897430429795523183807746665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2190138483806087770661477154786793589074127348713466832693762274279530099330897430429795523183807746665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2190138483806087770661477154786793589074127348713466832693762274279530099330897430429795523183807746665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (730187320971310096939583206224238184043660722152315913540217944450552685912384769335838167739358617987 : Int) * 2190138483806087770661477154786793589074127348713466832693762274279530099330897430429795523183807746665 = (730187320971310096939583206224238184043660722152315913540217944450552685912384769335838167739358617987 : Int) * 2190138483806087770661477154786793589074127348713466832693762274279530099330897430429795523183807746665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082F00LogY ^ 2) * q11EdgeS003G017082F00LogH2)) = q11EdgeS003G017082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F00LogY ^ 2) 1 4 q11EdgeS003G017082F00LogH2 q11EdgeS003G017082F00LogH1 q11EdgeS003G017082F00LogH2_exact hBridge32
theorem q11EdgeS003G017082F00LogH0_exact : hsum (q11EdgeS003G017082F00LogY ^ 2) 0 6 = q11EdgeS003G017082F00LogH0 := by
  have hBridge1 : q11EdgeS003G017082F00LogY = N3.frac (40193020421) (2239216275973) := rfl
  have hInt2 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40193020421 : Int) * (40193020421 : Int) * (5014089530582390497096729 : Int) = (1615478890562923017241 : Int) * 2239216275973 * 2239216275973 := rfl
  have hBridge6 : (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogY) = N3.frac (1615478890562923017241) (5014089530582390497096729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F00LogY ^ 2) = (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogY) := pow_two q11EdgeS003G017082F00LogY
  have hBridge8 : (q11EdgeS003G017082F00LogY ^ 2) = N3.frac (1615478890562923017241) (5014089530582390497096729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F00LogH0 = N3.frac (10982730044380880926436379632601509531917632193778267291226862829270106096636268687960809923888776080695820526160463359965872652) (10981550442177695081429257589931889880146445004153519569348134639373221157352053593926506521779012603989305424544725982032158785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F00LogH1 = N3.frac (730187320971310096939583206224238184043660722152315913540217944450552685912384769335838167739358617987) (2190138483806087770661477154786793589074127348713466832693762274279530099330897430429795523183807746665) := rfl
  have hInt19 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2190138483806087770661477154786793589074127348713466832693762274279530099330897430429795523183807746665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10981550442177695081429257589931889880146445004153519569348134639373221157352053593926506521779012603989305424544725982032158785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1615478890562923017241 : Int) * (730187320971310096939583206224238184043660722152315913540217944450552685912384769335838167739358617987 : Int) * (10981550442177695081429257589931889880146445004153519569348134639373221157352053593926506521779012603989305424544725982032158785 : Int) = (1179602203185845007122042669619651771187189624747721878728189896884939284215094034303402109763476706515101615737377933713867 : Int) * 5014089530582390497096729 * 2190138483806087770661477154786793589074127348713466832693762274279530099330897430429795523183807746665 := rfl
  have hBridge23 : ((q11EdgeS003G017082F00LogY ^ 2) * q11EdgeS003G017082F00LogH1) = N3.frac (1179602203185845007122042669619651771187189624747721878728189896884939284215094034303402109763476706515101615737377933713867) (10981550442177695081429257589931889880146445004153519569348134639373221157352053593926506521779012603989305424544725982032158785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10981550442177695081429257589931889880146445004153519569348134639373221157352053593926506521779012603989305424544725982032158785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10981550442177695081429257589931889880146445004153519569348134639373221157352053593926506521779012603989305424544725982032158785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10981550442177695081429257589931889880146445004153519569348134639373221157352053593926506521779012603989305424544725982032158785 + (1179602203185845007122042669619651771187189624747721878728189896884939284215094034303402109763476706515101615737377933713867 : Int) * 1) * (10981550442177695081429257589931889880146445004153519569348134639373221157352053593926506521779012603989305424544725982032158785 : Int) = (10982730044380880926436379632601509531917632193778267291226862829270106096636268687960809923888776080695820526160463359965872652 : Int) * 1 * 10981550442177695081429257589931889880146445004153519569348134639373221157352053593926506521779012603989305424544725982032158785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082F00LogY ^ 2) * q11EdgeS003G017082F00LogH1)) = N3.frac (10982730044380880926436379632601509531917632193778267291226862829270106096636268687960809923888776080695820526160463359965872652) (10981550442177695081429257589931889880146445004153519569348134639373221157352053593926506521779012603989305424544725982032158785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10981550442177695081429257589931889880146445004153519569348134639373221157352053593926506521779012603989305424544725982032158785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10981550442177695081429257589931889880146445004153519569348134639373221157352053593926506521779012603989305424544725982032158785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10982730044380880926436379632601509531917632193778267291226862829270106096636268687960809923888776080695820526160463359965872652 : Int) * 10981550442177695081429257589931889880146445004153519569348134639373221157352053593926506521779012603989305424544725982032158785 = (10982730044380880926436379632601509531917632193778267291226862829270106096636268687960809923888776080695820526160463359965872652 : Int) * 10981550442177695081429257589931889880146445004153519569348134639373221157352053593926506521779012603989305424544725982032158785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082F00LogY ^ 2) * q11EdgeS003G017082F00LogH1)) = q11EdgeS003G017082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F00LogY ^ 2) 0 5 q11EdgeS003G017082F00LogH1 q11EdgeS003G017082F00LogH0 q11EdgeS003G017082F00LogH1_exact hBridge32
theorem q11EdgeS003G017082F00LogP0_exact : (q11EdgeS003G017082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G017082F00LogP0 := by
  have hBridge1 : q11EdgeS003G017082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G017082F00LogP1_exact : (q11EdgeS003G017082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G017082F00LogP1 := by
  have hBridge1 : q11EdgeS003G017082F00LogP1 = N3.frac (1615478890562923017241) (5014089530582390497096729) := rfl
  have hBridge2 : q11EdgeS003G017082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082F00LogY = N3.frac (40193020421) (2239216275973) := rfl
  have hInt4 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40193020421 : Int) * (40193020421 : Int) * (5014089530582390497096729 : Int) = (1615478890562923017241 : Int) * 2239216275973 * 2239216275973 := rfl
  have hBridge8 : (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogY) = N3.frac (1615478890562923017241) (5014089530582390497096729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F00LogY ^ 2) = (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogY) := pow_two q11EdgeS003G017082F00LogY
  have hBridge10 : (q11EdgeS003G017082F00LogY ^ 2) = N3.frac (1615478890562923017241) (5014089530582390497096729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1615478890562923017241 : Int) * (5014089530582390497096729 : Int) = (1615478890562923017241 : Int) * 1 * 5014089530582390497096729 := rfl
  have hBridge15 : (q11EdgeS003G017082F00LogP0 * (q11EdgeS003G017082F00LogY ^ 2)) = N3.frac (1615478890562923017241) (5014089530582390497096729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1615478890562923017241 : Int) * 5014089530582390497096729 = (1615478890562923017241 : Int) * 5014089530582390497096729 := rfl
  have hBridge19 : (q11EdgeS003G017082F00LogP0 * (q11EdgeS003G017082F00LogY ^ 2)) = q11EdgeS003G017082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F00LogY ^ 2) 0 q11EdgeS003G017082F00LogP0 q11EdgeS003G017082F00LogP1 q11EdgeS003G017082F00LogP0_exact hBridge19
theorem q11EdgeS003G017082F00LogP2_exact : (q11EdgeS003G017082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G017082F00LogP2 := by
  have hBridge1 : q11EdgeS003G017082F00LogP2 = N3.frac (2609772045854412602412765408319711183252081) (25141093820695937088067587243403315109777982499441) := rfl
  have hBridge2 : q11EdgeS003G017082F00LogP1 = N3.frac (1615478890562923017241) (5014089530582390497096729) := rfl
  have hBridge3 : q11EdgeS003G017082F00LogY = N3.frac (40193020421) (2239216275973) := rfl
  have hInt4 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40193020421 : Int) * (40193020421 : Int) * (5014089530582390497096729 : Int) = (1615478890562923017241 : Int) * 2239216275973 * 2239216275973 := rfl
  have hBridge8 : (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogY) = N3.frac (1615478890562923017241) (5014089530582390497096729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F00LogY ^ 2) = (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogY) := pow_two q11EdgeS003G017082F00LogY
  have hBridge10 : (q11EdgeS003G017082F00LogY ^ 2) = N3.frac (1615478890562923017241) (5014089530582390497096729) := hBridge9.trans hBridge8
  have hInt11 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25141093820695937088067587243403315109777982499441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1615478890562923017241 : Int) * (1615478890562923017241 : Int) * (25141093820695937088067587243403315109777982499441 : Int) = (2609772045854412602412765408319711183252081 : Int) * 5014089530582390497096729 * 5014089530582390497096729 := rfl
  have hBridge15 : (q11EdgeS003G017082F00LogP1 * (q11EdgeS003G017082F00LogY ^ 2)) = N3.frac (2609772045854412602412765408319711183252081) (25141093820695937088067587243403315109777982499441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25141093820695937088067587243403315109777982499441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25141093820695937088067587243403315109777982499441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2609772045854412602412765408319711183252081 : Int) * 25141093820695937088067587243403315109777982499441 = (2609772045854412602412765408319711183252081 : Int) * 25141093820695937088067587243403315109777982499441 := rfl
  have hBridge19 : (q11EdgeS003G017082F00LogP1 * (q11EdgeS003G017082F00LogY ^ 2)) = q11EdgeS003G017082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F00LogY ^ 2) 1 q11EdgeS003G017082F00LogP1 q11EdgeS003G017082F00LogP2 q11EdgeS003G017082F00LogP1_exact hBridge19
theorem q11EdgeS003G017082F00LogP3_exact : (q11EdgeS003G017082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G017082F00LogP3 := by
  have hBridge1 : q11EdgeS003G017082F00LogP3 = N3.frac (4216031649259016326911368931626652607586703587320041703212128521) (126059695313741129594608985680292636062096788979668717007490460681365428489) := rfl
  have hBridge2 : q11EdgeS003G017082F00LogP2 = N3.frac (2609772045854412602412765408319711183252081) (25141093820695937088067587243403315109777982499441) := rfl
  have hBridge3 : q11EdgeS003G017082F00LogY = N3.frac (40193020421) (2239216275973) := rfl
  have hInt4 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40193020421 : Int) * (40193020421 : Int) * (5014089530582390497096729 : Int) = (1615478890562923017241 : Int) * 2239216275973 * 2239216275973 := rfl
  have hBridge8 : (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogY) = N3.frac (1615478890562923017241) (5014089530582390497096729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F00LogY ^ 2) = (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogY) := pow_two q11EdgeS003G017082F00LogY
  have hBridge10 : (q11EdgeS003G017082F00LogY ^ 2) = N3.frac (1615478890562923017241) (5014089530582390497096729) := hBridge9.trans hBridge8
  have hInt11 : (25141093820695937088067587243403315109777982499441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (126059695313741129594608985680292636062096788979668717007490460681365428489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2609772045854412602412765408319711183252081 : Int) * (1615478890562923017241 : Int) * (126059695313741129594608985680292636062096788979668717007490460681365428489 : Int) = (4216031649259016326911368931626652607586703587320041703212128521 : Int) * 25141093820695937088067587243403315109777982499441 * 5014089530582390497096729 := rfl
  have hBridge15 : (q11EdgeS003G017082F00LogP2 * (q11EdgeS003G017082F00LogY ^ 2)) = N3.frac (4216031649259016326911368931626652607586703587320041703212128521) (126059695313741129594608985680292636062096788979668717007490460681365428489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (126059695313741129594608985680292636062096788979668717007490460681365428489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (126059695313741129594608985680292636062096788979668717007490460681365428489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4216031649259016326911368931626652607586703587320041703212128521 : Int) * 126059695313741129594608985680292636062096788979668717007490460681365428489 = (4216031649259016326911368931626652607586703587320041703212128521 : Int) * 126059695313741129594608985680292636062096788979668717007490460681365428489 := rfl
  have hBridge19 : (q11EdgeS003G017082F00LogP2 * (q11EdgeS003G017082F00LogY ^ 2)) = q11EdgeS003G017082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F00LogY ^ 2) 2 q11EdgeS003G017082F00LogP2 q11EdgeS003G017082F00LogP3 q11EdgeS003G017082F00LogP2_exact hBridge19
theorem q11EdgeS003G017082F00LogP4_exact : (q11EdgeS003G017082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G017082F00LogP4 := by
  have hBridge1 : q11EdgeS003G017082F00LogP4 = N3.frac (6810910131323126275075090322713339674296755405998446596346155202324541718507190830561) (632074598501035431648333955205423835230628383467089995005414797771870158537055535477574465565312481) := rfl
  have hBridge2 : q11EdgeS003G017082F00LogP3 = N3.frac (4216031649259016326911368931626652607586703587320041703212128521) (126059695313741129594608985680292636062096788979668717007490460681365428489) := rfl
  have hBridge3 : q11EdgeS003G017082F00LogY = N3.frac (40193020421) (2239216275973) := rfl
  have hInt4 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40193020421 : Int) * (40193020421 : Int) * (5014089530582390497096729 : Int) = (1615478890562923017241 : Int) * 2239216275973 * 2239216275973 := rfl
  have hBridge8 : (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogY) = N3.frac (1615478890562923017241) (5014089530582390497096729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F00LogY ^ 2) = (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogY) := pow_two q11EdgeS003G017082F00LogY
  have hBridge10 : (q11EdgeS003G017082F00LogY ^ 2) = N3.frac (1615478890562923017241) (5014089530582390497096729) := hBridge9.trans hBridge8
  have hInt11 : (126059695313741129594608985680292636062096788979668717007490460681365428489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (632074598501035431648333955205423835230628383467089995005414797771870158537055535477574465565312481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4216031649259016326911368931626652607586703587320041703212128521 : Int) * (1615478890562923017241 : Int) * (632074598501035431648333955205423835230628383467089995005414797771870158537055535477574465565312481 : Int) = (6810910131323126275075090322713339674296755405998446596346155202324541718507190830561 : Int) * 126059695313741129594608985680292636062096788979668717007490460681365428489 * 5014089530582390497096729 := rfl
  have hBridge15 : (q11EdgeS003G017082F00LogP3 * (q11EdgeS003G017082F00LogY ^ 2)) = N3.frac (6810910131323126275075090322713339674296755405998446596346155202324541718507190830561) (632074598501035431648333955205423835230628383467089995005414797771870158537055535477574465565312481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (632074598501035431648333955205423835230628383467089995005414797771870158537055535477574465565312481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (632074598501035431648333955205423835230628383467089995005414797771870158537055535477574465565312481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6810910131323126275075090322713339674296755405998446596346155202324541718507190830561 : Int) * 632074598501035431648333955205423835230628383467089995005414797771870158537055535477574465565312481 = (6810910131323126275075090322713339674296755405998446596346155202324541718507190830561 : Int) * 632074598501035431648333955205423835230628383467089995005414797771870158537055535477574465565312481 := rfl
  have hBridge19 : (q11EdgeS003G017082F00LogP3 * (q11EdgeS003G017082F00LogY ^ 2)) = q11EdgeS003G017082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F00LogY ^ 2) 3 q11EdgeS003G017082F00LogP3 q11EdgeS003G017082F00LogP4 q11EdgeS003G017082F00LogP3_exact hBridge19
theorem q11EdgeS003G017082F00LogP5_exact : (q11EdgeS003G017082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G017082F00LogP5 := by
  have hBridge1 : q11EdgeS003G017082F00LogP5 = N3.frac (11002881542673656347469851367472802943528277517258711617150788370193160567734888941057509509984366912702201) (3169278626891109691610175350629694049104313132511838259552131209054320680332482999690189472374895412406725952249560167974649) := rfl
  have hBridge2 : q11EdgeS003G017082F00LogP4 = N3.frac (6810910131323126275075090322713339674296755405998446596346155202324541718507190830561) (632074598501035431648333955205423835230628383467089995005414797771870158537055535477574465565312481) := rfl
  have hBridge3 : q11EdgeS003G017082F00LogY = N3.frac (40193020421) (2239216275973) := rfl
  have hInt4 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40193020421 : Int) * (40193020421 : Int) * (5014089530582390497096729 : Int) = (1615478890562923017241 : Int) * 2239216275973 * 2239216275973 := rfl
  have hBridge8 : (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogY) = N3.frac (1615478890562923017241) (5014089530582390497096729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F00LogY ^ 2) = (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogY) := pow_two q11EdgeS003G017082F00LogY
  have hBridge10 : (q11EdgeS003G017082F00LogY ^ 2) = N3.frac (1615478890562923017241) (5014089530582390497096729) := hBridge9.trans hBridge8
  have hInt11 : (632074598501035431648333955205423835230628383467089995005414797771870158537055535477574465565312481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3169278626891109691610175350629694049104313132511838259552131209054320680332482999690189472374895412406725952249560167974649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6810910131323126275075090322713339674296755405998446596346155202324541718507190830561 : Int) * (1615478890562923017241 : Int) * (3169278626891109691610175350629694049104313132511838259552131209054320680332482999690189472374895412406725952249560167974649 : Int) = (11002881542673656347469851367472802943528277517258711617150788370193160567734888941057509509984366912702201 : Int) * 632074598501035431648333955205423835230628383467089995005414797771870158537055535477574465565312481 * 5014089530582390497096729 := rfl
  have hBridge15 : (q11EdgeS003G017082F00LogP4 * (q11EdgeS003G017082F00LogY ^ 2)) = N3.frac (11002881542673656347469851367472802943528277517258711617150788370193160567734888941057509509984366912702201) (3169278626891109691610175350629694049104313132511838259552131209054320680332482999690189472374895412406725952249560167974649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3169278626891109691610175350629694049104313132511838259552131209054320680332482999690189472374895412406725952249560167974649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3169278626891109691610175350629694049104313132511838259552131209054320680332482999690189472374895412406725952249560167974649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11002881542673656347469851367472802943528277517258711617150788370193160567734888941057509509984366912702201 : Int) * 3169278626891109691610175350629694049104313132511838259552131209054320680332482999690189472374895412406725952249560167974649 = (11002881542673656347469851367472802943528277517258711617150788370193160567734888941057509509984366912702201 : Int) * 3169278626891109691610175350629694049104313132511838259552131209054320680332482999690189472374895412406725952249560167974649 := rfl
  have hBridge19 : (q11EdgeS003G017082F00LogP4 * (q11EdgeS003G017082F00LogY ^ 2)) = q11EdgeS003G017082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F00LogY ^ 2) 4 q11EdgeS003G017082F00LogP4 q11EdgeS003G017082F00LogP5 q11EdgeS003G017082F00LogP4_exact hBridge19
theorem q11EdgeS003G017082F00LogP6_exact : (q11EdgeS003G017082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G017082F00LogP6 := by
  have hBridge1 : q11EdgeS003G017082F00LogP6 = N3.frac (17774922867553701264799213124913226032459394525171423400323718953623376352567115017544169125038125636146329809276421035421647441) (15891046782593247309737261157535344740787379787275973824036771031864428819776154748386400561672688363111212145781723937166838665218277019998572823121) := rfl
  have hBridge2 : q11EdgeS003G017082F00LogP5 = N3.frac (11002881542673656347469851367472802943528277517258711617150788370193160567734888941057509509984366912702201) (3169278626891109691610175350629694049104313132511838259552131209054320680332482999690189472374895412406725952249560167974649) := rfl
  have hBridge3 : q11EdgeS003G017082F00LogY = N3.frac (40193020421) (2239216275973) := rfl
  have hInt4 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40193020421 : Int) * (40193020421 : Int) * (5014089530582390497096729 : Int) = (1615478890562923017241 : Int) * 2239216275973 * 2239216275973 := rfl
  have hBridge8 : (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogY) = N3.frac (1615478890562923017241) (5014089530582390497096729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F00LogY ^ 2) = (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogY) := pow_two q11EdgeS003G017082F00LogY
  have hBridge10 : (q11EdgeS003G017082F00LogY ^ 2) = N3.frac (1615478890562923017241) (5014089530582390497096729) := hBridge9.trans hBridge8
  have hInt11 : (3169278626891109691610175350629694049104313132511838259552131209054320680332482999690189472374895412406725952249560167974649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15891046782593247309737261157535344740787379787275973824036771031864428819776154748386400561672688363111212145781723937166838665218277019998572823121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11002881542673656347469851367472802943528277517258711617150788370193160567734888941057509509984366912702201 : Int) * (1615478890562923017241 : Int) * (15891046782593247309737261157535344740787379787275973824036771031864428819776154748386400561672688363111212145781723937166838665218277019998572823121 : Int) = (17774922867553701264799213124913226032459394525171423400323718953623376352567115017544169125038125636146329809276421035421647441 : Int) * 3169278626891109691610175350629694049104313132511838259552131209054320680332482999690189472374895412406725952249560167974649 * 5014089530582390497096729 := rfl
  have hBridge15 : (q11EdgeS003G017082F00LogP5 * (q11EdgeS003G017082F00LogY ^ 2)) = N3.frac (17774922867553701264799213124913226032459394525171423400323718953623376352567115017544169125038125636146329809276421035421647441) (15891046782593247309737261157535344740787379787275973824036771031864428819776154748386400561672688363111212145781723937166838665218277019998572823121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15891046782593247309737261157535344740787379787275973824036771031864428819776154748386400561672688363111212145781723937166838665218277019998572823121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15891046782593247309737261157535344740787379787275973824036771031864428819776154748386400561672688363111212145781723937166838665218277019998572823121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17774922867553701264799213124913226032459394525171423400323718953623376352567115017544169125038125636146329809276421035421647441 : Int) * 15891046782593247309737261157535344740787379787275973824036771031864428819776154748386400561672688363111212145781723937166838665218277019998572823121 = (17774922867553701264799213124913226032459394525171423400323718953623376352567115017544169125038125636146329809276421035421647441 : Int) * 15891046782593247309737261157535344740787379787275973824036771031864428819776154748386400561672688363111212145781723937166838665218277019998572823121 := rfl
  have hBridge19 : (q11EdgeS003G017082F00LogP5 * (q11EdgeS003G017082F00LogY ^ 2)) = q11EdgeS003G017082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F00LogY ^ 2) 5 q11EdgeS003G017082F00LogP5 q11EdgeS003G017082F00LogP6 q11EdgeS003G017082F00LogP5_exact hBridge19
def q11EdgeS003G017082F00LogPositive : QI := ⟨((1162922983167 : Rat) / 549755813888), ((4542667903 : Rat) / 2147483648)⟩
theorem q11EdgeS003G017082F00LogPositive_exact : logPos q11EdgeS003G017082F00LogArgument q11EdgeS003G017082F00LogK = q11EdgeS003G017082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G017082F00LogArgument q11EdgeS003G017082F00LogK q11EdgeS003G017082F00LogDown q11EdgeS003G017082F00LogUp q11EdgeS003G017082F00LogY q11EdgeS003G017082F00LogH0 q11EdgeS003G017082F00LogP6 q11EdgeS003G017082F00LogPositive
    q11EdgeS003G017082F00LogDown_exact q11EdgeS003G017082F00LogUp_exact q11EdgeS003G017082F00LogY_exact q11EdgeS003G017082F00LogH0_exact q11EdgeS003G017082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F00LogDown = N3.frac (1139704648197) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G017082F00LogUp = N3.frac (569852324099) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G017082F00LogY = N3.frac (40193020421) (2239216275973) := rfl
  have hBridge7 : q11EdgeS003G017082F00LogH0 = N3.frac (10982730044380880926436379632601509531917632193778267291226862829270106096636268687960809923888776080695820526160463359965872652) (10981550442177695081429257589931889880146445004153519569348134639373221157352053593926506521779012603989305424544725982032158785) := rfl
  have hBridge8 : q11EdgeS003G017082F00LogP6 = N3.frac (17774922867553701264799213124913226032459394525171423400323718953623376352567115017544169125038125636146329809276421035421647441) (15891046782593247309737261157535344740787379787275973824036771031864428819776154748386400561672688363111212145781723937166838665218277019998572823121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1139704648197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1139704648196 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G017082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2239216275973 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2239216275972 rfl
  have hInt15 : (0 : Int) * 2239216275973 ≤ (40193020421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40193020421 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G017082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10981550442177695081429257589931889880146445004153519569348134639373221157352053593926506521779012603989305424544725982032158785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24590066485542789848562741170773431596135447890075494607256708766351507618827198498296022704351697821973961896267929062463785905273516372805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40193020421 : Int) * (10982730044380880926436379632601509531917632193778267291226862829270106096636268687960809923888776080695820526160463359965872652 : Int) * (24590066485542789848562741170773431596135447890075494607256708766351507618827198498296022704351697821973961896267929062463785905273516372805 : Int) = (441429092952130983378226805330460949971791542054496926382277651840619210866938146784451710118561032744103458297318468549930593364921426492 : Int) * 2239216275973 * 10981550442177695081429257589931889880146445004153519569348134639373221157352053593926506521779012603989305424544725982032158785 := rfl
  have hBridge21 : (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogH0) = N3.frac (441429092952130983378226805330460949971791542054496926382277651840619210866938146784451710118561032744103458297318468549930593364921426492) (24590066485542789848562741170773431596135447890075494607256708766351507618827198498296022704351697821973961896267929062463785905273516372805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (24590066485542789848562741170773431596135447890075494607256708766351507618827198498296022704351697821973961896267929062463785905273516372805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24590066485542789848562741170773431596135447890075494607256708766351507618827198498296022704351697821973961896267929062463785905273516372805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (441429092952130983378226805330460949971791542054496926382277651840619210866938146784451710118561032744103458297318468549930593364921426492 : Int) * (24590066485542789848562741170773431596135447890075494607256708766351507618827198498296022704351697821973961896267929062463785905273516372805 : Int) = (882858185904261966756453610660921899943583084108993852764555303681238421733876293568903420237122065488206916594636937099861186729842852984 : Int) * 1 * 24590066485542789848562741170773431596135447890075494607256708766351507618827198498296022704351697821973961896267929062463785905273516372805 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogH0)) = N3.frac (882858185904261966756453610660921899943583084108993852764555303681238421733876293568903420237122065488206916594636937099861186729842852984) (24590066485542789848562741170773431596135447890075494607256708766351507618827198498296022704351697821973961896267929062463785905273516372805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15891046782593247309737261157535344740787379787275973824036771031864428819776154748386400561672688363111212145781723937166838665218277019998572823121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (35583490597831174600526870790252837937588647567060519036276646423787150820825896811147556696546592752189261649119318255506679920319376351896688282763850851171733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40193020421 : Int) * (17774922867553701264799213124913226032459394525171423400323718953623376352567115017544169125038125636146329809276421035421647441 : Int) * (35583490597831174600526870790252837937588647567060519036276646423787150820825896811147556696546592752189261649119318255506679920319376351896688282763850851171733 : Int) = (714427837797285793250208301594368517775629253003510619254848493913649117681698549673208562912135086097193049768448225910496239941575392661 : Int) * 2239216275973 * 15891046782593247309737261157535344740787379787275973824036771031864428819776154748386400561672688363111212145781723937166838665218277019998572823121 := rfl
  have hBridge31 : (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogP6) = N3.frac (714427837797285793250208301594368517775629253003510619254848493913649117681698549673208562912135086097193049768448225910496239941575392661) (35583490597831174600526870790252837937588647567060519036276646423787150820825896811147556696546592752189261649119318255506679920319376351896688282763850851171733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2239216275973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (40193020421 : Int) * (40193020421 : Int) * (5014089530582390497096729 : Int) = (1615478890562923017241 : Int) * 2239216275973 * 2239216275973 := rfl
  have hBridge36 : (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogY) = N3.frac (1615478890562923017241) (5014089530582390497096729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G017082F00LogY ^ 2) = (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogY) := pow_two q11EdgeS003G017082F00LogY
  have hBridge38 : (q11EdgeS003G017082F00LogY ^ 2) = N3.frac (1615478890562923017241) (5014089530582390497096729) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5014089530582390497096729 - (1615478890562923017241 : Int) * 1) * (5014089530582390497096729 : Int) = (5012474051691827574079488 : Int) * 1 * 5014089530582390497096729 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G017082F00LogY ^ 2)) = N3.frac (5012474051691827574079488) (5014089530582390497096729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (35583490597831174600526870790252837937588647567060519036276646423787150820825896811147556696546592752189261649119318255506679920319376351896688282763850851171733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5014089530582390497096729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (35572026028329029382168354788703318720433218610464037624754011999964203873157647659258432214132077052257088081496850180503616819019337802951398740473403750219776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5012474051691827574079488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (714427837797285793250208301594368517775629253003510619254848493913649117681698549673208562912135086097193049768448225910496239941575392661 : Int) * 5014089530582390497096729 * (35572026028329029382168354788703318720433218610464037624754011999964203873157647659258432214132077052257088081496850180503616819019337802951398740473403750219776 : Int) = (714427837797285793250208301594368517775629253003510619254848493913649117681698549673208562912135086097193049768448225910496239941575392661 : Int) * 35583490597831174600526870790252837937588647567060519036276646423787150820825896811147556696546592752189261649119318255506679920319376351896688282763850851171733 * (5012474051691827574079488 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogP6) / ((1 : Rat) - (q11EdgeS003G017082F00LogY ^ 2))) = N3.frac (714427837797285793250208301594368517775629253003510619254848493913649117681698549673208562912135086097193049768448225910496239941575392661) (35572026028329029382168354788703318720433218610464037624754011999964203873157647659258432214132077052257088081496850180503616819019337802951398740473403750219776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35572026028329029382168354788703318720433218610464037624754011999964203873157647659258432214132077052257088081496850180503616819019337802951398740473403750219776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17786013014164514691084177394351659360216609305232018812377005999982101936578823829629216107066038526128544040748425090251808409509668901475699370236701875109888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (714427837797285793250208301594368517775629253003510619254848493913649117681698549673208562912135086097193049768448225910496239941575392661 : Int) * (17786013014164514691084177394351659360216609305232018812377005999982101936578823829629216107066038526128544040748425090251808409509668901475699370236701875109888 : Int) = (714427837797285793250208301594368517775629253003510619254848493913649117681698549673208562912135086097193049768448225910496239941575392661 : Int) * 1 * 35572026028329029382168354788703318720433218610464037624754011999964203873157647659258432214132077052257088081496850180503616819019337802951398740473403750219776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogP6) / ((1 : Rat) - (q11EdgeS003G017082F00LogY ^ 2)))) = N3.frac (714427837797285793250208301594368517775629253003510619254848493913649117681698549673208562912135086097193049768448225910496239941575392661) (17786013014164514691084177394351659360216609305232018812377005999982101936578823829629216107066038526128544040748425090251808409509668901475699370236701875109888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G017082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G017082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G017082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G017082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((569852324099 : Int) * 1099511627776 - (1139704648197 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G017082F00LogUp - q11EdgeS003G017082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1139704648197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1139704648197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1139704648197 : Int) = (1 : Int) * 1099511627776 * (1139704648197 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G017082F00LogUp - q11EdgeS003G017082F00LogDown) / q11EdgeS003G017082F00LogDown) = N3.frac (1) (1139704648197) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (24590066485542789848562741170773431596135447890075494607256708766351507618827198498296022704351697821973961896267929062463785905273516372805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17786013014164514691084177394351659360216609305232018812377005999982101936578823829629216107066038526128544040748425090251808409509668901475699370236701875109888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (20542845031360014468202224890476166561050183747542981728295441929979327736748541523221744603661274497678468367064430979240838712983667581204432772623390665751920640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((882858185904261966756453610660921899943583084108993852764555303681238421733876293568903420237122065488206916594636937099861186729842852984 : Int) * 17786013014164514691084177394351659360216609305232018812377005999982101936578823829629216107066038526128544040748425090251808409509668901475699370236701875109888 - (714427837797285793250208301594368517775629253003510619254848493913649117681698549673208562912135086097193049768448225910496239941575392661 : Int) * 24590066485542789848562741170773431596135447890075494607256708766351507618827198498296022704351697821973961896267929062463785905273516372805) * (20542845031360014468202224890476166561050183747542981728295441929979327736748541523221744603661274497678468367064430979240838712983667581204432772623390665751920640 : Int) = (737550624694805452613060093251656119696371291462414725133656943743664871366164444616352629256809510519346689830790252048622408556894927182135019938857668673808577 : Int) * 24590066485542789848562741170773431596135447890075494607256708766351507618827198498296022704351697821973961896267929062463785905273516372805 * 17786013014164514691084177394351659360216609305232018812377005999982101936578823829629216107066038526128544040748425090251808409509668901475699370236701875109888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogP6) / ((1 : Rat) - (q11EdgeS003G017082F00LogY ^ 2))))) = N3.frac (737550624694805452613060093251656119696371291462414725133656943743664871366164444616352629256809510519346689830790252048622408556894927182135019938857668673808577) (20542845031360014468202224890476166561050183747542981728295441929979327736748541523221744603661274497678468367064430979240838712983667581204432772623390665751920640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G017082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (20542845031360014468202224890476166561050183747542981728295441929979327736748541523221744603661274497678468367064430979240838712983667581204432772623390665751920640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1959118369232179114170286644981018692116754889253900692777198975561077855753759529421019039503219079749914967256968591617664214418761022682612683546389643264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((737550624694805452613060093251656119696371291462414725133656943743664871366164444616352629256809510519346689830790252048622408556894927182135019938857668673808577 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 20542845031360014468202224890476166561050183747542981728295441929979327736748541523221744603661274497678468367064430979240838712983667581204432772623390665751920640) * (1959118369232179114170286644981018692116754889253900692777198975561077855753759529421019039503219079749914967256968591617664214418761022682612683546389643264000000000000000000000 : Int) = (4144210430831530703064429164894773656728702303429602217041031917350001933560786931640668888436557446359021617400165514056064481994001946239724269537379764736399342540528496091889 : Int) * 20542845031360014468202224890476166561050183747542981728295441929979327736748541523221744603661274497678468367064430979240838712983667581204432772623390665751920640 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogP6) / ((1 : Rat) - (q11EdgeS003G017082F00LogY ^ 2))))) + ((q11EdgeS003G017082F00LogK : Rat) * L2.lo)) = N3.frac (4144210430831530703064429164894773656728702303429602217041031917350001933560786931640668888436557446359021617400165514056064481994001946239724269537379764736399342540528496091889) (1959118369232179114170286644981018692116754889253900692777198975561077855753759529421019039503219079749914967256968591617664214418761022682612683546389643264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (24590066485542789848562741170773431596135447890075494607256708766351507618827198498296022704351697821973961896267929062463785905273516372805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17786013014164514691084177394351659360216609305232018812377005999982101936578823829629216107066038526128544040748425090251808409509668901475699370236701875109888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (20542845031360014468202224890476166561050183747542981728295441929979327736748541523221744603661274497678468367064430979240838712983667581204432772623390665751920640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((882858185904261966756453610660921899943583084108993852764555303681238421733876293568903420237122065488206916594636937099861186729842852984 : Int) * 17786013014164514691084177394351659360216609305232018812377005999982101936578823829629216107066038526128544040748425090251808409509668901475699370236701875109888 + (714427837797285793250208301594368517775629253003510619254848493913649117681698549673208562912135086097193049768448225910496239941575392661 : Int) * 24590066485542789848562741170773431596135447890075494607256708766351507618827198498296022704351697821973961896267929062463785905273516372805) * (20542845031360014468202224890476166561050183747542981728295441929979327736748541523221744603661274497678468367064430979240838712983667581204432772623390665751920640 : Int) = (737550624694805452614710421556967849878779272639097716409718647318102980896643144637293158718654234169091801611117284097506924501860042583988266253122707830855487 : Int) * 24590066485542789848562741170773431596135447890075494607256708766351507618827198498296022704351697821973961896267929062463785905273516372805 * 17786013014164514691084177394351659360216609305232018812377005999982101936578823829629216107066038526128544040748425090251808409509668901475699370236701875109888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogP6) / ((1 : Rat) - (q11EdgeS003G017082F00LogY ^ 2))))) = N3.frac (737550624694805452614710421556967849878779272639097716409718647318102980896643144637293158718654234169091801611117284097506924501860042583988266253122707830855487) (20542845031360014468202224890476166561050183747542981728295441929979327736748541523221744603661274497678468367064430979240838712983667581204432772623390665751920640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (20542845031360014468202224890476166561050183747542981728295441929979327736748541523221744603661274497678468367064430979240838712983667581204432772623390665751920640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1139704648197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (20542845031360014468202224890476166561050183747542981728295441929979327736748541523221744603661274497678468367064430979240838712983667581204432772623390665751920640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((737550624694805452614710421556967849878779272639097716409718647318102980896643144637293158718654234169091801611117284097506924501860042583988266253122707830855487 : Int) * 1139704648197 + (1 : Int) * 20542845031360014468202224890476166561050183747542981728295441929979327736748541523221744603661274497678468367064430979240838712983667581204432772623390665751920640) * (20542845031360014468202224890476166561050183747542981728295441929979327736748541523221744603661274497678468367064430979240838712983667581204432772623390665751920640 : Int) = (737550624712830161967136565848496855264607051153204567170113135178871736681701487969672064561936449293070727525135860568209158063789412465160832739500183036876607 : Int) * 20542845031360014468202224890476166561050183747542981728295441929979327736748541523221744603661274497678468367064430979240838712983667581204432772623390665751920640 * 1139704648197 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogP6) / ((1 : Rat) - (q11EdgeS003G017082F00LogY ^ 2))))) + ((q11EdgeS003G017082F00LogUp - q11EdgeS003G017082F00LogDown) / q11EdgeS003G017082F00LogDown)) = N3.frac (737550624712830161967136565848496855264607051153204567170113135178871736681701487969672064561936449293070727525135860568209158063789412465160832739500183036876607) (20542845031360014468202224890476166561050183747542981728295441929979327736748541523221744603661274497678468367064430979240838712983667581204432772623390665751920640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G017082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (20542845031360014468202224890476166561050183747542981728295441929979327736748541523221744603661274497678468367064430979240838712983667581204432772623390665751920640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1959118369232179114170286644981018692116754889253900692777198975561077855753759529421019039503219079749914967256968591617664214418761022682612683546389643264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((737550624712830161967136565848496855264607051153204567170113135178871736681701487969672064561936449293070727525135860568209158063789412465160832739500183036876607 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 20542845031360014468202224890476166561050183747542981728295441929979327736748541523221744603661274497678468367064430979240838712983667581204432772623390665751920640) * (1959118369232179114170286644981018692116754889253900692777198975561077855753759529421019039503219079749914967256968591617664214418761022682612683546389643264000000000000000000000 : Int) = (4144210430833249673307473542001528033995857229191990288265207059893588264976003698870059740269459645469375971448449036853899083835746157266941021488558650874045190654339051740431 : Int) * 20542845031360014468202224890476166561050183747542981728295441929979327736748541523221744603661274497678468367064430979240838712983667581204432772623390665751920640 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogP6) / ((1 : Rat) - (q11EdgeS003G017082F00LogY ^ 2))))) + ((q11EdgeS003G017082F00LogUp - q11EdgeS003G017082F00LogDown) / q11EdgeS003G017082F00LogDown)) + ((q11EdgeS003G017082F00LogK : Rat) * L2.hi)) = N3.frac (4144210430833249673307473542001528033995857229191990288265207059893588264976003698870059740269459645469375971448449036853899083835746157266941021488558650874045190654339051740431) (1959118369232179114170286644981018692116754889253900692777198975561077855753759529421019039503219079749914967256968591617664214418761022682612683546389643264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1959118369232179114170286644981018692116754889253900692777198975561077855753759529421019039503219079749914967256968591617664214418761022682612683546389643264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2325845966334 : Int) * 1959118369232179114170286644981018692116754889253900692777198975561077855753759529421019039503219079749914967256968591617664214418761022682612683546389643264000000000000000000000 ≤ (4144210430831530703064429164894773656728702303429602217041031917350001933560786931640668888436557446359021617400165514056064481994001946239724269537379764736399342540528496091889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346735146129768072048688010848721515044792011707044152620947031956748392049156381942721707294474976314186265130029672909115238295883969659433648954750799736689989306128860708864 rfl
  have hInt114 : (4144210430831530703064429164894773656728702303429602217041031917350001933560786931640668888436557446359021617400165514056064481994001946239724269537379764736399342540528496091889 : Int) * 1099511627776 < ((2325845966334 : Int)+1) * 1959118369232179114170286644981018692116754889253900692777198975561077855753759529421019039503219079749914967256968591617664214418761022682612683546389643264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1612383223102411042121598634132297177071962877546856540156251943604329463704603147478297332208744103435728702126938918708548976122877053023179034591638843527310010693871139291135 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogP6) / ((1 : Rat) - (q11EdgeS003G017082F00LogY ^ 2))))) + ((q11EdgeS003G017082F00LogK : Rat) * L2.lo))) = N3.frac (2325845966334) 1099511627776 := root129_rdn_cert (2325845966334 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1959118369232179114170286644981018692116754889253900692777198975561077855753759529421019039503219079749914967256968591617664214418761022682612683546389643264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2325845966336 : Int)-1) * 1959118369232179114170286644981018692116754889253900692777198975561077855753759529421019039503219079749914967256968591617664214418761022682612683546389643264000000000000000000000 < (4144210430833249673307473542001528033995857229191990288265207059893588264976003698870059740269459645469375971448449036853899083835746157266941021488558650874045190654339051740431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277644546925818372329896039090425668307783111150979440859184339524864008571425940239232765827030772361502748079789920324476037437062923593142144773909208696593336525574641811455 rfl
  have hInt118 : (4144210430833249673307473542001528033995857229191990288265207059893588264976003698870059740269459645469375971448449036853899083835746157266941021488558650874045190654339051740431 : Int) * 1099511627776 ≤ (2325845966336 : Int) * 1959118369232179114170286644981018692116754889253900692777198975561077855753759529421019039503219079749914967256968591617664214418761022682612683546389643264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1681473822306360741840390605890593023808971778102921251918014636036213847182333589181786273676188307388412219177178671293188176981698099089470538772480434567406663474425358188544 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogP6) / ((1 : Rat) - (q11EdgeS003G017082F00LogY ^ 2))))) + ((q11EdgeS003G017082F00LogUp - q11EdgeS003G017082F00LogDown) / q11EdgeS003G017082F00LogDown)) + ((q11EdgeS003G017082F00LogK : Rat) * L2.hi))) = N3.frac (2325845966336) 1099511627776 := root129_rup_cert (2325845966336 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G017082F00LogPositive.lo = N3.frac (1162922983167) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G017082F00LogPositive.hi = N3.frac (4542667903) (2147483648) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2325845966334 : Int) * 549755813888 = (1162922983167 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogP6) / ((1 : Rat) - (q11EdgeS003G017082F00LogY ^ 2))))) + ((q11EdgeS003G017082F00LogK : Rat) * L2.lo))) = q11EdgeS003G017082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2325845966336 : Int) * 2147483648 = (4542667903 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082F00LogY * q11EdgeS003G017082F00LogP6) / ((1 : Rat) - (q11EdgeS003G017082F00LogY ^ 2))))) + ((q11EdgeS003G017082F00LogUp - q11EdgeS003G017082F00LogDown) / q11EdgeS003G017082F00LogDown)) + ((q11EdgeS003G017082F00LogK : Rat) * L2.hi))) = q11EdgeS003G017082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G017082F00LogValue : QI := ⟨((1162922983167 : Rat) / 549755813888), ((4542667903 : Rat) / 2147483648)⟩
theorem q11EdgeS003G017082F00LogValue_exact : logI q11EdgeS003G017082F00LogArgument = q11EdgeS003G017082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G017082F00LogArgument q11EdgeS003G017082F00LogK q11EdgeS003G017082F00LogPositive q11EdgeS003G017082F00LogValue q11EdgeS003G017082F00LogK_exact q11EdgeS003G017082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F00LogArgument = N3.frac (214161275161116879214937749947863229096073881) (25826078343134631049929012346377372025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25826078343134631049929012346377372025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25826078343134631049929012346377372024999999 rfl
  have hInt7 : (0 : Int) * 25826078343134631049929012346377372025000000 < (214161275161116879214937749947863229096073881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214161275161116879214937749947863229096073880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G017082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082F00LogPositive.lo = N3.frac (1162922983167) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G017082F00LogPositive.hi = N3.frac (4542667903) (2147483648) := rfl
  have hBridge11 : q11EdgeS003G017082F00LogValue.lo = N3.frac (1162922983167) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G017082F00LogValue.hi = N3.frac (4542667903) (2147483648) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1162922983167 : Int) * 549755813888 = (1162922983167 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G017082F00LogPositive.lo = q11EdgeS003G017082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4542667903 : Int) * 2147483648 = (4542667903 : Int) * 2147483648 := rfl
  have hBridge20 : q11EdgeS003G017082F00LogPositive.hi = q11EdgeS003G017082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G017082F00AtanMagnitude : Rat := ((693364827581084188529 : Rat) / 69797493950000000000)
def q11EdgeS003G017082F00AtanReduced : Rat := ((69797493950000000000 : Rat) / 693364827581084188529)
def q11EdgeS003G017082F00AtanRatio : Rat := ((69797493950000000000 : Rat) / 693364827581084188529)
def q11EdgeS003G017082F00AtanDown : Rat := ((27670554207 : Rat) / 274877906944)
def q11EdgeS003G017082F00AtanUp : Rat := ((110682216829 : Rat) / 1099511627776)
def q11EdgeS003G017082F00AtanIndex : Nat := 0
theorem q11EdgeS003G017082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G017082F00AtanArgument = q11EdgeS003G017082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G017082F00AtanArgument = N3.frac (693364827581084188529) (69797493950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (69797493950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69797493949999999999 rfl
  have hInt5 : (0 : Int) * 69797493950000000000 ≤ (693364827581084188529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 693364827581084188529 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G017082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G017082F00AtanMagnitude = N3.frac (693364827581084188529) (69797493950000000000) := rfl
  have hInt8 : (69797493950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (69797493950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (693364827581084188529 : Int) * 69797493950000000000 = (693364827581084188529 : Int) * 69797493950000000000 := rfl
  have hBridge11 : q11EdgeS003G017082F00AtanArgument = q11EdgeS003G017082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G017082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G017082F00AtanMagnitude = q11EdgeS003G017082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G017082F00AtanMagnitude = N3.frac (693364827581084188529) (69797493950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (69797493950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69797493949999999999 rfl
  have hInt5 : (1 : Int) * 69797493950000000000 < (693364827581084188529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 623567333631084188528 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G017082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (69797493950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (693364827581084188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (693364827581084188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 69797493950000000000 * (693364827581084188529 : Int) = (69797493950000000000 : Int) * 1 * (693364827581084188529 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G017082F00AtanMagnitude) = N3.frac (69797493950000000000) (693364827581084188529) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G017082F00AtanReduced = N3.frac (69797493950000000000) (693364827581084188529) := rfl
  have hInt14 : (693364827581084188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (693364827581084188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (69797493950000000000 : Int) * 693364827581084188529 = (69797493950000000000 : Int) * 693364827581084188529 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G017082F00AtanMagnitude) = q11EdgeS003G017082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G017082F00AtanIndex_exact : atIdx q11EdgeS003G017082F00AtanReduced = q11EdgeS003G017082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G017082F00AtanReduced = N3.frac (69797493950000000000) (693364827581084188529) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (693364827581084188529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 693364827581084188528 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (69797493950000000000 : Int) * 8 < (1 : Int) * 693364827581084188529 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134984875981084188528 rfl
  have hBridge13 : q11EdgeS003G017082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G017082F00AtanIndex]
theorem q11EdgeS003G017082F00AtanRatio_exact : (q11EdgeS003G017082F00AtanReduced - (q11EdgeS003G017082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G017082F00AtanReduced * ((q11EdgeS003G017082F00AtanIndex : Rat) / 4)) = q11EdgeS003G017082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G017082F00AtanReduced = N3.frac (69797493950000000000) (693364827581084188529) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G017082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G017082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G017082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G017082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (693364827581084188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (693364827581084188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((69797493950000000000 : Int) * 1 - (0 : Int) * 693364827581084188529) * (693364827581084188529 : Int) = (69797493950000000000 : Int) * 693364827581084188529 * 1 := rfl
  have hBridge16 : (q11EdgeS003G017082F00AtanReduced - ((q11EdgeS003G017082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (69797493950000000000) (693364827581084188529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (693364827581084188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69797493950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 693364827581084188529 * 1 := rfl
  have hBridge22 : (q11EdgeS003G017082F00AtanReduced * ((q11EdgeS003G017082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G017082F00AtanReduced * ((q11EdgeS003G017082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (693364827581084188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (693364827581084188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (69797493950000000000 : Int) * 1 * (693364827581084188529 : Int) = (69797493950000000000 : Int) * 693364827581084188529 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G017082F00AtanReduced - ((q11EdgeS003G017082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082F00AtanReduced * ((q11EdgeS003G017082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (69797493950000000000) (693364827581084188529) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G017082F00AtanRatio = N3.frac (69797493950000000000) (693364827581084188529) := rfl
  have hInt35 : (693364827581084188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (693364827581084188529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (69797493950000000000 : Int) * 693364827581084188529 = (69797493950000000000 : Int) * 693364827581084188529 := rfl
  have hBridge38 : ((q11EdgeS003G017082F00AtanReduced - ((q11EdgeS003G017082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082F00AtanReduced * ((q11EdgeS003G017082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G017082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G017082F00AtanDown_exact : rdn q11EdgeS003G017082F00AtanRatio = q11EdgeS003G017082F00AtanDown := by
  have hBridge1 : q11EdgeS003G017082F00AtanRatio = N3.frac (69797493950000000000) (693364827581084188529) := rfl
  have hInt2 : 0 < (693364827581084188529 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (110682216828 : Int) * 693364827581084188529 ≤ (69797493950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 411617049110791633988 rfl
  have hInt4 : (69797493950000000000 : Int) * 1099511627776 < ((110682216828 : Int)+1) * 693364827581084188529 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281747778470292554540 rfl
  have hBridge5 : (rdn q11EdgeS003G017082F00AtanRatio) = N3.frac (110682216828) 1099511627776 := root129_rdn_cert (110682216828 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082F00AtanDown = N3.frac (27670554207) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (110682216828 : Int) * 274877906944 = (27670554207 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G017082F00AtanRatio) = q11EdgeS003G017082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G017082F00AtanUp_exact : rup q11EdgeS003G017082F00AtanRatio = q11EdgeS003G017082F00AtanUp := by
  have hBridge1 : q11EdgeS003G017082F00AtanRatio = N3.frac (69797493950000000000) (693364827581084188529) := rfl
  have hInt2 : 0 < (693364827581084188529 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((110682216829 : Int)-1) * 693364827581084188529 < (69797493950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411617049110791633987 rfl
  have hInt4 : (69797493950000000000 : Int) * 1099511627776 ≤ (110682216829 : Int) * 693364827581084188529 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281747778470292554541 rfl
  have hBridge5 : (rup q11EdgeS003G017082F00AtanRatio) = N3.frac (110682216829) 1099511627776 := root129_rup_cert (110682216829 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082F00AtanUp = N3.frac (110682216829) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (110682216829 : Int) * 1099511627776 = (110682216829 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G017082F00AtanRatio) = q11EdgeS003G017082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G017082F00AtanH0 : Rat := ((944927570938091070977210345764594194041199343940260958210668670851145968487033965221115880961292689287124455267072797 : Rat) / (385 * 2 ^ 380))
def q11EdgeS003G017082F00AtanH1 : Rat := ((12472396167431264379997124940765809274420785317279958632340855639443455308881276113372836889961 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS003G017082F00AtanH2 : Rat := ((32976120521834821210950180460947924752215693917144085935713083607426717 : Rat) / (385 * 2 ^ 228))
def q11EdgeS003G017082F00AtanH3 : Rat := ((62308049530836641401409530399627550554941076871 : Rat) / (77 * 2 ^ 152))
def q11EdgeS003G017082F00AtanH4 : Rat := ((824245564853954829020855 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G017082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082F00AtanP1 : Rat := ((765659570122525398849 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G017082F00AtanP2 : Rat := ((586234577320210388408620143223106530524801 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G017082F00AtanP3 : Rat := ((448856114461952663703710790581901549663957640040937835811354049 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G017082F00AtanP4 : Rat := ((343670979645805732302000958476953920475432051345386837529908623295899960376476089601 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G017082F00AtanP5 : Rat := ((263134974539194793151814072107325584019202566678173347303501467976577562460724356470714160645474386269249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G017082F00AtanP6 : Rat := ((201471811489881551177393209183873973502982422062361188439027299866438062563413519494378183506747947557886102027383222828694401 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G017082F00AtanH6_exact : hsum (-q11EdgeS003G017082F00AtanDown ^ 2) 6 0 = q11EdgeS003G017082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G017082F00AtanDown = N3.frac (27670554207) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27670554207 : Int) * (27670554207 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (765659570122525398849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanDown) = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F00AtanDown ^ 2) = (q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanDown) := pow_two q11EdgeS003G017082F00AtanDown
  have hBridge8 : (q11EdgeS003G017082F00AtanDown ^ 2) = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F00AtanDown ^ 2)) = N3.frac (-765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G017082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G017082F00AtanH5_exact : hsum (-q11EdgeS003G017082F00AtanDown ^ 2) 5 1 = q11EdgeS003G017082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G017082F00AtanDown = N3.frac (27670554207) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27670554207 : Int) * (27670554207 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (765659570122525398849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanDown) = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F00AtanDown ^ 2) = (q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanDown) := pow_two q11EdgeS003G017082F00AtanDown
  have hBridge8 : (q11EdgeS003G017082F00AtanDown ^ 2) = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F00AtanDown ^ 2)) = N3.frac (-765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-765659570122525398849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F00AtanDown ^ 2)) * q11EdgeS003G017082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082F00AtanDown ^ 2)) * q11EdgeS003G017082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082F00AtanDown ^ 2)) * q11EdgeS003G017082F00AtanH6)) = q11EdgeS003G017082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F00AtanDown ^ 2) 5 0 q11EdgeS003G017082F00AtanH6 q11EdgeS003G017082F00AtanH5 q11EdgeS003G017082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0c814ae63b790a05 : q11EdgeS003G017082F00AtanH4 = N3.frac (824245564853954829020855) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G017082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F00AtanH4_exact : hsum (-q11EdgeS003G017082F00AtanDown ^ 2) 4 2 = q11EdgeS003G017082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G017082F00AtanDown = N3.frac (27670554207) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27670554207 : Int) * (27670554207 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (765659570122525398849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanDown) = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F00AtanDown ^ 2) = (q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanDown) := pow_two q11EdgeS003G017082F00AtanDown
  have hBridge8 : (q11EdgeS003G017082F00AtanDown ^ 2) = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F00AtanDown ^ 2)) = N3.frac (-765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F00AtanH4 = N3.frac (824245564853954829020855) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0c814ae63b790a05
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-765659570122525398849 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-765659570122525398849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F00AtanDown ^ 2)) * q11EdgeS003G017082F00AtanH5) = N3.frac (-765659570122525398849) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-765659570122525398849 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (824245564853954829020855 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082F00AtanDown ^ 2)) * q11EdgeS003G017082F00AtanH5)) = N3.frac (824245564853954829020855) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (824245564853954829020855 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (824245564853954829020855 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082F00AtanDown ^ 2)) * q11EdgeS003G017082F00AtanH5)) = q11EdgeS003G017082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F00AtanDown ^ 2) 4 1 q11EdgeS003G017082F00AtanH5 q11EdgeS003G017082F00AtanH4 q11EdgeS003G017082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cd0ddcc7044f7cee : q11EdgeS003G017082F00AtanH3 = N3.frac (62308049530836641401409530399627550554941076871) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G017082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F00AtanH3_exact : hsum (-q11EdgeS003G017082F00AtanDown ^ 2) 3 3 = q11EdgeS003G017082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G017082F00AtanDown = N3.frac (27670554207) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27670554207 : Int) * (27670554207 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (765659570122525398849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanDown) = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F00AtanDown ^ 2) = (q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanDown) := pow_two q11EdgeS003G017082F00AtanDown
  have hBridge8 : (q11EdgeS003G017082F00AtanDown ^ 2) = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F00AtanDown ^ 2)) = N3.frac (-765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F00AtanH3 = N3.frac (62308049530836641401409530399627550554941076871) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cd0ddcc7044f7cee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F00AtanH4 = N3.frac (824245564853954829020855) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0c814ae63b790a05
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-765659570122525398849 : Int) * (824245564853954829020855 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-70121278317941909307864608021462206557110655 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F00AtanDown ^ 2)) * q11EdgeS003G017082F00AtanH4) = N3.frac (-70121278317941909307864608021462206557110655) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-70121278317941909307864608021462206557110655 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62308049530836641401409530399627550554941076871 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082F00AtanDown ^ 2)) * q11EdgeS003G017082F00AtanH4)) = N3.frac (62308049530836641401409530399627550554941076871) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62308049530836641401409530399627550554941076871 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62308049530836641401409530399627550554941076871 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082F00AtanDown ^ 2)) * q11EdgeS003G017082F00AtanH4)) = q11EdgeS003G017082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F00AtanDown ^ 2) 3 2 q11EdgeS003G017082F00AtanH4 q11EdgeS003G017082F00AtanH3 q11EdgeS003G017082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cca464ed97352c62 : q11EdgeS003G017082F00AtanH2 = N3.frac (32976120521834821210950180460947924752215693917144085935713083607426717) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G017082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F00AtanH2_exact : hsum (-q11EdgeS003G017082F00AtanDown ^ 2) 2 4 = q11EdgeS003G017082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G017082F00AtanDown = N3.frac (27670554207) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27670554207 : Int) * (27670554207 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (765659570122525398849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanDown) = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F00AtanDown ^ 2) = (q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanDown) := pow_two q11EdgeS003G017082F00AtanDown
  have hBridge8 : (q11EdgeS003G017082F00AtanDown ^ 2) = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F00AtanDown ^ 2)) = N3.frac (-765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F00AtanH2 = N3.frac (32976120521834821210950180460947924752215693917144085935713083607426717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_cca464ed97352c62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F00AtanH3 = N3.frac (62308049530836641401409530399627550554941076871) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cd0ddcc7044f7cee
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-765659570122525398849 : Int) * (62308049530836641401409530399627550554941076871 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-47706754418953403215916425252052047541053602285179872201312843921479 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F00AtanDown ^ 2)) * q11EdgeS003G017082F00AtanH3) = N3.frac (-47706754418953403215916425252052047541053602285179872201312843921479) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-47706754418953403215916425252052047541053602285179872201312843921479 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (32976120521834821210950180460947924752215693917144085935713083607426717 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082F00AtanDown ^ 2)) * q11EdgeS003G017082F00AtanH3)) = N3.frac (32976120521834821210950180460947924752215693917144085935713083607426717) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (32976120521834821210950180460947924752215693917144085935713083607426717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (32976120521834821210950180460947924752215693917144085935713083607426717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082F00AtanDown ^ 2)) * q11EdgeS003G017082F00AtanH3)) = q11EdgeS003G017082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F00AtanDown ^ 2) 2 3 q11EdgeS003G017082F00AtanH3 q11EdgeS003G017082F00AtanH2 q11EdgeS003G017082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_62a74f25d632cb72 : q11EdgeS003G017082F00AtanH1 = N3.frac (12472396167431264379997124940765809274420785317279958632340855639443455308881276113372836889961) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G017082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F00AtanH1_exact : hsum (-q11EdgeS003G017082F00AtanDown ^ 2) 1 5 = q11EdgeS003G017082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G017082F00AtanDown = N3.frac (27670554207) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27670554207 : Int) * (27670554207 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (765659570122525398849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanDown) = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F00AtanDown ^ 2) = (q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanDown) := pow_two q11EdgeS003G017082F00AtanDown
  have hBridge8 : (q11EdgeS003G017082F00AtanDown ^ 2) = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F00AtanDown ^ 2)) = N3.frac (-765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F00AtanH1 = N3.frac (12472396167431264379997124940765809274420785317279958632340855639443455308881276113372836889961) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_62a74f25d632cb72
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F00AtanH2 = N3.frac (32976120521834821210950180460947924752215693917144085935713083607426717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_cca464ed97352c62
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-765659570122525398849 : Int) * (32976120521834821210950180460947924752215693917144085935713083607426717 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-25248482263056637138833499945320065885419995900736223859256509526511165886959332238963648733 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F00AtanDown ^ 2)) * q11EdgeS003G017082F00AtanH2) = N3.frac (-25248482263056637138833499945320065885419995900736223859256509526511165886959332238963648733) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-25248482263056637138833499945320065885419995900736223859256509526511165886959332238963648733 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12472396167431264379997124940765809274420785317279958632340855639443455308881276113372836889961 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082F00AtanDown ^ 2)) * q11EdgeS003G017082F00AtanH2)) = N3.frac (12472396167431264379997124940765809274420785317279958632340855639443455308881276113372836889961) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12472396167431264379997124940765809274420785317279958632340855639443455308881276113372836889961 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12472396167431264379997124940765809274420785317279958632340855639443455308881276113372836889961 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082F00AtanDown ^ 2)) * q11EdgeS003G017082F00AtanH2)) = q11EdgeS003G017082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F00AtanDown ^ 2) 1 4 q11EdgeS003G017082F00AtanH2 q11EdgeS003G017082F00AtanH1 q11EdgeS003G017082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ecddd2b563b56db6 : q11EdgeS003G017082F00AtanH0 = N3.frac (944927570938091070977210345764594194041199343940260958210668670851145968487033965221115880961292689287124455267072797) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G017082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F00AtanH0_exact : hsum (-q11EdgeS003G017082F00AtanDown ^ 2) 0 6 = q11EdgeS003G017082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G017082F00AtanDown = N3.frac (27670554207) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27670554207 : Int) * (27670554207 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (765659570122525398849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanDown) = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F00AtanDown ^ 2) = (q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanDown) := pow_two q11EdgeS003G017082F00AtanDown
  have hBridge8 : (q11EdgeS003G017082F00AtanDown ^ 2) = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F00AtanDown ^ 2)) = N3.frac (-765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F00AtanH0 = N3.frac (944927570938091070977210345764594194041199343940260958210668670851145968487033965221115880961292689287124455267072797) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ecddd2b563b56db6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F00AtanH1 = N3.frac (12472396167431264379997124940765809274420785317279958632340855639443455308881276113372836889961) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_62a74f25d632cb72
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-765659570122525398849 : Int) * (12472396167431264379997124940765809274420785317279958632340855639443455308881276113372836889961 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-3183203162651085068254056645111513143531882255313852236837139188516711639617665116039900796875593319785030749684963 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F00AtanDown ^ 2)) * q11EdgeS003G017082F00AtanH1) = N3.frac (-3183203162651085068254056645111513143531882255313852236837139188516711639617665116039900796875593319785030749684963) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-3183203162651085068254056645111513143531882255313852236837139188516711639617665116039900796875593319785030749684963 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (944927570938091070977210345764594194041199343940260958210668670851145968487033965221115880961292689287124455267072797 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082F00AtanDown ^ 2)) * q11EdgeS003G017082F00AtanH1)) = N3.frac (944927570938091070977210345764594194041199343940260958210668670851145968487033965221115880961292689287124455267072797) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (944927570938091070977210345764594194041199343940260958210668670851145968487033965221115880961292689287124455267072797 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (944927570938091070977210345764594194041199343940260958210668670851145968487033965221115880961292689287124455267072797 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082F00AtanDown ^ 2)) * q11EdgeS003G017082F00AtanH1)) = q11EdgeS003G017082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F00AtanDown ^ 2) 0 5 q11EdgeS003G017082F00AtanH1 q11EdgeS003G017082F00AtanH0 q11EdgeS003G017082F00AtanH1_exact hBridge33
theorem q11EdgeS003G017082F00AtanP0_exact : (q11EdgeS003G017082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G017082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G017082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e7cb1d6d15225dfc : q11EdgeS003G017082F00AtanP1 = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G017082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F00AtanP1_exact : (q11EdgeS003G017082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G017082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G017082F00AtanP1 = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e7cb1d6d15225dfc
  have hBridge2 : q11EdgeS003G017082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082F00AtanDown = N3.frac (27670554207) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27670554207 : Int) * (27670554207 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (765659570122525398849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanDown) = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F00AtanDown ^ 2) = (q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanDown) := pow_two q11EdgeS003G017082F00AtanDown
  have hBridge10 : (q11EdgeS003G017082F00AtanDown ^ 2) = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (765659570122525398849 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (765659570122525398849 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F00AtanP0 * (q11EdgeS003G017082F00AtanDown ^ 2)) = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (765659570122525398849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (765659570122525398849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F00AtanP0 * (q11EdgeS003G017082F00AtanDown ^ 2)) = q11EdgeS003G017082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F00AtanDown ^ 2) 0 q11EdgeS003G017082F00AtanP0 q11EdgeS003G017082F00AtanP1 q11EdgeS003G017082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c54c40668fe92709 : q11EdgeS003G017082F00AtanP2 = N3.frac (586234577320210388408620143223106530524801) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G017082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F00AtanP2_exact : (q11EdgeS003G017082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G017082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G017082F00AtanP2 = N3.frac (586234577320210388408620143223106530524801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c54c40668fe92709
  have hBridge2 : q11EdgeS003G017082F00AtanP1 = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e7cb1d6d15225dfc
  have hBridge3 : q11EdgeS003G017082F00AtanDown = N3.frac (27670554207) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27670554207 : Int) * (27670554207 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (765659570122525398849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanDown) = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F00AtanDown ^ 2) = (q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanDown) := pow_two q11EdgeS003G017082F00AtanDown
  have hBridge10 : (q11EdgeS003G017082F00AtanDown ^ 2) = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (765659570122525398849 : Int) * (765659570122525398849 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (586234577320210388408620143223106530524801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F00AtanP1 * (q11EdgeS003G017082F00AtanDown ^ 2)) = N3.frac (586234577320210388408620143223106530524801) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (586234577320210388408620143223106530524801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (586234577320210388408620143223106530524801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F00AtanP1 * (q11EdgeS003G017082F00AtanDown ^ 2)) = q11EdgeS003G017082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F00AtanDown ^ 2) 1 q11EdgeS003G017082F00AtanP1 q11EdgeS003G017082F00AtanP2 q11EdgeS003G017082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_82e481d91e9573c9 : q11EdgeS003G017082F00AtanP3 = N3.frac (448856114461952663703710790581901549663957640040937835811354049) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G017082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F00AtanP3_exact : (q11EdgeS003G017082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G017082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G017082F00AtanP3 = N3.frac (448856114461952663703710790581901549663957640040937835811354049) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_82e481d91e9573c9
  have hBridge2 : q11EdgeS003G017082F00AtanP2 = N3.frac (586234577320210388408620143223106530524801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c54c40668fe92709
  have hBridge3 : q11EdgeS003G017082F00AtanDown = N3.frac (27670554207) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27670554207 : Int) * (27670554207 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (765659570122525398849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanDown) = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F00AtanDown ^ 2) = (q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanDown) := pow_two q11EdgeS003G017082F00AtanDown
  have hBridge10 : (q11EdgeS003G017082F00AtanDown ^ 2) = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (586234577320210388408620143223106530524801 : Int) * (765659570122525398849 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (448856114461952663703710790581901549663957640040937835811354049 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F00AtanP2 * (q11EdgeS003G017082F00AtanDown ^ 2)) = N3.frac (448856114461952663703710790581901549663957640040937835811354049) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (448856114461952663703710790581901549663957640040937835811354049 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (448856114461952663703710790581901549663957640040937835811354049 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F00AtanP2 * (q11EdgeS003G017082F00AtanDown ^ 2)) = q11EdgeS003G017082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F00AtanDown ^ 2) 2 q11EdgeS003G017082F00AtanP2 q11EdgeS003G017082F00AtanP3 q11EdgeS003G017082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_37d5ee8b8d2a4740 : q11EdgeS003G017082F00AtanP4 = N3.frac (343670979645805732302000958476953920475432051345386837529908623295899960376476089601) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G017082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F00AtanP4_exact : (q11EdgeS003G017082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G017082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G017082F00AtanP4 = N3.frac (343670979645805732302000958476953920475432051345386837529908623295899960376476089601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_37d5ee8b8d2a4740
  have hBridge2 : q11EdgeS003G017082F00AtanP3 = N3.frac (448856114461952663703710790581901549663957640040937835811354049) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_82e481d91e9573c9
  have hBridge3 : q11EdgeS003G017082F00AtanDown = N3.frac (27670554207) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27670554207 : Int) * (27670554207 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (765659570122525398849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanDown) = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F00AtanDown ^ 2) = (q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanDown) := pow_two q11EdgeS003G017082F00AtanDown
  have hBridge10 : (q11EdgeS003G017082F00AtanDown ^ 2) = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (448856114461952663703710790581901549663957640040937835811354049 : Int) * (765659570122525398849 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (343670979645805732302000958476953920475432051345386837529908623295899960376476089601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F00AtanP3 * (q11EdgeS003G017082F00AtanDown ^ 2)) = N3.frac (343670979645805732302000958476953920475432051345386837529908623295899960376476089601) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (343670979645805732302000958476953920475432051345386837529908623295899960376476089601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (343670979645805732302000958476953920475432051345386837529908623295899960376476089601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F00AtanP3 * (q11EdgeS003G017082F00AtanDown ^ 2)) = q11EdgeS003G017082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F00AtanDown ^ 2) 3 q11EdgeS003G017082F00AtanP3 q11EdgeS003G017082F00AtanP4 q11EdgeS003G017082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_03eb4ed794688362 : q11EdgeS003G017082F00AtanP5 = N3.frac (263134974539194793151814072107325584019202566678173347303501467976577562460724356470714160645474386269249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G017082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F00AtanP5_exact : (q11EdgeS003G017082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G017082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G017082F00AtanP5 = N3.frac (263134974539194793151814072107325584019202566678173347303501467976577562460724356470714160645474386269249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_03eb4ed794688362
  have hBridge2 : q11EdgeS003G017082F00AtanP4 = N3.frac (343670979645805732302000958476953920475432051345386837529908623295899960376476089601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_37d5ee8b8d2a4740
  have hBridge3 : q11EdgeS003G017082F00AtanDown = N3.frac (27670554207) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27670554207 : Int) * (27670554207 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (765659570122525398849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanDown) = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F00AtanDown ^ 2) = (q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanDown) := pow_two q11EdgeS003G017082F00AtanDown
  have hBridge10 : (q11EdgeS003G017082F00AtanDown ^ 2) = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (343670979645805732302000958476953920475432051345386837529908623295899960376476089601 : Int) * (765659570122525398849 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (263134974539194793151814072107325584019202566678173347303501467976577562460724356470714160645474386269249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F00AtanP4 * (q11EdgeS003G017082F00AtanDown ^ 2)) = N3.frac (263134974539194793151814072107325584019202566678173347303501467976577562460724356470714160645474386269249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (263134974539194793151814072107325584019202566678173347303501467976577562460724356470714160645474386269249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (263134974539194793151814072107325584019202566678173347303501467976577562460724356470714160645474386269249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F00AtanP4 * (q11EdgeS003G017082F00AtanDown ^ 2)) = q11EdgeS003G017082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F00AtanDown ^ 2) 4 q11EdgeS003G017082F00AtanP4 q11EdgeS003G017082F00AtanP5 q11EdgeS003G017082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_182c626ec76c4305 : q11EdgeS003G017082F00AtanP6 = N3.frac (201471811489881551177393209183873973502982422062361188439027299866438062563413519494378183506747947557886102027383222828694401) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G017082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F00AtanP6_exact : (q11EdgeS003G017082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G017082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G017082F00AtanP6 = N3.frac (201471811489881551177393209183873973502982422062361188439027299866438062563413519494378183506747947557886102027383222828694401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_182c626ec76c4305
  have hBridge2 : q11EdgeS003G017082F00AtanP5 = N3.frac (263134974539194793151814072107325584019202566678173347303501467976577562460724356470714160645474386269249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_03eb4ed794688362
  have hBridge3 : q11EdgeS003G017082F00AtanDown = N3.frac (27670554207) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27670554207 : Int) * (27670554207 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (765659570122525398849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanDown) = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F00AtanDown ^ 2) = (q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanDown) := pow_two q11EdgeS003G017082F00AtanDown
  have hBridge10 : (q11EdgeS003G017082F00AtanDown ^ 2) = N3.frac (765659570122525398849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (263134974539194793151814072107325584019202566678173347303501467976577562460724356470714160645474386269249 : Int) * (765659570122525398849 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (201471811489881551177393209183873973502982422062361188439027299866438062563413519494378183506747947557886102027383222828694401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F00AtanP5 * (q11EdgeS003G017082F00AtanDown ^ 2)) = N3.frac (201471811489881551177393209183873973502982422062361188439027299866438062563413519494378183506747947557886102027383222828694401) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (201471811489881551177393209183873973502982422062361188439027299866438062563413519494378183506747947557886102027383222828694401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (201471811489881551177393209183873973502982422062361188439027299866438062563413519494378183506747947557886102027383222828694401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F00AtanP5 * (q11EdgeS003G017082F00AtanDown ^ 2)) = q11EdgeS003G017082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F00AtanDown ^ 2) 5 q11EdgeS003G017082F00AtanP5 q11EdgeS003G017082F00AtanP6 q11EdgeS003G017082F00AtanP5_exact hBridge19
def q11EdgeS003G017082F00AtanSeries : QI := ⟨((25682624454605438778365971518993414557252452719068072358564473504054282863637077195757044382489477782177700784997304804034079776135694722196490673174177 : Rat) / (5005 * 2 ^ 494)), ((25682624454842552382776720522902448703065248909273065241944935657982968390132406053593558128487240198466364410391281845060489051101910211979557598939487 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS003G017082F00AtanShifted : QI := ⟨((25682624454605438778365971518993414557252452719068072358564473504054282863637077195757044382489477782177700784997304804034079776135694722196490673174177 : Rat) / (5005 * 2 ^ 494)), ((25682624454842552382776720522902448703065248909273065241944935657982968390132406053593558128487240198466364410391281845060489051101910211979557598939487 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS003G017082F00AtanPositive : QI := ⟨((7179728418542797669015006729545267890437733622642953528282296006140708318986189055416854553586583109714923380467400040936054470180227381387379849711954756890232337757 : Rat) / (95462799072265625 * 2 ^ 494)), ((7179728418547320252131360639578010848396044175578622417959990757478970748835253528744295360213524008424944252251392773150502663750641561583641835339975705646319028899 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS003G017082F00AtanValue : QI := ⟨((808399107849 : Rat) / 549755813888), ((404199553925 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_a396cccf070107ff : q11EdgeS003G017082F00AtanSeries.lo = N3.frac (25682624454605438778365971518993414557252452719068072358564473504054282863637077195757044382489477782177700784997304804034079776135694722196490673174177) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G017082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_625f824ff0d7e5cc : q11EdgeS003G017082F00AtanSeries.hi = N3.frac (25682624454842552382776720522902448703065248909273065241944935657982968390132406053593558128487240198466364410391281845060489051101910211979557598939487) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G017082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F00AtanSeries_exact : atser q11EdgeS003G017082F00AtanRatio = q11EdgeS003G017082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G017082F00AtanRatio q11EdgeS003G017082F00AtanDown q11EdgeS003G017082F00AtanUp q11EdgeS003G017082F00AtanH0 q11EdgeS003G017082F00AtanP6 q11EdgeS003G017082F00AtanSeries
    q11EdgeS003G017082F00AtanDown_exact q11EdgeS003G017082F00AtanUp_exact q11EdgeS003G017082F00AtanH0_exact q11EdgeS003G017082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F00AtanDown = N3.frac (27670554207) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G017082F00AtanUp = N3.frac (110682216829) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G017082F00AtanH0 = N3.frac (944927570938091070977210345764594194041199343940260958210668670851145968487033965221115880961292689287124455267072797) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ecddd2b563b56db6
  have hBridge7 : q11EdgeS003G017082F00AtanP6 = N3.frac (201471811489881551177393209183873973502982422062361188439027299866438062563413519494378183506747947557886102027383222828694401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_182c626ec76c4305
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (27670554207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27670554207 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G017082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (27670554207 : Int) * (944927570938091070977210345764594194041199343940260958210668670851145968487033965221115880961292689287124455267072797 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (26146669573331286820577583334120416507574482837791827813894069182503275349089987111301039725168008627712185426622884491603606979 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanH0) = N3.frac (26146669573331286820577583334120416507574482837791827813894069182503275349089987111301039725168008627712185426622884491603606979) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27670554207 : Int) * (201471811489881551177393209183873973502982422062361188439027299866438062563413519494378183506747947557886102027383222828694401 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (5574836681013252893863303467676075014070756785844717999115046615307118270168991166125842758481662433186480656480640065643748297907895007 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanP6) = N3.frac (5574836681013252893863303467676075014070756785844717999115046615307118270168991166125842758481662433186480656480640065643748297907895007) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5574836681013252893863303467676075014070756785844717999115046615307118270168991166125842758481662433186480656480640065643748297907895007 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (5574836681013252893863303467676075014070756785844717999115046615307118270168991166125842758481662433186480656480640065643748297907895007 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanP6) / (13 : Rat)) = N3.frac (5574836681013252893863303467676075014070756785844717999115046615307118270168991166125842758481662433186480656480640065643748297907895007) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((26146669573331286820577583334120416507574482837791827813894069182503275349089987111301039725168008627712185426622884491603606979 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (5574836681013252893863303467676075014070756785844717999115046615307118270168991166125842758481662433186480656480640065643748297907895007 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (25682624454605438778365971518993414557252452719068072358564473504054282863637077195757044382489477782177700784997304804034079776135694722196490673174177 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanH0) - ((q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanP6) / (13 : Rat))) = N3.frac (25682624454605438778365971518993414557252452719068072358564473504054282863637077195757044382489477782177700784997304804034079776135694722196490673174177) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((26146669573331286820577583334120416507574482837791827813894069182503275349089987111301039725168008627712185426622884491603606979 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (5574836681013252893863303467676075014070756785844717999115046615307118270168991166125842758481662433186480656480640065643748297907895007 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (25682624454609731402610351723721689300922563296828906841289573936913601449530863676825074505687394681101731665070858394139569868986240408385879752329567 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanH0) + ((q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanP6) / (13 : Rat))) = N3.frac (25682624454609731402610351723721689300922563296828906841289573936913601449530863676825074505687394681101731665070858394139569868986240408385879752329567) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((110682216829 : Int) * 274877906944 - (27670554207 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G017082F00AtanUp - q11EdgeS003G017082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((25682624454609731402610351723721689300922563296828906841289573936913601449530863676825074505687394681101731665070858394139569868986240408385879752329567 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (25682624454842552382776720522902448703065248909273065241944935657982968390132406053593558128487240198466364410391281845060489051101910211979557598939487 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanH0) + ((q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G017082F00AtanUp - q11EdgeS003G017082F00AtanDown)) = N3.frac (25682624454842552382776720522902448703065248909273065241944935657982968390132406053593558128487240198466364410391281845060489051101910211979557598939487) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G017082F00AtanSeries.lo = N3.frac (25682624454605438778365971518993414557252452719068072358564473504054282863637077195757044382489477782177700784997304804034079776135694722196490673174177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a396cccf070107ff
  have hBridge52 : q11EdgeS003G017082F00AtanSeries.hi = N3.frac (25682624454842552382776720522902448703065248909273065241944935657982968390132406053593558128487240198466364410391281845060489051101910211979557598939487) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_625f824ff0d7e5cc
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (25682624454605438778365971518993414557252452719068072358564473504054282863637077195757044382489477782177700784997304804034079776135694722196490673174177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (25682624454605438778365971518993414557252452719068072358564473504054282863637077195757044382489477782177700784997304804034079776135694722196490673174177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanH0) - ((q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanP6) / (13 : Rat))) = q11EdgeS003G017082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (25682624454842552382776720522902448703065248909273065241944935657982968390132406053593558128487240198466364410391281845060489051101910211979557598939487 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (25682624454842552382776720522902448703065248909273065241944935657982968390132406053593558128487240198466364410391281845060489051101910211979557598939487 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanH0) + ((q11EdgeS003G017082F00AtanDown * q11EdgeS003G017082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G017082F00AtanUp - q11EdgeS003G017082F00AtanDown)) = q11EdgeS003G017082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fff8895e3b7e0973 : q11EdgeS003G017082F00AtanShifted.lo = N3.frac (25682624454605438778365971518993414557252452719068072358564473504054282863637077195757044382489477782177700784997304804034079776135694722196490673174177) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G017082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab7680bb0d9f7898 : q11EdgeS003G017082F00AtanShifted.hi = N3.frac (25682624454842552382776720522902448703065248909273065241944935657982968390132406053593558128487240198466364410391281845060489051101910211979557598939487) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G017082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F00AtanShifted_exact : atanS q11EdgeS003G017082F00AtanReduced = q11EdgeS003G017082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G017082F00AtanReduced q11EdgeS003G017082F00AtanRatio q11EdgeS003G017082F00AtanIndex q11EdgeS003G017082F00AtanSeries q11EdgeS003G017082F00AtanShifted
    q11EdgeS003G017082F00AtanIndex_exact q11EdgeS003G017082F00AtanRatio_exact q11EdgeS003G017082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F00AtanSeries.lo = N3.frac (25682624454605438778365971518993414557252452719068072358564473504054282863637077195757044382489477782177700784997304804034079776135694722196490673174177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a396cccf070107ff
  have hBridge5 : q11EdgeS003G017082F00AtanSeries.hi = N3.frac (25682624454842552382776720522902448703065248909273065241944935657982968390132406053593558128487240198466364410391281845060489051101910211979557598939487) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_625f824ff0d7e5cc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (25682624454605438778365971518993414557252452719068072358564473504054282863637077195757044382489477782177700784997304804034079776135694722196490673174177 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (25682624454605438778365971518993414557252452719068072358564473504054282863637077195757044382489477782177700784997304804034079776135694722196490673174177 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G017082F00AtanSeries.lo) = N3.frac (25682624454605438778365971518993414557252452719068072358564473504054282863637077195757044382489477782177700784997304804034079776135694722196490673174177) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (25682624454842552382776720522902448703065248909273065241944935657982968390132406053593558128487240198466364410391281845060489051101910211979557598939487 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (25682624454842552382776720522902448703065248909273065241944935657982968390132406053593558128487240198466364410391281845060489051101910211979557598939487 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G017082F00AtanSeries.hi) = N3.frac (25682624454842552382776720522902448703065248909273065241944935657982968390132406053593558128487240198466364410391281845060489051101910211979557598939487) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G017082F00AtanShifted.lo = N3.frac (25682624454605438778365971518993414557252452719068072358564473504054282863637077195757044382489477782177700784997304804034079776135694722196490673174177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fff8895e3b7e0973
  have hBridge17 : q11EdgeS003G017082F00AtanShifted.hi = N3.frac (25682624454842552382776720522902448703065248909273065241944935657982968390132406053593558128487240198466364410391281845060489051101910211979557598939487) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ab7680bb0d9f7898
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (25682624454605438778365971518993414557252452719068072358564473504054282863637077195757044382489477782177700784997304804034079776135694722196490673174177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (25682624454605438778365971518993414557252452719068072358564473504054282863637077195757044382489477782177700784997304804034079776135694722196490673174177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G017082F00AtanSeries.lo) = q11EdgeS003G017082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (25682624454842552382776720522902448703065248909273065241944935657982968390132406053593558128487240198466364410391281845060489051101910211979557598939487 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (25682624454842552382776720522902448703065248909273065241944935657982968390132406053593558128487240198466364410391281845060489051101910211979557598939487 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G017082F00AtanSeries.hi) = q11EdgeS003G017082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G017082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_15196e7c2eb1c3c9 : q11EdgeS003G017082F00AtanPositive.lo = N3.frac (7179728418542797669015006729545267890437733622642953528282296006140708318986189055416854553586583109714923380467400040936054470180227381387379849711954756890232337757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G017082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b839c006db234439 : q11EdgeS003G017082F00AtanPositive.hi = N3.frac (7179728418547320252131360639578010848396044175578622417959990757478970748835253528744295360213524008424944252251392773150502663750641561583641835339975705646319028899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G017082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F00AtanPositive_exact : atanP q11EdgeS003G017082F00AtanMagnitude = q11EdgeS003G017082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G017082F00AtanMagnitude q11EdgeS003G017082F00AtanReduced q11EdgeS003G017082F00AtanShifted q11EdgeS003G017082F00AtanPositive
    q11EdgeS003G017082F00AtanReduced_exact q11EdgeS003G017082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F00AtanMagnitude = N3.frac (693364827581084188529) (69797493950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (69797493950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69797493949999999999 rfl
  have hInt7 : (1 : Int) * 69797493950000000000 < (693364827581084188529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 623567333631084188528 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G017082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G017082F00AtanShifted.lo = N3.frac (25682624454605438778365971518993414557252452719068072358564473504054282863637077195757044382489477782177700784997304804034079776135694722196490673174177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fff8895e3b7e0973
  have hBridge24 : q11EdgeS003G017082F00AtanShifted.hi = N3.frac (25682624454842552382776720522902448703065248909273065241944935657982968390132406053593558128487240198466364410391281845060489051101910211979557598939487) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ab7680bb0d9f7898
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (25682624454842552382776720522902448703065248909273065241944935657982968390132406053593558128487240198466364410391281845060489051101910211979557598939487 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7179728418542797669015006729545267890437733622642953528282296006140708318986189055416854553586583109714923380467400040936054470180227381387379849711954756890232337757 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082F00AtanShifted.hi) = N3.frac (7179728418542797669015006729545267890437733622642953528282296006140708318986189055416854553586583109714923380467400040936054470180227381387379849711954756890232337757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (25682624454605438778365971518993414557252452719068072358564473504054282863637077195757044382489477782177700784997304804034079776135694722196490673174177 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7179728418547320252131360639578010848396044175578622417959990757478970748835253528744295360213524008424944252251392773150502663750641561583641835339975705646319028899 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082F00AtanShifted.lo) = N3.frac (7179728418547320252131360639578010848396044175578622417959990757478970748835253528744295360213524008424944252251392773150502663750641561583641835339975705646319028899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G017082F00AtanPositive.lo = N3.frac (7179728418542797669015006729545267890437733622642953528282296006140708318986189055416854553586583109714923380467400040936054470180227381387379849711954756890232337757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_15196e7c2eb1c3c9
  have hBridge46 : q11EdgeS003G017082F00AtanPositive.hi = N3.frac (7179728418547320252131360639578010848396044175578622417959990757478970748835253528744295360213524008424944252251392773150502663750641561583641835339975705646319028899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b839c006db234439
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7179728418542797669015006729545267890437733622642953528282296006140708318986189055416854553586583109714923380467400040936054470180227381387379849711954756890232337757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7179728418542797669015006729545267890437733622642953528282296006140708318986189055416854553586583109714923380467400040936054470180227381387379849711954756890232337757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082F00AtanShifted.hi) = q11EdgeS003G017082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7179728418547320252131360639578010848396044175578622417959990757478970748835253528744295360213524008424944252251392773150502663750641561583641835339975705646319028899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7179728418547320252131360639578010848396044175578622417959990757478970748835253528744295360213524008424944252251392773150502663750641561583641835339975705646319028899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082F00AtanShifted.lo) = q11EdgeS003G017082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G017082F00AtanValue_exact : atanI q11EdgeS003G017082F00AtanArgument = q11EdgeS003G017082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G017082F00AtanArgument q11EdgeS003G017082F00AtanMagnitude q11EdgeS003G017082F00AtanPositive q11EdgeS003G017082F00AtanValue
    q11EdgeS003G017082F00AtanMagnitude_exact q11EdgeS003G017082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F00AtanArgument = N3.frac (693364827581084188529) (69797493950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (69797493950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69797493949999999999 rfl
  have hInt7 : (0 : Int) * 69797493950000000000 ≤ (693364827581084188529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 693364827581084188529 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G017082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082F00AtanPositive.lo = N3.frac (7179728418542797669015006729545267890437733622642953528282296006140708318986189055416854553586583109714923380467400040936054470180227381387379849711954756890232337757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_15196e7c2eb1c3c9
  have hBridge10 : q11EdgeS003G017082F00AtanPositive.hi = N3.frac (7179728418547320252131360639578010848396044175578622417959990757478970748835253528744295360213524008424944252251392773150502663750641561583641835339975705646319028899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b839c006db234439
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1616798215698 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7179728418542797669015006729545267890437733622642953528282296006140708318986189055416854553586583109714923380467400040936054470180227381387379849711954756890232337757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1092799189133280203015034716872019006333281514479918424986280650494237259104634617690338780729944637155096019374157537762968672572621466977667552045709442032894738432 rfl
  have hInt13 : (7179728418542797669015006729545267890437733622642953528282296006140708318986189055416854553586583109714923380467400040936054470180227381387379849711954756890232337757 : Int) * 1099511627776 < ((1616798215698 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3789810652845326396380244700351355168751635268032013015654369531669820726143155047529077483592798273987070790082917508359442926888265366759201926354290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS003G017082F00AtanPositive.lo) = N3.frac (1616798215698) 1099511627776 := root129_rdn_cert (1616798215698 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1616798215700 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7179728418547320252131360639578010848396044175578622417959990757478970748835253528744295360213524008424944252251392773150502663750641561583641835339975705646319028899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1182822071169216029823222462591814436464281032852707027530109103140068332883421295145158032410589064165367267578688909869389615216333601656029077878469607343075098623 rfl
  have hInt17 : (7179728418547320252131360639578010848396044175578622417959990757478970748835253528744295360213524008424944252251392773150502663750641561583641835339975705646319028899 : Int) * 1099511627776 ≤ (1616798215700 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3699787770809390569572056954631559738620635749659224413110541079023989652364368370074258231912153846976799541878386136253021984244553232080840400521530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS003G017082F00AtanPositive.hi) = N3.frac (1616798215700) 1099511627776 := root129_rup_cert (1616798215700 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G017082F00AtanValue.lo = N3.frac (808399107849) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G017082F00AtanValue.hi = N3.frac (404199553925) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1616798215698 : Int) * 549755813888 = (808399107849 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G017082F00AtanPositive.lo) = q11EdgeS003G017082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1616798215700 : Int) * 274877906944 = (404199553925 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G017082F00AtanPositive.hi) = q11EdgeS003G017082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G017082F00 : EV := ⟨⟨((648006724687 : Rat) / 1099511627776), ((162001681173 : Rat) / 274877906944)⟩, ⟨((1162922983167 : Rat) / 1099511627776), ((4542667903 : Rat) / 4294967296)⟩, ⟨((808399107849 : Rat) / 549755813888), ((404199553925 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G017082F00AtU_exact : edge q11EdgeS003G017082F00U q11EdgeS003G017082Y = q11EdgeS003G017082F00 := by
  refine q11Edge082_exact q11EdgeS003G017082F00U q11EdgeS003G017082Y q11EdgeS003G017082F00LogArgument q11EdgeS003G017082F00AtanArgument q11EdgeS003G017082F00LogValue q11EdgeS003G017082F00AtanValue q11EdgeS003G017082F00
    q11EdgeS003G017082F00LogArgument_exact q11EdgeS003G017082F00AtanArgument_exact q11EdgeS003G017082F00LogValue_exact q11EdgeS003G017082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F00U = N3.frac (14560661379202767959109) (5081936475708313205000) := rfl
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
  have hInt18 : (0 : Int) * 5081936475708313205000 ≤ (14560661379202767959109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14560661379202767959109 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G017082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1016387295141662641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016387295141662640 rfl
  have hInt22 : (0 : Int) * 1016387295141662641 ≤ (293149474590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293149474590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G017082F00LogValue.lo = N3.frac (1162922983167) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G017082F00LogValue.hi = N3.frac (4542667903) (2147483648) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1162922983167 : Int) * (1099511627776 : Int) = (1162922983167 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F00LogValue.lo) = N3.frac (1162922983167) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4542667903 : Int) * (4294967296 : Int) = (4542667903 : Int) * 2 * 2147483648 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F00LogValue.hi) = N3.frac (4542667903) (4294967296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G017082F00AtanValue.lo = N3.frac (808399107849) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G017082F00AtanValue.hi = N3.frac (404199553925) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1162922983167 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (63411355391 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F00LogValue.lo) - (1 : Rat)) = N3.frac (63411355391) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14560661379202767959109 : Int) * (63411355391 : Int) * (5587648246660276134604785582080000 : Int) = (923311273444634935305968554706619 : Int) * 5081936475708313205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F00LogValue.lo) - (1 : Rat))) = N3.frac (923311273444634935305968554706619) (5587648246660276134604785582080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4365350192703340730159988736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (293149474590000000 : Int) * (808399107849 : Int) * (4365350192703340730159988736 : Int) = (1851420107226242930132109375 : Int) * 1016387295141662641 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G017082Y * q11EdgeS003G017082F00AtanValue.lo) = N3.frac (1851420107226242930132109375) (4365350192703340730159988736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4365350192703340730159988736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((923311273444634935305968554706619 : Int) * 4365350192703340730159988736 + (1851420107226242930132109375 : Int) * 5587648246660276134604785582080000) * (5587648246660276134604785582080000 : Int) = (3293129010694225885875068554706619 : Int) * 5587648246660276134604785582080000 * 4365350192703340730159988736 := rfl
  have hBridge57 : ((q11EdgeS003G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F00AtanValue.lo)) = N3.frac (3293129010694225885875068554706619) (5587648246660276134604785582080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4542667903 : Int) * 1 - (1 : Int) * 4294967296) * (4294967296 : Int) = (247700607 : Int) * 4294967296 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F00LogValue.hi) - (1 : Rat)) = N3.frac (247700607) (4294967296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21826750963516703650799943680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14560661379202767959109 : Int) * (247700607 : Int) * (21826750963516703650799943680000 : Int) = (3606684661949982799551450479163 : Int) * 5081936475708313205000 * 4294967296 := rfl
  have hBridge67 : (q11EdgeS003G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F00LogValue.hi) - (1 : Rat))) = N3.frac (3606684661949982799551450479163) (21826750963516703650799943680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2182675096351670365079994368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (293149474590000000 : Int) * (404199553925 : Int) * (2182675096351670365079994368 : Int) = (925710053614266580201171875 : Int) * 1016387295141662641 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G017082Y * q11EdgeS003G017082F00AtanValue.hi) = N3.frac (925710053614266580201171875) (2182675096351670365079994368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21826750963516703650799943680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2182675096351670365079994368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21826750963516703650799943680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3606684661949982799551450479163 : Int) * 2182675096351670365079994368 + (925710053614266580201171875 : Int) * 21826750963516703650799943680000) * (21826750963516703650799943680000 : Int) = (12863785198092648601563169229163 : Int) * 21826750963516703650799943680000 * 2182675096351670365079994368 := rfl
  have hBridge77 : ((q11EdgeS003G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F00AtanValue.hi)) = N3.frac (12863785198092648601563169229163) (21826750963516703650799943680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5587648246660276134604785582080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (648006724687 : Int) * 5587648246660276134604785582080000 ≤ (3293129010694225885875068554706619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3392991206492388521484762002489344 rfl
  have hInt80 : (3293129010694225885875068554706619 : Int) * 1099511627776 < ((648006724687 : Int)+1) * 5587648246660276134604785582080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2194657040167887613120023579590655 rfl
  have hBridge81 : (rdn ((q11EdgeS003G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F00AtanValue.lo))) = N3.frac (648006724687) 1099511627776 := root129_rdn_cert (648006724687 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21826750963516703650799943680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((648006724692 : Int)-1) * 21826750963516703650799943680000 < (12863785198092648601563169229163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1075106540136551082299897151487 rfl
  have hInt84 : (12863785198092648601563169229163 : Int) * 1099511627776 ≤ (648006724692 : Int) * 21826750963516703650799943680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20751644423380152568500046528512 rfl
  have hBridge85 : (rup ((q11EdgeS003G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F00AtanValue.hi))) = N3.frac (648006724692) 1099511627776 := root129_rup_cert (648006724692 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G017082F00.g.lo = N3.frac (648006724687) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (648006724687 : Int) * 1099511627776 = (648006724687 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F00AtanValue.lo))) = q11EdgeS003G017082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G017082F00.g.hi = N3.frac (162001681173) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (648006724692 : Int) * 274877906944 = (162001681173 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F00AtanValue.hi))) = q11EdgeS003G017082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G017082F00.l.lo = N3.frac (1162922983167) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1162922983167 : Int) * 1099511627776 = (1162922983167 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F00LogValue.lo) = q11EdgeS003G017082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G017082F00.l.hi = N3.frac (4542667903) (4294967296) := rfl
  have hInt102 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4542667903 : Int) * 4294967296 = (4542667903 : Int) * 4294967296 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F00LogValue.hi) = q11EdgeS003G017082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G017082F00.a.lo = N3.frac (808399107849) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (808399107849 : Int) * 549755813888 = (808399107849 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G017082F00AtanValue.lo = q11EdgeS003G017082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G017082F00.a.hi = N3.frac (404199553925) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (404199553925 : Int) * 274877906944 = (404199553925 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G017082F00AtanValue.hi = q11EdgeS003G017082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G017082F00_exact : edge (q11EdgeS003G017082X + frequencyEdge 0) q11EdgeS003G017082Y = q11EdgeS003G017082F00 := by
  rw [q11EdgeS003G017082F00U_exact]
  exact q11EdgeS003G017082F00AtU_exact

end Li2Lean.P0.Q11Data
end
