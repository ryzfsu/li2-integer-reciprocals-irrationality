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
def q11EdgeS003G017082F04U : Rat := ((34888407282036020779109 : Rat) / 5081936475708313205000)
def q11EdgeS003G017082F04LogArgument : Rat := ((1219349378038533869140043295640003619370833881 : Rat) / 25826078343134631049929012346377372025000000)
def q11EdgeS003G017082F04AtanArgument : Rat := ((34888407282036020779109 : Rat) / 1465747372950000000000)
theorem q11EdgeS003G017082F04U_exact : q11EdgeS003G017082X + frequencyEdge 4 = q11EdgeS003G017082F04U := by
  have hBridge1 : q11EdgeS003G017082X = N3.frac (12019693141348611356609) (5081936475708313205000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019693141348611356609 : Int) * 2 + (9 : Int) * 5081936475708313205000) * (5081936475708313205000 : Int) = (34888407282036020779109 : Int) * 5081936475708313205000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G017082X + frequencyEdge 4) = N3.frac (34888407282036020779109) (5081936475708313205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G017082F04U = N3.frac (34888407282036020779109) (5081936475708313205000) := rfl
  have hInt9 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34888407282036020779109 : Int) * 5081936475708313205000 = (34888407282036020779109 : Int) * 5081936475708313205000 := rfl
  have hBridge12 : (q11EdgeS003G017082X + frequencyEdge 4) = q11EdgeS003G017082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G017082F04LogArgument_exact : q11EdgeS003G017082F04U ^ 2 + q11EdgeS003G017082Y ^ 2 = q11EdgeS003G017082F04LogArgument := by
  have hBridge1 : q11EdgeS003G017082F04U = N3.frac (34888407282036020779109) (5081936475708313205000) := rfl
  have hInt2 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34888407282036020779109 : Int) * (34888407282036020779109 : Int) * (25826078343134631049929012346377372025000000 : Int) = (1217200962677224042748340795640003619370833881 : Int) * 5081936475708313205000 * 5081936475708313205000 := rfl
  have hBridge6 : (q11EdgeS003G017082F04U * q11EdgeS003G017082F04U) = N3.frac (1217200962677224042748340795640003619370833881) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F04U ^ 2) = (q11EdgeS003G017082F04U * q11EdgeS003G017082F04U) := pow_two q11EdgeS003G017082F04U
  have hBridge8 : (q11EdgeS003G017082F04U ^ 2) = N3.frac (1217200962677224042748340795640003619370833881) (25826078343134631049929012346377372025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1217200962677224042748340795640003619370833881 : Int) * 1033043133725385241997160493855094881 + (85936614452393055668100000000000000 : Int) * 25826078343134631049929012346377372025000000) * (25826078343134631049929012346377372025000000 : Int) = (1219349378038533869140043295640003619370833881 : Int) * 25826078343134631049929012346377372025000000 * 1033043133725385241997160493855094881 := rfl
  have hBridge21 : ((q11EdgeS003G017082F04U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = N3.frac (1219349378038533869140043295640003619370833881) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G017082F04LogArgument = N3.frac (1219349378038533869140043295640003619370833881) (25826078343134631049929012346377372025000000) := rfl
  have hInt23 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1219349378038533869140043295640003619370833881 : Int) * 25826078343134631049929012346377372025000000 = (1219349378038533869140043295640003619370833881 : Int) * 25826078343134631049929012346377372025000000 := rfl
  have hBridge26 : ((q11EdgeS003G017082F04U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = q11EdgeS003G017082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G017082F04AtanArgument_exact : q11EdgeS003G017082F04U / q11EdgeS003G017082Y = q11EdgeS003G017082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G017082F04U = N3.frac (34888407282036020779109) (5081936475708313205000) := rfl
  have hBridge2 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (293149474590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34888407282036020779109 : Int) * 1016387295141662641 * (1465747372950000000000 : Int) = (34888407282036020779109 : Int) * 5081936475708313205000 * (293149474590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G017082F04U / q11EdgeS003G017082Y) = N3.frac (34888407282036020779109) (1465747372950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G017082F04AtanArgument = N3.frac (34888407282036020779109) (1465747372950000000000) := rfl
  have hInt10 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34888407282036020779109 : Int) * 1465747372950000000000 = (34888407282036020779109 : Int) * 1465747372950000000000 := rfl
  have hBridge13 : (q11EdgeS003G017082F04U / q11EdgeS003G017082Y) = q11EdgeS003G017082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G017082F04LogK : Int := 6
def q11EdgeS003G017082F04LogDown : Rat := ((811128291565 : Rat) / 1099511627776)
def q11EdgeS003G017082F04LogUp : Rat := ((405564145783 : Rat) / 549755813888)
def q11EdgeS003G017082F04LogY : Rat := ((-288383336211 : Rat) / 1910639919341)
theorem q11EdgeS003G017082F04LogK_exact : logRed q11EdgeS003G017082F04LogArgument = q11EdgeS003G017082F04LogK := by
  have hBridge1 : q11EdgeS003G017082F04LogArgument = N3.frac (1219349378038533869140043295640003619370833881) (25826078343134631049929012346377372025000000) := rfl
  have hInt2 : (25826078343134631049929012346377372025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7638804300745300540604568138671872114508521 : Int) * 1219349378038533869140043295640003619370833881 + (-360657593821165933315141124939588192826026010 : Int) * 25826078343134631049929012346377372025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G017082F04LogArgument.num = (1219349378038533869140043295640003619370833881 : Int) ∧ q11EdgeS003G017082F04LogArgument.den = (25826078343134631049929012346377372025000000 : Nat) := N3.canonical hInt2 (7638804300745300540604568138671872114508521) (-360657593821165933315141124939588192826026010) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1219349378038533869140043295640003619370833881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1219349378038533869140043295640003619370833881 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1219349378038533869140043295640003619370833881 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25826078343134631049929012346377372025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25826078343134631049929012346377372025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25826078343134631049929012346377372025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (826434506980308193597728395084075904800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1219349378038533869140043295640003619370833881 : Int) * 1 * (826434506980308193597728395084075904800000000 : Int) = (1219349378038533869140043295640003619370833881 : Int) * 25826078343134631049929012346377372025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G017082F04LogArgument / pow2z (5 : Int)) = N3.frac (1219349378038533869140043295640003619370833881) (826434506980308193597728395084075904800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (826434506980308193597728395084075904800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 826434506980308193597728395084075904799999999 rfl
  have hInt41 : (4 : Int) * 826434506980308193597728395084075904800000000 < (1219349378038533869140043295640003619370833881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 352310106194368833029216306583707238912501642 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G017082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G017082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G017082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1219349378038533869140043295640003619370833881 : Int) - (Nat.log2 25826078343134631049929012346377372025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G017082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G017082F04LogDown_exact : rdn (q11EdgeS003G017082F04LogArgument / pow2z q11EdgeS003G017082F04LogK) = q11EdgeS003G017082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G017082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G017082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F04LogArgument = N3.frac (1219349378038533869140043295640003619370833881) (25826078343134631049929012346377372025000000) := rfl
  have hInt10 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1652869013960616387195456790168151809600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1219349378038533869140043295640003619370833881 : Int) * 1 * (1652869013960616387195456790168151809600000000 : Int) = (1219349378038533869140043295640003619370833881 : Int) * 25826078343134631049929012346377372025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F04LogArgument / pow2z q11EdgeS003G017082F04LogK) = N3.frac (1219349378038533869140043295640003619370833881) (1652869013960616387195456790168151809600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1652869013960616387195456790168151809600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (811128291565 : Int) * 1652869013960616387195456790168151809600000000 ≤ (1219349378038533869140043295640003619370833881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200656170482969353384316842545919452801478656 rfl
  have hInt18 : (1219349378038533869140043295640003619370833881 : Int) * 1099511627776 < ((811128291565 : Int)+1) * 1652869013960616387195456790168151809600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1452212843477647033811139947622232356798521343 rfl
  have hBridge19 : (rdn (q11EdgeS003G017082F04LogArgument / pow2z q11EdgeS003G017082F04LogK)) = N3.frac (811128291565) 1099511627776 := root129_rdn_cert (811128291565 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082F04LogDown = N3.frac (811128291565) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (811128291565 : Int) * 1099511627776 = (811128291565 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G017082F04LogArgument / pow2z q11EdgeS003G017082F04LogK)) = q11EdgeS003G017082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082F04LogUp_exact : rup (q11EdgeS003G017082F04LogArgument / pow2z q11EdgeS003G017082F04LogK) = q11EdgeS003G017082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G017082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G017082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F04LogArgument = N3.frac (1219349378038533869140043295640003619370833881) (25826078343134631049929012346377372025000000) := rfl
  have hInt10 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1652869013960616387195456790168151809600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1219349378038533869140043295640003619370833881 : Int) * 1 * (1652869013960616387195456790168151809600000000 : Int) = (1219349378038533869140043295640003619370833881 : Int) * 25826078343134631049929012346377372025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F04LogArgument / pow2z q11EdgeS003G017082F04LogK) = N3.frac (1219349378038533869140043295640003619370833881) (1652869013960616387195456790168151809600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1652869013960616387195456790168151809600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((811128291566 : Int)-1) * 1652869013960616387195456790168151809600000000 < (1219349378038533869140043295640003619370833881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200656170482969353384316842545919452801478655 rfl
  have hInt18 : (1219349378038533869140043295640003619370833881 : Int) * 1099511627776 ≤ (811128291566 : Int) * 1652869013960616387195456790168151809600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1452212843477647033811139947622232356798521344 rfl
  have hBridge19 : (rup (q11EdgeS003G017082F04LogArgument / pow2z q11EdgeS003G017082F04LogK)) = N3.frac (811128291566) 1099511627776 := root129_rup_cert (811128291566 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082F04LogUp = N3.frac (405564145783) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (811128291566 : Int) * 549755813888 = (405564145783 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G017082F04LogArgument / pow2z q11EdgeS003G017082F04LogK)) = q11EdgeS003G017082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082F04LogY_exact : logCoordinate q11EdgeS003G017082F04LogDown = q11EdgeS003G017082F04LogY := by
  have hBridge1 : q11EdgeS003G017082F04LogDown = N3.frac (811128291565) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((811128291565 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-288383336211 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G017082F04LogDown - (1 : Rat)) = N3.frac (-288383336211) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((811128291565 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1910639919341 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G017082F04LogDown + (1 : Rat)) = N3.frac (1910639919341) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-288383336211 : Int) * 1099511627776 * (1910639919341 : Int) = (-288383336211 : Int) * 1099511627776 * (1910639919341 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G017082F04LogDown - (1 : Rat)) / (q11EdgeS003G017082F04LogDown + (1 : Rat))) = N3.frac (-288383336211) (1910639919341) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G017082F04LogDown = ((q11EdgeS003G017082F04LogDown - (1 : Rat)) / (q11EdgeS003G017082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G017082F04LogDown = N3.frac (-288383336211) (1910639919341) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G017082F04LogY = N3.frac (-288383336211) (1910639919341) := rfl
  have hInt23 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-288383336211 : Int) * 1910639919341 = (-288383336211 : Int) * 1910639919341 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G017082F04LogDown = q11EdgeS003G017082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G017082F04LogH0 : Rat := ((251524436260971109401435888880816138246883342074861953758357768281404233990500268467875032877784349348521530606261339596702572 : Rat) / 249602656086692062759782178427068394953378831038840161625781837032954166478993396724582969873321671069315452845615400945029385)
def q11EdgeS003G017082F04LogH1 : Rat := ((69324163840665236161913066600040710131130009297366346956533170461911745581827391731406222190388258241 : Rat) / 205122245716559753179203575034152446676546433791387883028163366250631593784475854055388476100412726755)
def q11EdgeS003G017082F04LogH2 : Rat := ((3808022294212418987888928658212857007279932833024260419737328633236703273312 : Rat) / 18729829039956284394790343265514683339226103943410488471872793757398158065785)
def q11EdgeS003G017082F04LogH3 : Rat := ((149237117951006779572276462390617288754032144294311 : Rat) / 1026138811927999696877947497512800011052209169555997)
def q11EdgeS003G017082F04LogH4 : Rat := ((40904478452610892819145780 : Rat) / 361403945236558915601553819)
def q11EdgeS003G017082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082F04LogP1 : Rat := ((83164948604186663836521 : Rat) / 3650544901379382985874281)
def q11EdgeS003G017082F04LogP2 : Rat := ((6916408676337009325557023689721232738613383441 : Rat) / 13326478076987009050362954513153246896781937266961)
def q11EdgeS003G017082F04LogP3 : Rat := ((575202772093118094921490776336724592531585648513292788094853512448761 : Rat) / 48648906597289050376078813676661515166821049203663606420448814954280930041)
def q11EdgeS003G017082F04LogP4 : Rat := ((47836708978109861422464589646163332250195890439820919973735350491402428779568822161693000481 : Rat) / 177595017936415370717925173189742378074931977308560937686721529221326055224654419095574438182175521)
def q11EdgeS003G017082F04LogP5 : Rat := ((3978337443557941369889222481073264967055539678845736937342982212509902292411457320339746342793771062594375358366601 : Rat) / 648318587238161201973460203706671155723061898802182237989043732553127705140242588895020700969666678102118059339260781675401)
def q11EdgeS003G017082F04LogP6 : Rat := ((330858229023607556653072213444439748360734568553122550147972973505122191641283186549398943824952203331513557686087670495203257998650435121 : Rat) / 2366716113111754089904455409452855723892104310608171597767726193646762553364390476196343164391099683447687571078830712826743119762936187915936261681)
theorem q11EdgeS003G017082F04LogH6_exact : hsum (q11EdgeS003G017082F04LogY ^ 2) 6 0 = q11EdgeS003G017082F04LogH6 := by
  have hBridge1 : q11EdgeS003G017082F04LogY = N3.frac (-288383336211) (1910639919341) := rfl
  have hInt2 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-288383336211 : Int) * (-288383336211 : Int) * (3650544901379382985874281 : Int) = (83164948604186663836521 : Int) * 1910639919341 * 1910639919341 := rfl
  have hBridge6 : (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogY) = N3.frac (83164948604186663836521) (3650544901379382985874281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F04LogY ^ 2) = (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogY) := pow_two q11EdgeS003G017082F04LogY
  have hBridge8 : (q11EdgeS003G017082F04LogY ^ 2) = N3.frac (83164948604186663836521) (3650544901379382985874281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G017082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G017082F04LogH5_exact : hsum (q11EdgeS003G017082F04LogY ^ 2) 5 1 = q11EdgeS003G017082F04LogH5 := by
  have hBridge1 : q11EdgeS003G017082F04LogY = N3.frac (-288383336211) (1910639919341) := rfl
  have hInt2 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-288383336211 : Int) * (-288383336211 : Int) * (3650544901379382985874281 : Int) = (83164948604186663836521 : Int) * 1910639919341 * 1910639919341 := rfl
  have hBridge6 : (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogY) = N3.frac (83164948604186663836521) (3650544901379382985874281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F04LogY ^ 2) = (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogY) := pow_two q11EdgeS003G017082F04LogY
  have hBridge8 : (q11EdgeS003G017082F04LogY ^ 2) = N3.frac (83164948604186663836521) (3650544901379382985874281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83164948604186663836521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3650544901379382985874281 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G017082F04LogY ^ 2) * q11EdgeS003G017082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082F04LogY ^ 2) * q11EdgeS003G017082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082F04LogY ^ 2) * q11EdgeS003G017082F04LogH6)) = q11EdgeS003G017082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F04LogY ^ 2) 5 0 q11EdgeS003G017082F04LogH6 q11EdgeS003G017082F04LogH5 q11EdgeS003G017082F04LogH6_exact hBridge32
theorem q11EdgeS003G017082F04LogH4_exact : hsum (q11EdgeS003G017082F04LogY ^ 2) 4 2 = q11EdgeS003G017082F04LogH4 := by
  have hBridge1 : q11EdgeS003G017082F04LogY = N3.frac (-288383336211) (1910639919341) := rfl
  have hInt2 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-288383336211 : Int) * (-288383336211 : Int) * (3650544901379382985874281 : Int) = (83164948604186663836521 : Int) * 1910639919341 * 1910639919341 := rfl
  have hBridge6 : (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogY) = N3.frac (83164948604186663836521) (3650544901379382985874281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F04LogY ^ 2) = (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogY) := pow_two q11EdgeS003G017082F04LogY
  have hBridge8 : (q11EdgeS003G017082F04LogY ^ 2) = N3.frac (83164948604186663836521) (3650544901379382985874281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F04LogH4 = N3.frac (40904478452610892819145780) (361403945236558915601553819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40155993915173212844617091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83164948604186663836521 : Int) * (1 : Int) * (40155993915173212844617091 : Int) = (83164948604186663836521 : Int) * 3650544901379382985874281 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G017082F04LogY ^ 2) * q11EdgeS003G017082F04LogH5) = N3.frac (83164948604186663836521) (40155993915173212844617091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40155993915173212844617091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (361403945236558915601553819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40155993915173212844617091 + (83164948604186663836521 : Int) * 9) * (361403945236558915601553819 : Int) = (40904478452610892819145780 : Int) * 9 * 40155993915173212844617091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082F04LogY ^ 2) * q11EdgeS003G017082F04LogH5)) = N3.frac (40904478452610892819145780) (361403945236558915601553819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (361403945236558915601553819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (361403945236558915601553819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40904478452610892819145780 : Int) * 361403945236558915601553819 = (40904478452610892819145780 : Int) * 361403945236558915601553819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082F04LogY ^ 2) * q11EdgeS003G017082F04LogH5)) = q11EdgeS003G017082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F04LogY ^ 2) 4 1 q11EdgeS003G017082F04LogH5 q11EdgeS003G017082F04LogH4 q11EdgeS003G017082F04LogH5_exact hBridge32
theorem q11EdgeS003G017082F04LogH3_exact : hsum (q11EdgeS003G017082F04LogY ^ 2) 3 3 = q11EdgeS003G017082F04LogH3 := by
  have hBridge1 : q11EdgeS003G017082F04LogY = N3.frac (-288383336211) (1910639919341) := rfl
  have hInt2 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-288383336211 : Int) * (-288383336211 : Int) * (3650544901379382985874281 : Int) = (83164948604186663836521 : Int) * 1910639919341 * 1910639919341 := rfl
  have hBridge6 : (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogY) = N3.frac (83164948604186663836521) (3650544901379382985874281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F04LogY ^ 2) = (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogY) := pow_two q11EdgeS003G017082F04LogY
  have hBridge8 : (q11EdgeS003G017082F04LogY ^ 2) = N3.frac (83164948604186663836521) (3650544901379382985874281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F04LogH3 = N3.frac (149237117951006779572276462390617288754032144294311) (1026138811927999696877947497512800011052209169555997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F04LogH4 = N3.frac (40904478452610892819145780) (361403945236558915601553819) := rfl
  have hInt19 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (361403945236558915601553819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (146591258846857099553992499644685715864601309936571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83164948604186663836521 : Int) * (40904478452610892819145780 : Int) * (146591258846857099553992499644685715864601309936571 : Int) = (377979872021382859754851820847367555632976336820 : Int) * 3650544901379382985874281 * 361403945236558915601553819 := rfl
  have hBridge23 : ((q11EdgeS003G017082F04LogY ^ 2) * q11EdgeS003G017082F04LogH4) = N3.frac (377979872021382859754851820847367555632976336820) (146591258846857099553992499644685715864601309936571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (146591258846857099553992499644685715864601309936571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1026138811927999696877947497512800011052209169555997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 146591258846857099553992499644685715864601309936571 + (377979872021382859754851820847367555632976336820 : Int) * 7) * (1026138811927999696877947497512800011052209169555997 : Int) = (149237117951006779572276462390617288754032144294311 : Int) * 7 * 146591258846857099553992499644685715864601309936571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082F04LogY ^ 2) * q11EdgeS003G017082F04LogH4)) = N3.frac (149237117951006779572276462390617288754032144294311) (1026138811927999696877947497512800011052209169555997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1026138811927999696877947497512800011052209169555997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1026138811927999696877947497512800011052209169555997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (149237117951006779572276462390617288754032144294311 : Int) * 1026138811927999696877947497512800011052209169555997 = (149237117951006779572276462390617288754032144294311 : Int) * 1026138811927999696877947497512800011052209169555997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082F04LogY ^ 2) * q11EdgeS003G017082F04LogH4)) = q11EdgeS003G017082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F04LogY ^ 2) 3 2 q11EdgeS003G017082F04LogH4 q11EdgeS003G017082F04LogH3 q11EdgeS003G017082F04LogH4_exact hBridge32
theorem q11EdgeS003G017082F04LogH2_exact : hsum (q11EdgeS003G017082F04LogY ^ 2) 2 4 = q11EdgeS003G017082F04LogH2 := by
  have hBridge1 : q11EdgeS003G017082F04LogY = N3.frac (-288383336211) (1910639919341) := rfl
  have hInt2 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-288383336211 : Int) * (-288383336211 : Int) * (3650544901379382985874281 : Int) = (83164948604186663836521 : Int) * 1910639919341 * 1910639919341 := rfl
  have hBridge6 : (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogY) = N3.frac (83164948604186663836521) (3650544901379382985874281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F04LogY ^ 2) = (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogY) := pow_two q11EdgeS003G017082F04LogY
  have hBridge8 : (q11EdgeS003G017082F04LogY ^ 2) = N3.frac (83164948604186663836521) (3650544901379382985874281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F04LogH2 = N3.frac (3808022294212418987888928658212857007279932833024260419737328633236703273312) (18729829039956284394790343265514683339226103943410488471872793757398158065785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F04LogH3 = N3.frac (149237117951006779572276462390617288754032144294311) (1026138811927999696877947497512800011052209169555997) := rfl
  have hInt19 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1026138811927999696877947497512800011052209169555997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3745965807991256878958068653102936667845220788682097694374558751479631613157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83164948604186663836521 : Int) * (149237117951006779572276462390617288754032144294311 : Int) * (3745965807991256878958068653102936667845220788682097694374558751479631613157 : Int) = (12411297244232421786172001021984067886942408868432545072553976351414332031 : Int) * 3650544901379382985874281 * 1026138811927999696877947497512800011052209169555997 := rfl
  have hBridge23 : ((q11EdgeS003G017082F04LogY ^ 2) * q11EdgeS003G017082F04LogH3) = N3.frac (12411297244232421786172001021984067886942408868432545072553976351414332031) (3745965807991256878958068653102936667845220788682097694374558751479631613157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3745965807991256878958068653102936667845220788682097694374558751479631613157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18729829039956284394790343265514683339226103943410488471872793757398158065785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3745965807991256878958068653102936667845220788682097694374558751479631613157 + (12411297244232421786172001021984067886942408868432545072553976351414332031 : Int) * 5) * (18729829039956284394790343265514683339226103943410488471872793757398158065785 : Int) = (3808022294212418987888928658212857007279932833024260419737328633236703273312 : Int) * 5 * 3745965807991256878958068653102936667845220788682097694374558751479631613157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082F04LogY ^ 2) * q11EdgeS003G017082F04LogH3)) = N3.frac (3808022294212418987888928658212857007279932833024260419737328633236703273312) (18729829039956284394790343265514683339226103943410488471872793757398158065785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18729829039956284394790343265514683339226103943410488471872793757398158065785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18729829039956284394790343265514683339226103943410488471872793757398158065785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3808022294212418987888928658212857007279932833024260419737328633236703273312 : Int) * 18729829039956284394790343265514683339226103943410488471872793757398158065785 = (3808022294212418987888928658212857007279932833024260419737328633236703273312 : Int) * 18729829039956284394790343265514683339226103943410488471872793757398158065785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082F04LogY ^ 2) * q11EdgeS003G017082F04LogH3)) = q11EdgeS003G017082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F04LogY ^ 2) 2 3 q11EdgeS003G017082F04LogH3 q11EdgeS003G017082F04LogH2 q11EdgeS003G017082F04LogH3_exact hBridge32
theorem q11EdgeS003G017082F04LogH1_exact : hsum (q11EdgeS003G017082F04LogY ^ 2) 1 5 = q11EdgeS003G017082F04LogH1 := by
  have hBridge1 : q11EdgeS003G017082F04LogY = N3.frac (-288383336211) (1910639919341) := rfl
  have hInt2 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-288383336211 : Int) * (-288383336211 : Int) * (3650544901379382985874281 : Int) = (83164948604186663836521 : Int) * 1910639919341 * 1910639919341 := rfl
  have hBridge6 : (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogY) = N3.frac (83164948604186663836521) (3650544901379382985874281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F04LogY ^ 2) = (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogY) := pow_two q11EdgeS003G017082F04LogY
  have hBridge8 : (q11EdgeS003G017082F04LogY ^ 2) = N3.frac (83164948604186663836521) (3650544901379382985874281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F04LogH1 = N3.frac (69324163840665236161913066600040710131130009297366346956533170461911745581827391731406222190388258241) (205122245716559753179203575034152446676546433791387883028163366250631593784475854055388476100412726755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F04LogH2 = N3.frac (3808022294212418987888928658212857007279932833024260419737328633236703273312) (18729829039956284394790343265514683339226103943410488471872793757398158065785) := rfl
  have hInt19 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18729829039956284394790343265514683339226103943410488471872793757398158065785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68374081905519917726401191678050815558848811263795961009387788750210531261491951351796158700137575585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83164948604186663836521 : Int) * (3808022294212418987888928658212857007279932833024260419737328633236703273312 : Int) * (68374081905519917726401191678050815558848811263795961009387788750210531261491951351796158700137575585 : Int) = (316693978381772811837291640663298190760399344523461982381793903900404773445146793203354496750227552 : Int) * 3650544901379382985874281 * 18729829039956284394790343265514683339226103943410488471872793757398158065785 := rfl
  have hBridge23 : ((q11EdgeS003G017082F04LogY ^ 2) * q11EdgeS003G017082F04LogH2) = N3.frac (316693978381772811837291640663298190760399344523461982381793903900404773445146793203354496750227552) (68374081905519917726401191678050815558848811263795961009387788750210531261491951351796158700137575585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68374081905519917726401191678050815558848811263795961009387788750210531261491951351796158700137575585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (205122245716559753179203575034152446676546433791387883028163366250631593784475854055388476100412726755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 68374081905519917726401191678050815558848811263795961009387788750210531261491951351796158700137575585 + (316693978381772811837291640663298190760399344523461982381793903900404773445146793203354496750227552 : Int) * 3) * (205122245716559753179203575034152446676546433791387883028163366250631593784475854055388476100412726755 : Int) = (69324163840665236161913066600040710131130009297366346956533170461911745581827391731406222190388258241 : Int) * 3 * 68374081905519917726401191678050815558848811263795961009387788750210531261491951351796158700137575585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082F04LogY ^ 2) * q11EdgeS003G017082F04LogH2)) = N3.frac (69324163840665236161913066600040710131130009297366346956533170461911745581827391731406222190388258241) (205122245716559753179203575034152446676546433791387883028163366250631593784475854055388476100412726755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (205122245716559753179203575034152446676546433791387883028163366250631593784475854055388476100412726755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (205122245716559753179203575034152446676546433791387883028163366250631593784475854055388476100412726755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69324163840665236161913066600040710131130009297366346956533170461911745581827391731406222190388258241 : Int) * 205122245716559753179203575034152446676546433791387883028163366250631593784475854055388476100412726755 = (69324163840665236161913066600040710131130009297366346956533170461911745581827391731406222190388258241 : Int) * 205122245716559753179203575034152446676546433791387883028163366250631593784475854055388476100412726755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082F04LogY ^ 2) * q11EdgeS003G017082F04LogH2)) = q11EdgeS003G017082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F04LogY ^ 2) 1 4 q11EdgeS003G017082F04LogH2 q11EdgeS003G017082F04LogH1 q11EdgeS003G017082F04LogH2_exact hBridge32
theorem q11EdgeS003G017082F04LogH0_exact : hsum (q11EdgeS003G017082F04LogY ^ 2) 0 6 = q11EdgeS003G017082F04LogH0 := by
  have hBridge1 : q11EdgeS003G017082F04LogY = N3.frac (-288383336211) (1910639919341) := rfl
  have hInt2 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-288383336211 : Int) * (-288383336211 : Int) * (3650544901379382985874281 : Int) = (83164948604186663836521 : Int) * 1910639919341 * 1910639919341 := rfl
  have hBridge6 : (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogY) = N3.frac (83164948604186663836521) (3650544901379382985874281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F04LogY ^ 2) = (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogY) := pow_two q11EdgeS003G017082F04LogY
  have hBridge8 : (q11EdgeS003G017082F04LogY ^ 2) = N3.frac (83164948604186663836521) (3650544901379382985874281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F04LogH0 = N3.frac (251524436260971109401435888880816138246883342074861953758357768281404233990500268467875032877784349348521530606261339596702572) (249602656086692062759782178427068394953378831038840161625781837032954166478993396724582969873321671069315452845615400945029385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F04LogH1 = N3.frac (69324163840665236161913066600040710131130009297366346956533170461911745581827391731406222190388258241) (205122245716559753179203575034152446676546433791387883028163366250631593784475854055388476100412726755) := rfl
  have hInt19 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (205122245716559753179203575034152446676546433791387883028163366250631593784475854055388476100412726755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (249602656086692062759782178427068394953378831038840161625781837032954166478993396724582969873321671069315452845615400945029385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83164948604186663836521 : Int) * (69324163840665236161913066600040710131130009297366346956533170461911745581827391731406222190388258241 : Int) * (249602656086692062759782178427068394953378831038840161625781837032954166478993396724582969873321671069315452845615400945029385 : Int) = (1921780174279046641653710453747743293504511036021792132575931248450067511506871743292063004462678279206077760645938651673187 : Int) * 3650544901379382985874281 * 205122245716559753179203575034152446676546433791387883028163366250631593784475854055388476100412726755 := rfl
  have hBridge23 : ((q11EdgeS003G017082F04LogY ^ 2) * q11EdgeS003G017082F04LogH1) = N3.frac (1921780174279046641653710453747743293504511036021792132575931248450067511506871743292063004462678279206077760645938651673187) (249602656086692062759782178427068394953378831038840161625781837032954166478993396724582969873321671069315452845615400945029385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (249602656086692062759782178427068394953378831038840161625781837032954166478993396724582969873321671069315452845615400945029385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (249602656086692062759782178427068394953378831038840161625781837032954166478993396724582969873321671069315452845615400945029385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 249602656086692062759782178427068394953378831038840161625781837032954166478993396724582969873321671069315452845615400945029385 + (1921780174279046641653710453747743293504511036021792132575931248450067511506871743292063004462678279206077760645938651673187 : Int) * 1) * (249602656086692062759782178427068394953378831038840161625781837032954166478993396724582969873321671069315452845615400945029385 : Int) = (251524436260971109401435888880816138246883342074861953758357768281404233990500268467875032877784349348521530606261339596702572 : Int) * 1 * 249602656086692062759782178427068394953378831038840161625781837032954166478993396724582969873321671069315452845615400945029385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082F04LogY ^ 2) * q11EdgeS003G017082F04LogH1)) = N3.frac (251524436260971109401435888880816138246883342074861953758357768281404233990500268467875032877784349348521530606261339596702572) (249602656086692062759782178427068394953378831038840161625781837032954166478993396724582969873321671069315452845615400945029385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (249602656086692062759782178427068394953378831038840161625781837032954166478993396724582969873321671069315452845615400945029385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (249602656086692062759782178427068394953378831038840161625781837032954166478993396724582969873321671069315452845615400945029385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (251524436260971109401435888880816138246883342074861953758357768281404233990500268467875032877784349348521530606261339596702572 : Int) * 249602656086692062759782178427068394953378831038840161625781837032954166478993396724582969873321671069315452845615400945029385 = (251524436260971109401435888880816138246883342074861953758357768281404233990500268467875032877784349348521530606261339596702572 : Int) * 249602656086692062759782178427068394953378831038840161625781837032954166478993396724582969873321671069315452845615400945029385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082F04LogY ^ 2) * q11EdgeS003G017082F04LogH1)) = q11EdgeS003G017082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F04LogY ^ 2) 0 5 q11EdgeS003G017082F04LogH1 q11EdgeS003G017082F04LogH0 q11EdgeS003G017082F04LogH1_exact hBridge32
theorem q11EdgeS003G017082F04LogP0_exact : (q11EdgeS003G017082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G017082F04LogP0 := by
  have hBridge1 : q11EdgeS003G017082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G017082F04LogP1_exact : (q11EdgeS003G017082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G017082F04LogP1 := by
  have hBridge1 : q11EdgeS003G017082F04LogP1 = N3.frac (83164948604186663836521) (3650544901379382985874281) := rfl
  have hBridge2 : q11EdgeS003G017082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082F04LogY = N3.frac (-288383336211) (1910639919341) := rfl
  have hInt4 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-288383336211 : Int) * (-288383336211 : Int) * (3650544901379382985874281 : Int) = (83164948604186663836521 : Int) * 1910639919341 * 1910639919341 := rfl
  have hBridge8 : (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogY) = N3.frac (83164948604186663836521) (3650544901379382985874281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F04LogY ^ 2) = (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogY) := pow_two q11EdgeS003G017082F04LogY
  have hBridge10 : (q11EdgeS003G017082F04LogY ^ 2) = N3.frac (83164948604186663836521) (3650544901379382985874281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (83164948604186663836521 : Int) * (3650544901379382985874281 : Int) = (83164948604186663836521 : Int) * 1 * 3650544901379382985874281 := rfl
  have hBridge15 : (q11EdgeS003G017082F04LogP0 * (q11EdgeS003G017082F04LogY ^ 2)) = N3.frac (83164948604186663836521) (3650544901379382985874281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83164948604186663836521 : Int) * 3650544901379382985874281 = (83164948604186663836521 : Int) * 3650544901379382985874281 := rfl
  have hBridge19 : (q11EdgeS003G017082F04LogP0 * (q11EdgeS003G017082F04LogY ^ 2)) = q11EdgeS003G017082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F04LogY ^ 2) 0 q11EdgeS003G017082F04LogP0 q11EdgeS003G017082F04LogP1 q11EdgeS003G017082F04LogP0_exact hBridge19
theorem q11EdgeS003G017082F04LogP2_exact : (q11EdgeS003G017082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G017082F04LogP2 := by
  have hBridge1 : q11EdgeS003G017082F04LogP2 = N3.frac (6916408676337009325557023689721232738613383441) (13326478076987009050362954513153246896781937266961) := rfl
  have hBridge2 : q11EdgeS003G017082F04LogP1 = N3.frac (83164948604186663836521) (3650544901379382985874281) := rfl
  have hBridge3 : q11EdgeS003G017082F04LogY = N3.frac (-288383336211) (1910639919341) := rfl
  have hInt4 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-288383336211 : Int) * (-288383336211 : Int) * (3650544901379382985874281 : Int) = (83164948604186663836521 : Int) * 1910639919341 * 1910639919341 := rfl
  have hBridge8 : (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogY) = N3.frac (83164948604186663836521) (3650544901379382985874281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F04LogY ^ 2) = (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogY) := pow_two q11EdgeS003G017082F04LogY
  have hBridge10 : (q11EdgeS003G017082F04LogY ^ 2) = N3.frac (83164948604186663836521) (3650544901379382985874281) := hBridge9.trans hBridge8
  have hInt11 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13326478076987009050362954513153246896781937266961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83164948604186663836521 : Int) * (83164948604186663836521 : Int) * (13326478076987009050362954513153246896781937266961 : Int) = (6916408676337009325557023689721232738613383441 : Int) * 3650544901379382985874281 * 3650544901379382985874281 := rfl
  have hBridge15 : (q11EdgeS003G017082F04LogP1 * (q11EdgeS003G017082F04LogY ^ 2)) = N3.frac (6916408676337009325557023689721232738613383441) (13326478076987009050362954513153246896781937266961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13326478076987009050362954513153246896781937266961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13326478076987009050362954513153246896781937266961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6916408676337009325557023689721232738613383441 : Int) * 13326478076987009050362954513153246896781937266961 = (6916408676337009325557023689721232738613383441 : Int) * 13326478076987009050362954513153246896781937266961 := rfl
  have hBridge19 : (q11EdgeS003G017082F04LogP1 * (q11EdgeS003G017082F04LogY ^ 2)) = q11EdgeS003G017082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F04LogY ^ 2) 1 q11EdgeS003G017082F04LogP1 q11EdgeS003G017082F04LogP2 q11EdgeS003G017082F04LogP1_exact hBridge19
theorem q11EdgeS003G017082F04LogP3_exact : (q11EdgeS003G017082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G017082F04LogP3 := by
  have hBridge1 : q11EdgeS003G017082F04LogP3 = N3.frac (575202772093118094921490776336724592531585648513292788094853512448761) (48648906597289050376078813676661515166821049203663606420448814954280930041) := rfl
  have hBridge2 : q11EdgeS003G017082F04LogP2 = N3.frac (6916408676337009325557023689721232738613383441) (13326478076987009050362954513153246896781937266961) := rfl
  have hBridge3 : q11EdgeS003G017082F04LogY = N3.frac (-288383336211) (1910639919341) := rfl
  have hInt4 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-288383336211 : Int) * (-288383336211 : Int) * (3650544901379382985874281 : Int) = (83164948604186663836521 : Int) * 1910639919341 * 1910639919341 := rfl
  have hBridge8 : (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogY) = N3.frac (83164948604186663836521) (3650544901379382985874281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F04LogY ^ 2) = (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogY) := pow_two q11EdgeS003G017082F04LogY
  have hBridge10 : (q11EdgeS003G017082F04LogY ^ 2) = N3.frac (83164948604186663836521) (3650544901379382985874281) := hBridge9.trans hBridge8
  have hInt11 : (13326478076987009050362954513153246896781937266961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (48648906597289050376078813676661515166821049203663606420448814954280930041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6916408676337009325557023689721232738613383441 : Int) * (83164948604186663836521 : Int) * (48648906597289050376078813676661515166821049203663606420448814954280930041 : Int) = (575202772093118094921490776336724592531585648513292788094853512448761 : Int) * 13326478076987009050362954513153246896781937266961 * 3650544901379382985874281 := rfl
  have hBridge15 : (q11EdgeS003G017082F04LogP2 * (q11EdgeS003G017082F04LogY ^ 2)) = N3.frac (575202772093118094921490776336724592531585648513292788094853512448761) (48648906597289050376078813676661515166821049203663606420448814954280930041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48648906597289050376078813676661515166821049203663606420448814954280930041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (48648906597289050376078813676661515166821049203663606420448814954280930041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (575202772093118094921490776336724592531585648513292788094853512448761 : Int) * 48648906597289050376078813676661515166821049203663606420448814954280930041 = (575202772093118094921490776336724592531585648513292788094853512448761 : Int) * 48648906597289050376078813676661515166821049203663606420448814954280930041 := rfl
  have hBridge19 : (q11EdgeS003G017082F04LogP2 * (q11EdgeS003G017082F04LogY ^ 2)) = q11EdgeS003G017082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F04LogY ^ 2) 2 q11EdgeS003G017082F04LogP2 q11EdgeS003G017082F04LogP3 q11EdgeS003G017082F04LogP2_exact hBridge19
theorem q11EdgeS003G017082F04LogP4_exact : (q11EdgeS003G017082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G017082F04LogP4 := by
  have hBridge1 : q11EdgeS003G017082F04LogP4 = N3.frac (47836708978109861422464589646163332250195890439820919973735350491402428779568822161693000481) (177595017936415370717925173189742378074931977308560937686721529221326055224654419095574438182175521) := rfl
  have hBridge2 : q11EdgeS003G017082F04LogP3 = N3.frac (575202772093118094921490776336724592531585648513292788094853512448761) (48648906597289050376078813676661515166821049203663606420448814954280930041) := rfl
  have hBridge3 : q11EdgeS003G017082F04LogY = N3.frac (-288383336211) (1910639919341) := rfl
  have hInt4 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-288383336211 : Int) * (-288383336211 : Int) * (3650544901379382985874281 : Int) = (83164948604186663836521 : Int) * 1910639919341 * 1910639919341 := rfl
  have hBridge8 : (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogY) = N3.frac (83164948604186663836521) (3650544901379382985874281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F04LogY ^ 2) = (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogY) := pow_two q11EdgeS003G017082F04LogY
  have hBridge10 : (q11EdgeS003G017082F04LogY ^ 2) = N3.frac (83164948604186663836521) (3650544901379382985874281) := hBridge9.trans hBridge8
  have hInt11 : (48648906597289050376078813676661515166821049203663606420448814954280930041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (177595017936415370717925173189742378074931977308560937686721529221326055224654419095574438182175521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (575202772093118094921490776336724592531585648513292788094853512448761 : Int) * (83164948604186663836521 : Int) * (177595017936415370717925173189742378074931977308560937686721529221326055224654419095574438182175521 : Int) = (47836708978109861422464589646163332250195890439820919973735350491402428779568822161693000481 : Int) * 48648906597289050376078813676661515166821049203663606420448814954280930041 * 3650544901379382985874281 := rfl
  have hBridge15 : (q11EdgeS003G017082F04LogP3 * (q11EdgeS003G017082F04LogY ^ 2)) = N3.frac (47836708978109861422464589646163332250195890439820919973735350491402428779568822161693000481) (177595017936415370717925173189742378074931977308560937686721529221326055224654419095574438182175521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (177595017936415370717925173189742378074931977308560937686721529221326055224654419095574438182175521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (177595017936415370717925173189742378074931977308560937686721529221326055224654419095574438182175521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47836708978109861422464589646163332250195890439820919973735350491402428779568822161693000481 : Int) * 177595017936415370717925173189742378074931977308560937686721529221326055224654419095574438182175521 = (47836708978109861422464589646163332250195890439820919973735350491402428779568822161693000481 : Int) * 177595017936415370717925173189742378074931977308560937686721529221326055224654419095574438182175521 := rfl
  have hBridge19 : (q11EdgeS003G017082F04LogP3 * (q11EdgeS003G017082F04LogY ^ 2)) = q11EdgeS003G017082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F04LogY ^ 2) 3 q11EdgeS003G017082F04LogP3 q11EdgeS003G017082F04LogP4 q11EdgeS003G017082F04LogP3_exact hBridge19
theorem q11EdgeS003G017082F04LogP5_exact : (q11EdgeS003G017082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G017082F04LogP5 := by
  have hBridge1 : q11EdgeS003G017082F04LogP5 = N3.frac (3978337443557941369889222481073264967055539678845736937342982212509902292411457320339746342793771062594375358366601) (648318587238161201973460203706671155723061898802182237989043732553127705140242588895020700969666678102118059339260781675401) := rfl
  have hBridge2 : q11EdgeS003G017082F04LogP4 = N3.frac (47836708978109861422464589646163332250195890439820919973735350491402428779568822161693000481) (177595017936415370717925173189742378074931977308560937686721529221326055224654419095574438182175521) := rfl
  have hBridge3 : q11EdgeS003G017082F04LogY = N3.frac (-288383336211) (1910639919341) := rfl
  have hInt4 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-288383336211 : Int) * (-288383336211 : Int) * (3650544901379382985874281 : Int) = (83164948604186663836521 : Int) * 1910639919341 * 1910639919341 := rfl
  have hBridge8 : (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogY) = N3.frac (83164948604186663836521) (3650544901379382985874281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F04LogY ^ 2) = (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogY) := pow_two q11EdgeS003G017082F04LogY
  have hBridge10 : (q11EdgeS003G017082F04LogY ^ 2) = N3.frac (83164948604186663836521) (3650544901379382985874281) := hBridge9.trans hBridge8
  have hInt11 : (177595017936415370717925173189742378074931977308560937686721529221326055224654419095574438182175521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (648318587238161201973460203706671155723061898802182237989043732553127705140242588895020700969666678102118059339260781675401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47836708978109861422464589646163332250195890439820919973735350491402428779568822161693000481 : Int) * (83164948604186663836521 : Int) * (648318587238161201973460203706671155723061898802182237989043732553127705140242588895020700969666678102118059339260781675401 : Int) = (3978337443557941369889222481073264967055539678845736937342982212509902292411457320339746342793771062594375358366601 : Int) * 177595017936415370717925173189742378074931977308560937686721529221326055224654419095574438182175521 * 3650544901379382985874281 := rfl
  have hBridge15 : (q11EdgeS003G017082F04LogP4 * (q11EdgeS003G017082F04LogY ^ 2)) = N3.frac (3978337443557941369889222481073264967055539678845736937342982212509902292411457320339746342793771062594375358366601) (648318587238161201973460203706671155723061898802182237989043732553127705140242588895020700969666678102118059339260781675401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (648318587238161201973460203706671155723061898802182237989043732553127705140242588895020700969666678102118059339260781675401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (648318587238161201973460203706671155723061898802182237989043732553127705140242588895020700969666678102118059339260781675401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3978337443557941369889222481073264967055539678845736937342982212509902292411457320339746342793771062594375358366601 : Int) * 648318587238161201973460203706671155723061898802182237989043732553127705140242588895020700969666678102118059339260781675401 = (3978337443557941369889222481073264967055539678845736937342982212509902292411457320339746342793771062594375358366601 : Int) * 648318587238161201973460203706671155723061898802182237989043732553127705140242588895020700969666678102118059339260781675401 := rfl
  have hBridge19 : (q11EdgeS003G017082F04LogP4 * (q11EdgeS003G017082F04LogY ^ 2)) = q11EdgeS003G017082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F04LogY ^ 2) 4 q11EdgeS003G017082F04LogP4 q11EdgeS003G017082F04LogP5 q11EdgeS003G017082F04LogP4_exact hBridge19
theorem q11EdgeS003G017082F04LogP6_exact : (q11EdgeS003G017082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G017082F04LogP6 := by
  have hBridge1 : q11EdgeS003G017082F04LogP6 = N3.frac (330858229023607556653072213444439748360734568553122550147972973505122191641283186549398943824952203331513557686087670495203257998650435121) (2366716113111754089904455409452855723892104310608171597767726193646762553364390476196343164391099683447687571078830712826743119762936187915936261681) := rfl
  have hBridge2 : q11EdgeS003G017082F04LogP5 = N3.frac (3978337443557941369889222481073264967055539678845736937342982212509902292411457320339746342793771062594375358366601) (648318587238161201973460203706671155723061898802182237989043732553127705140242588895020700969666678102118059339260781675401) := rfl
  have hBridge3 : q11EdgeS003G017082F04LogY = N3.frac (-288383336211) (1910639919341) := rfl
  have hInt4 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-288383336211 : Int) * (-288383336211 : Int) * (3650544901379382985874281 : Int) = (83164948604186663836521 : Int) * 1910639919341 * 1910639919341 := rfl
  have hBridge8 : (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogY) = N3.frac (83164948604186663836521) (3650544901379382985874281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F04LogY ^ 2) = (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogY) := pow_two q11EdgeS003G017082F04LogY
  have hBridge10 : (q11EdgeS003G017082F04LogY ^ 2) = N3.frac (83164948604186663836521) (3650544901379382985874281) := hBridge9.trans hBridge8
  have hInt11 : (648318587238161201973460203706671155723061898802182237989043732553127705140242588895020700969666678102118059339260781675401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2366716113111754089904455409452855723892104310608171597767726193646762553364390476196343164391099683447687571078830712826743119762936187915936261681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3978337443557941369889222481073264967055539678845736937342982212509902292411457320339746342793771062594375358366601 : Int) * (83164948604186663836521 : Int) * (2366716113111754089904455409452855723892104310608171597767726193646762553364390476196343164391099683447687571078830712826743119762936187915936261681 : Int) = (330858229023607556653072213444439748360734568553122550147972973505122191641283186549398943824952203331513557686087670495203257998650435121 : Int) * 648318587238161201973460203706671155723061898802182237989043732553127705140242588895020700969666678102118059339260781675401 * 3650544901379382985874281 := rfl
  have hBridge15 : (q11EdgeS003G017082F04LogP5 * (q11EdgeS003G017082F04LogY ^ 2)) = N3.frac (330858229023607556653072213444439748360734568553122550147972973505122191641283186549398943824952203331513557686087670495203257998650435121) (2366716113111754089904455409452855723892104310608171597767726193646762553364390476196343164391099683447687571078830712826743119762936187915936261681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2366716113111754089904455409452855723892104310608171597767726193646762553364390476196343164391099683447687571078830712826743119762936187915936261681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2366716113111754089904455409452855723892104310608171597767726193646762553364390476196343164391099683447687571078830712826743119762936187915936261681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (330858229023607556653072213444439748360734568553122550147972973505122191641283186549398943824952203331513557686087670495203257998650435121 : Int) * 2366716113111754089904455409452855723892104310608171597767726193646762553364390476196343164391099683447687571078830712826743119762936187915936261681 = (330858229023607556653072213444439748360734568553122550147972973505122191641283186549398943824952203331513557686087670495203257998650435121 : Int) * 2366716113111754089904455409452855723892104310608171597767726193646762553364390476196343164391099683447687571078830712826743119762936187915936261681 := rfl
  have hBridge19 : (q11EdgeS003G017082F04LogP5 * (q11EdgeS003G017082F04LogY ^ 2)) = q11EdgeS003G017082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F04LogY ^ 2) 5 q11EdgeS003G017082F04LogP5 q11EdgeS003G017082F04LogP6 q11EdgeS003G017082F04LogP5_exact hBridge19
def q11EdgeS003G017082F04LogPositive : QI := ⟨((4238274199191 : Rat) / 1099511627776), ((4238274199289 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G017082F04LogPositive_exact : logPos q11EdgeS003G017082F04LogArgument q11EdgeS003G017082F04LogK = q11EdgeS003G017082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G017082F04LogArgument q11EdgeS003G017082F04LogK q11EdgeS003G017082F04LogDown q11EdgeS003G017082F04LogUp q11EdgeS003G017082F04LogY q11EdgeS003G017082F04LogH0 q11EdgeS003G017082F04LogP6 q11EdgeS003G017082F04LogPositive
    q11EdgeS003G017082F04LogDown_exact q11EdgeS003G017082F04LogUp_exact q11EdgeS003G017082F04LogY_exact q11EdgeS003G017082F04LogH0_exact q11EdgeS003G017082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F04LogDown = N3.frac (811128291565) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G017082F04LogUp = N3.frac (405564145783) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G017082F04LogY = N3.frac (-288383336211) (1910639919341) := rfl
  have hBridge7 : q11EdgeS003G017082F04LogH0 = N3.frac (251524436260971109401435888880816138246883342074861953758357768281404233990500268467875032877784349348521530606261339596702572) (249602656086692062759782178427068394953378831038840161625781837032954166478993396724582969873321671069315452845615400945029385) := rfl
  have hBridge8 : q11EdgeS003G017082F04LogP6 = N3.frac (330858229023607556653072213444439748360734568553122550147972973505122191641283186549398943824952203331513557686087670495203257998650435121) (2366716113111754089904455409452855723892104310608171597767726193646762553364390476196343164391099683447687571078830712826743119762936187915936261681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (811128291565 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 811128291564 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G017082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1910639919341 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1910639919340 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-288383336211 : Int) * 1 < (0 : Int) * 1910639919341 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288383336210 rfl
  have hBridge16 : q11EdgeS003G017082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G017082F04LogY) = N3.frac (288383336211) (1910639919341) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-288383336211) (1910639919341))
  have hInt18 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (249602656086692062759782178427068394953378831038840161625781837032954166478993396724582969873321671069315452845615400945029385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (476900798692776685494855131248623228384814061191466433646875212534706355400373829488728819150625550599624210045031498587118319331274835285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-288383336211 : Int) * (251524436260971109401435888880816138246883342074861953758357768281404233990500268467875032877784349348521530606261339596702572 : Int) * (476900798692776685494855131248623228384814061191466433646875212534706355400373829488728819150625550599624210045031498587118319331274835285 : Int) = (-72535456067529871179871948909278036904125614960470237142108823341519828870081353101656967459126762890928563376597790558647124968044434692 : Int) * 1910639919341 * 249602656086692062759782178427068394953378831038840161625781837032954166478993396724582969873321671069315452845615400945029385 := rfl
  have hBridge22 : (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogH0) = N3.frac (-72535456067529871179871948909278036904125614960470237142108823341519828870081353101656967459126762890928563376597790558647124968044434692) (476900798692776685494855131248623228384814061191466433646875212534706355400373829488728819150625550599624210045031498587118319331274835285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (476900798692776685494855131248623228384814061191466433646875212534706355400373829488728819150625550599624210045031498587118319331274835285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (476900798692776685494855131248623228384814061191466433646875212534706355400373829488728819150625550599624210045031498587118319331274835285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-72535456067529871179871948909278036904125614960470237142108823341519828870081353101656967459126762890928563376597790558647124968044434692 : Int) * (476900798692776685494855131248623228384814061191466433646875212534706355400373829488728819150625550599624210045031498587118319331274835285 : Int) = (-145070912135059742359743897818556073808251229920940474284217646683039657740162706203313934918253525781857126753195581117294249936088869384 : Int) * 1 * 476900798692776685494855131248623228384814061191466433646875212534706355400373829488728819150625550599624210045031498587118319331274835285 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogH0)) = N3.frac (-145070912135059742359743897818556073808251229920940474284217646683039657740162706203313934918253525781857126753195581117294249936088869384) (476900798692776685494855131248623228384814061191466433646875212534706355400373829488728819150625550599624210045031498587118319331274835285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2366716113111754089904455409452855723892104310608171597767726193646762553364390476196343164391099683447687571078830712826743119762936187915936261681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4521942283458886866854075545913535389239320346607155392214415470282223351605918227621409684091367402560780413599025317507882008451583101121034477906682909072221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (288383336211 : Int) * (330858229023607556653072213444439748360734568553122550147972973505122191641283186549398943824952203331513557686087670495203257998650435121 : Int) * (4521942283458886866854075545913535389239320346607155392214415470282223351605918227621409684091367402560780413599025317507882008451583101121034477906682909072221 : Int) = (95413999898691056266403154015809822320045953193985168193208597818469048122725343094136748577039493584357108597691763877639986014207383415760785466531 : Int) * 1910639919341 * 2366716113111754089904455409452855723892104310608171597767726193646762553364390476196343164391099683447687571078830712826743119762936187915936261681 := rfl
  have hBridge32 : ((-q11EdgeS003G017082F04LogY) * q11EdgeS003G017082F04LogP6) = N3.frac (95413999898691056266403154015809822320045953193985168193208597818469048122725343094136748577039493584357108597691763877639986014207383415760785466531) (4521942283458886866854075545913535389239320346607155392214415470282223351605918227621409684091367402560780413599025317507882008451583101121034477906682909072221) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1910639919341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-288383336211 : Int) * (-288383336211 : Int) * (3650544901379382985874281 : Int) = (83164948604186663836521 : Int) * 1910639919341 * 1910639919341 := rfl
  have hBridge37 : (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogY) = N3.frac (83164948604186663836521) (3650544901379382985874281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G017082F04LogY ^ 2) = (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogY) := pow_two q11EdgeS003G017082F04LogY
  have hBridge39 : (q11EdgeS003G017082F04LogY ^ 2) = N3.frac (83164948604186663836521) (3650544901379382985874281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3650544901379382985874281 - (83164948604186663836521 : Int) * 1) * (3650544901379382985874281 : Int) = (3567379952775196322037760 : Int) * 1 * 3650544901379382985874281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G017082F04LogY ^ 2)) = N3.frac (3567379952775196322037760) (3650544901379382985874281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4521942283458886866854075545913535389239320346607155392214415470282223351605918227621409684091367402560780413599025317507882008451583101121034477906682909072221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3650544901379382985874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4418925581088548312132119644369529682733892849625351851600309549979623481939374557676007120590158686572788251126398930565994545674043119763341677771524050780160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3567379952775196322037760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (95413999898691056266403154015809822320045953193985168193208597818469048122725343094136748577039493584357108597691763877639986014207383415760785466531 : Int) * 3650544901379382985874281 * (4418925581088548312132119644369529682733892849625351851600309549979623481939374557676007120590158686572788251126398930565994545674043119763341677771524050780160 : Int) = (95413999898691056266403154015809822320045953193985168193208597818469048122725343094136748577039493584357108597691763877639986014207383415760785466531 : Int) * 4521942283458886866854075545913535389239320346607155392214415470282223351605918227621409684091367402560780413599025317507882008451583101121034477906682909072221 * (3567379952775196322037760 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G017082F04LogY) * q11EdgeS003G017082F04LogP6) / ((1 : Rat) - (q11EdgeS003G017082F04LogY ^ 2))) = N3.frac (95413999898691056266403154015809822320045953193985168193208597818469048122725343094136748577039493584357108597691763877639986014207383415760785466531) (4418925581088548312132119644369529682733892849625351851600309549979623481939374557676007120590158686572788251126398930565994545674043119763341677771524050780160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4418925581088548312132119644369529682733892849625351851600309549979623481939374557676007120590158686572788251126398930565994545674043119763341677771524050780160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2209462790544274156066059822184764841366946424812675925800154774989811740969687278838003560295079343286394125563199465282997272837021559881670838885762025390080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (95413999898691056266403154015809822320045953193985168193208597818469048122725343094136748577039493584357108597691763877639986014207383415760785466531 : Int) * (2209462790544274156066059822184764841366946424812675925800154774989811740969687278838003560295079343286394125563199465282997272837021559881670838885762025390080 : Int) = (95413999898691056266403154015809822320045953193985168193208597818469048122725343094136748577039493584357108597691763877639986014207383415760785466531 : Int) * 1 * 4418925581088548312132119644369529682733892849625351851600309549979623481939374557676007120590158686572788251126398930565994545674043119763341677771524050780160 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G017082F04LogY) * q11EdgeS003G017082F04LogP6) / ((1 : Rat) - (q11EdgeS003G017082F04LogY ^ 2)))) = N3.frac (95413999898691056266403154015809822320045953193985168193208597818469048122725343094136748577039493584357108597691763877639986014207383415760785466531) (2209462790544274156066059822184764841366946424812675925800154774989811740969687278838003560295079343286394125563199465282997272837021559881670838885762025390080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G017082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G017082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G017082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G017082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((405564145783 : Int) * 1099511627776 - (811128291565 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G017082F04LogUp - q11EdgeS003G017082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (811128291565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (811128291565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (811128291565 : Int) = (1 : Int) * 1099511627776 * (811128291565 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G017082F04LogUp - q11EdgeS003G017082F04LogDown) / q11EdgeS003G017082F04LogDown) = N3.frac (1) (811128291565) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (476900798692776685494855131248623228384814061191466433646875212534706355400373829488728819150625550599624210045031498587118319331274835285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2209462790544274156066059822184764841366946424812675925800154774989811740969687278838003560295079343286394125563199465282997272837021559881670838885762025390080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (170128634871909110017086606308226892785254874710576046286611917674215504054665920470526274142721109433052347668366358826790790008450660110888654594203675955036160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-145070912135059742359743897818556073808251229920940474284217646683039657740162706203313934918253525781857126753195581117294249936088869384 : Int) * 2209462790544274156066059822184764841366946424812675925800154774989811740969687278838003560295079343286394125563199465282997272837021559881670838885762025390080 - (95413999898691056266403154015809822320045953193985168193208597818469048122725343094136748577039493584357108597691763877639986014207383415760785466531 : Int) * 476900798692776685494855131248623228384814061191466433646875212534706355400373829488728819150625550599624210045031498587118319331274835285) * (170128634871909110017086606308226892785254874710576046286611917674215504054665920470526274142721109433052347668366358826790790008450660110888654594203675955036160 : Int) = (-51752306375489285866018902342714482620595371433428654093994713517834140842857913118133122057873977347804728739976881375513586722764332144696173228733772616516871 : Int) * 476900798692776685494855131248623228384814061191466433646875212534706355400373829488728819150625550599624210045031498587118319331274835285 * 2209462790544274156066059822184764841366946424812675925800154774989811740969687278838003560295079343286394125563199465282997272837021559881670838885762025390080 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082F04LogY) * q11EdgeS003G017082F04LogP6) / ((1 : Rat) - (q11EdgeS003G017082F04LogY ^ 2))))) = N3.frac (-51752306375489285866018902342714482620595371433428654093994713517834140842857913118133122057873977347804728739976881375513586722764332144696173228733772616516871) (170128634871909110017086606308226892785254874710576046286611917674215504054665920470526274142721109433052347668366358826790790008450660110888654594203675955036160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G017082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (170128634871909110017086606308226892785254874710576046286611917674215504054665920470526274142721109433052347668366358826790790008450660110888654594203675955036160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (16224730956259642602642689352820100096250045271928410175954047934934187322107879683544757284423933928780779616200099833182410240979257594193330249233596416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-51752306375489285866018902342714482620595371433428654093994713517834140842857913118133122057873977347804728739976881375513586722764332144696173228733772616516871 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 170128634871909110017086606308226892785254874710576046286611917674215504054665920470526274142721109433052347668366358826790790008450660110888654594203675955036160) * (16224730956259642602642689352820100096250045271928410175954047934934187322107879683544757284423933928780779616200099833182410240979257594193330249233596416000000000000000000000 : Int) = (62541274565541063847175490584116318716226065617331134451944242170849439228429180822671451539262203469676008317111731067844890243558910687232612385795673823566737275728412012457 : Int) * 170128634871909110017086606308226892785254874710576046286611917674215504054665920470526274142721109433052347668366358826790790008450660110888654594203675955036160 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082F04LogY) * q11EdgeS003G017082F04LogP6) / ((1 : Rat) - (q11EdgeS003G017082F04LogY ^ 2))))) + ((q11EdgeS003G017082F04LogK : Rat) * L2.lo)) = N3.frac (62541274565541063847175490584116318716226065617331134451944242170849439228429180822671451539262203469676008317111731067844890243558910687232612385795673823566737275728412012457) (16224730956259642602642689352820100096250045271928410175954047934934187322107879683544757284423933928780779616200099833182410240979257594193330249233596416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (476900798692776685494855131248623228384814061191466433646875212534706355400373829488728819150625550599624210045031498587118319331274835285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2209462790544274156066059822184764841366946424812675925800154774989811740969687278838003560295079343286394125563199465282997272837021559881670838885762025390080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (170128634871909110017086606308226892785254874710576046286611917674215504054665920470526274142721109433052347668366358826790790008450660110888654594203675955036160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-145070912135059742359743897818556073808251229920940474284217646683039657740162706203313934918253525781857126753195581117294249936088869384 : Int) * 2209462790544274156066059822184764841366946424812675925800154774989811740969687278838003560295079343286394125563199465282997272837021559881670838885762025390080 + (95413999898691056266403154015809822320045953193985168193208597818469048122725343094136748577039493584357108597691763877639986014207383415760785466531 : Int) * 476900798692776685494855131248623228384814061191466433646875212534706355400373829488728819150625550599624210045031498587118319331274835285) * (170128634871909110017086606308226892785254874710576046286611917674215504054665920470526274142721109433052347668366358826790790008450660110888654594203675955036160 : Int) = (-51752306360795529881620479677688396902160658796141577302120997616080016778813679707233419221376918066940646727985886651469055085607774298508236182706611654671097 : Int) * 476900798692776685494855131248623228384814061191466433646875212534706355400373829488728819150625550599624210045031498587118319331274835285 * 2209462790544274156066059822184764841366946424812675925800154774989811740969687278838003560295079343286394125563199465282997272837021559881670838885762025390080 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082F04LogY) * q11EdgeS003G017082F04LogP6) / ((1 : Rat) - (q11EdgeS003G017082F04LogY ^ 2))))) = N3.frac (-51752306360795529881620479677688396902160658796141577302120997616080016778813679707233419221376918066940646727985886651469055085607774298508236182706611654671097) (170128634871909110017086606308226892785254874710576046286611917674215504054665920470526274142721109433052347668366358826790790008450660110888654594203675955036160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (170128634871909110017086606308226892785254874710576046286611917674215504054665920470526274142721109433052347668366358826790790008450660110888654594203675955036160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (811128291565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (170128634871909110017086606308226892785254874710576046286611917674215504054665920470526274142721109433052347668366358826790790008450660110888654594203675955036160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-51752306360795529881620479677688396902160658796141577302120997616080016778813679707233419221376918066940646727985886651469055085607774298508236182706611654671097 : Int) * 811128291565 + (1 : Int) * 170128634871909110017086606308226892785254874710576046286611917674215504054665920470526274142721109433052347668366358826790790008450660110888654594203675955036160) * (170128634871909110017086606308226892785254874710576046286611917674215504054665920470526274142721109433052347668366358826790790008450660110888654594203675955036160 : Int) = (-51752306360585786692237131923127712832787666856461452855825108604696200274449687329745244262392892909424908079638507024252850800298688255535020437934837002320633 : Int) * 170128634871909110017086606308226892785254874710576046286611917674215504054665920470526274142721109433052347668366358826790790008450660110888654594203675955036160 * 811128291565 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082F04LogY) * q11EdgeS003G017082F04LogP6) / ((1 : Rat) - (q11EdgeS003G017082F04LogY ^ 2))))) + ((q11EdgeS003G017082F04LogUp - q11EdgeS003G017082F04LogDown) / q11EdgeS003G017082F04LogDown)) = N3.frac (-51752306360585786692237131923127712832787666856461452855825108604696200274449687329745244262392892909424908079638507024252850800298688255535020437934837002320633) (170128634871909110017086606308226892785254874710576046286611917674215504054665920470526274142721109433052347668366358826790790008450660110888654594203675955036160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G017082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (170128634871909110017086606308226892785254874710576046286611917674215504054665920470526274142721109433052347668366358826790790008450660110888654594203675955036160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (16224730956259642602642689352820100096250045271928410175954047934934187322107879683544757284423933928780779616200099833182410240979257594193330249233596416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-51752306360585786692237131923127712832787666856461452855825108604696200274449687329745244262392892909424908079638507024252850800298688255535020437934837002320633 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 170128634871909110017086606308226892785254874710576046286611917674215504054665920470526274142721109433052347668366358826790790008450660110888654594203675955036160) * (16224730956259642602642689352820100096250045271928410175954047934934187322107879683544757284423933928780779616200099833182410240979257594193330249233596416000000000000000000000 : Int) = (62541274566962372285934583127605605563141332056274669550485610098534356377603670539624077845777809392489707877772541634542873986127483880031407850392387802797767732992856559703 : Int) * 170128634871909110017086606308226892785254874710576046286611917674215504054665920470526274142721109433052347668366358826790790008450660110888654594203675955036160 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082F04LogY) * q11EdgeS003G017082F04LogP6) / ((1 : Rat) - (q11EdgeS003G017082F04LogY ^ 2))))) + ((q11EdgeS003G017082F04LogUp - q11EdgeS003G017082F04LogDown) / q11EdgeS003G017082F04LogDown)) + ((q11EdgeS003G017082F04LogK : Rat) * L2.hi)) = N3.frac (62541274566962372285934583127605605563141332056274669550485610098534356377603670539624077845777809392489707877772541634542873986127483880031407850392387802797767732992856559703) (16224730956259642602642689352820100096250045271928410175954047934934187322107879683544757284423933928780779616200099833182410240979257594193330249233596416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (16224730956259642602642689352820100096250045271928410175954047934934187322107879683544757284423933928780779616200099833182410240979257594193330249233596416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4238274199191 : Int) * 16224730956259642602642689352820100096250045271928410175954047934934187322107879683544757284423933928780779616200099833182410240979257594193330249233596416000000000000000000000 ≤ (62541274565541063847175490584116318716226065617331134451944242170849439228429180822671451539262203469676008317111731067844890243558910687232612385795673823566737275728412012457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13037908391357314938902849279913383532063487288509441413390776771799565987095806930573721258729805238499370375853510865918677397090451355142935173329432749482027908188059205632 rfl
  have hInt115 : (62541274565541063847175490584116318716226065617331134451944242170849439228429180822671451539262203469676008317111731067844890243558910687232612385795673823566737275728412012457 : Int) * 1099511627776 < ((4238274199191 : Int)+1) * 16224730956259642602642689352820100096250045271928410175954047934934187322107879683544757284423933928780779616200099833182410240979257594193330249233596416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3186822564902327663739840072906716564186557983418968762563271163134621335012072752971036025694128690281409240346588967263732843888806239050395075904163666517972091811940794367 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082F04LogY) * q11EdgeS003G017082F04LogP6) / ((1 : Rat) - (q11EdgeS003G017082F04LogY ^ 2))))) + ((q11EdgeS003G017082F04LogK : Rat) * L2.lo))) = N3.frac (4238274199191) 1099511627776 := root129_rdn_cert (4238274199191 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (16224730956259642602642689352820100096250045271928410175954047934934187322107879683544757284423933928780779616200099833182410240979257594193330249233596416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4238274199289 : Int)-1) * 16224730956259642602642689352820100096250045271928410175954047934934187322107879683544757284423933928780779616200099833182410240979257594193330249233596416000000000000000000000 < (62541274566962372285934583127605605563141332056274669550485610098534356377603670539624077845777809392489707877772541634542873986127483880031407850392387802797767732992856559703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1984160705947034495091833925554800823358289860461667788411237015723999083387130181944847609445632081547628006124949215981338538103547249209067682675135234145056139124857110527 rfl
  have hInt119 : (62541274566962372285934583127605605563141332056274669550485610098534356377603670539624077845777809392489707877772541634542873986127483880031407850392387802797767732992856559703 : Int) * 1099511627776 ≤ (4238274199289 : Int) * 16224730956259642602642689352820100096250045271928410175954047934934187322107879683544757284423933928780779616200099833182410240979257594193330249233596416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14240570250312608107550855427265299272891755411466742387542810919210188238720749501599909674978301847233151610075150617201071702875710344984262566558461181854943860875142889472 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082F04LogY) * q11EdgeS003G017082F04LogP6) / ((1 : Rat) - (q11EdgeS003G017082F04LogY ^ 2))))) + ((q11EdgeS003G017082F04LogUp - q11EdgeS003G017082F04LogDown) / q11EdgeS003G017082F04LogDown)) + ((q11EdgeS003G017082F04LogK : Rat) * L2.hi))) = N3.frac (4238274199289) 1099511627776 := root129_rup_cert (4238274199289 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G017082F04LogPositive.lo = N3.frac (4238274199191) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G017082F04LogPositive.hi = N3.frac (4238274199289) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4238274199191 : Int) * 1099511627776 = (4238274199191 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082F04LogY) * q11EdgeS003G017082F04LogP6) / ((1 : Rat) - (q11EdgeS003G017082F04LogY ^ 2))))) + ((q11EdgeS003G017082F04LogK : Rat) * L2.lo))) = q11EdgeS003G017082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4238274199289 : Int) * 1099511627776 = (4238274199289 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G017082F04LogY * q11EdgeS003G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082F04LogY) * q11EdgeS003G017082F04LogP6) / ((1 : Rat) - (q11EdgeS003G017082F04LogY ^ 2))))) + ((q11EdgeS003G017082F04LogUp - q11EdgeS003G017082F04LogDown) / q11EdgeS003G017082F04LogDown)) + ((q11EdgeS003G017082F04LogK : Rat) * L2.hi))) = q11EdgeS003G017082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G017082F04LogValue : QI := ⟨((4238274199191 : Rat) / 1099511627776), ((4238274199289 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G017082F04LogValue_exact : logI q11EdgeS003G017082F04LogArgument = q11EdgeS003G017082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G017082F04LogArgument q11EdgeS003G017082F04LogK q11EdgeS003G017082F04LogPositive q11EdgeS003G017082F04LogValue q11EdgeS003G017082F04LogK_exact q11EdgeS003G017082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F04LogArgument = N3.frac (1219349378038533869140043295640003619370833881) (25826078343134631049929012346377372025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25826078343134631049929012346377372025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25826078343134631049929012346377372024999999 rfl
  have hInt7 : (0 : Int) * 25826078343134631049929012346377372025000000 < (1219349378038533869140043295640003619370833881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1219349378038533869140043295640003619370833880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G017082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082F04LogPositive.lo = N3.frac (4238274199191) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G017082F04LogPositive.hi = N3.frac (4238274199289) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G017082F04LogValue.lo = N3.frac (4238274199191) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G017082F04LogValue.hi = N3.frac (4238274199289) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4238274199191 : Int) * 1099511627776 = (4238274199191 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G017082F04LogPositive.lo = q11EdgeS003G017082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4238274199289 : Int) * 1099511627776 = (4238274199289 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G017082F04LogPositive.hi = q11EdgeS003G017082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G017082F04AtanMagnitude : Rat := ((34888407282036020779109 : Rat) / 1465747372950000000000)
def q11EdgeS003G017082F04AtanReduced : Rat := ((1465747372950000000000 : Rat) / 34888407282036020779109)
def q11EdgeS003G017082F04AtanRatio : Rat := ((1465747372950000000000 : Rat) / 34888407282036020779109)
def q11EdgeS003G017082F04AtanDown : Rat := ((46193174337 : Rat) / 1099511627776)
def q11EdgeS003G017082F04AtanUp : Rat := ((23096587169 : Rat) / 549755813888)
def q11EdgeS003G017082F04AtanIndex : Nat := 0
theorem q11EdgeS003G017082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G017082F04AtanArgument = q11EdgeS003G017082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G017082F04AtanArgument = N3.frac (34888407282036020779109) (1465747372950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1465747372950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465747372949999999999 rfl
  have hInt5 : (0 : Int) * 1465747372950000000000 ≤ (34888407282036020779109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34888407282036020779109 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G017082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G017082F04AtanMagnitude = N3.frac (34888407282036020779109) (1465747372950000000000) := rfl
  have hInt8 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34888407282036020779109 : Int) * 1465747372950000000000 = (34888407282036020779109 : Int) * 1465747372950000000000 := rfl
  have hBridge11 : q11EdgeS003G017082F04AtanArgument = q11EdgeS003G017082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G017082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G017082F04AtanMagnitude = q11EdgeS003G017082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G017082F04AtanMagnitude = N3.frac (34888407282036020779109) (1465747372950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1465747372950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465747372949999999999 rfl
  have hInt5 : (1 : Int) * 1465747372950000000000 < (34888407282036020779109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33422659909086020779108 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G017082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34888407282036020779109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34888407282036020779109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1465747372950000000000 * (34888407282036020779109 : Int) = (1465747372950000000000 : Int) * 1 * (34888407282036020779109 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G017082F04AtanMagnitude) = N3.frac (1465747372950000000000) (34888407282036020779109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G017082F04AtanReduced = N3.frac (1465747372950000000000) (34888407282036020779109) := rfl
  have hInt14 : (34888407282036020779109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34888407282036020779109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1465747372950000000000 : Int) * 34888407282036020779109 = (1465747372950000000000 : Int) * 34888407282036020779109 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G017082F04AtanMagnitude) = q11EdgeS003G017082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G017082F04AtanIndex_exact : atIdx q11EdgeS003G017082F04AtanReduced = q11EdgeS003G017082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G017082F04AtanReduced = N3.frac (1465747372950000000000) (34888407282036020779109) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34888407282036020779109 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34888407282036020779108 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1465747372950000000000 : Int) * 8 < (1 : Int) * 34888407282036020779109 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23162428298436020779108 rfl
  have hBridge13 : q11EdgeS003G017082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G017082F04AtanIndex]
theorem q11EdgeS003G017082F04AtanRatio_exact : (q11EdgeS003G017082F04AtanReduced - (q11EdgeS003G017082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G017082F04AtanReduced * ((q11EdgeS003G017082F04AtanIndex : Rat) / 4)) = q11EdgeS003G017082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G017082F04AtanReduced = N3.frac (1465747372950000000000) (34888407282036020779109) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G017082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G017082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G017082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G017082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34888407282036020779109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34888407282036020779109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1465747372950000000000 : Int) * 1 - (0 : Int) * 34888407282036020779109) * (34888407282036020779109 : Int) = (1465747372950000000000 : Int) * 34888407282036020779109 * 1 := rfl
  have hBridge16 : (q11EdgeS003G017082F04AtanReduced - ((q11EdgeS003G017082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1465747372950000000000) (34888407282036020779109) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34888407282036020779109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1465747372950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34888407282036020779109 * 1 := rfl
  have hBridge22 : (q11EdgeS003G017082F04AtanReduced * ((q11EdgeS003G017082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G017082F04AtanReduced * ((q11EdgeS003G017082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34888407282036020779109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34888407282036020779109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1465747372950000000000 : Int) * 1 * (34888407282036020779109 : Int) = (1465747372950000000000 : Int) * 34888407282036020779109 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G017082F04AtanReduced - ((q11EdgeS003G017082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082F04AtanReduced * ((q11EdgeS003G017082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1465747372950000000000) (34888407282036020779109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G017082F04AtanRatio = N3.frac (1465747372950000000000) (34888407282036020779109) := rfl
  have hInt35 : (34888407282036020779109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34888407282036020779109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1465747372950000000000 : Int) * 34888407282036020779109 = (1465747372950000000000 : Int) * 34888407282036020779109 := rfl
  have hBridge38 : ((q11EdgeS003G017082F04AtanReduced - ((q11EdgeS003G017082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082F04AtanReduced * ((q11EdgeS003G017082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G017082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G017082F04AtanDown_exact : rdn q11EdgeS003G017082F04AtanRatio = q11EdgeS003G017082F04AtanDown := by
  have hBridge1 : q11EdgeS003G017082F04AtanRatio = N3.frac (1465747372950000000000) (34888407282036020779109) := rfl
  have hInt2 : 0 < (34888407282036020779109 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (46193174337 : Int) * 34888407282036020779109 ≤ (1465747372950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21300014896063395474267 rfl
  have hInt4 : (1465747372950000000000 : Int) * 1099511627776 < ((46193174337 : Int)+1) * 34888407282036020779109 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13588392385972625304841 rfl
  have hBridge5 : (rdn q11EdgeS003G017082F04AtanRatio) = N3.frac (46193174337) 1099511627776 := root129_rdn_cert (46193174337 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082F04AtanDown = N3.frac (46193174337) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46193174337 : Int) * 1099511627776 = (46193174337 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G017082F04AtanRatio) = q11EdgeS003G017082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G017082F04AtanUp_exact : rup q11EdgeS003G017082F04AtanRatio = q11EdgeS003G017082F04AtanUp := by
  have hBridge1 : q11EdgeS003G017082F04AtanRatio = N3.frac (1465747372950000000000) (34888407282036020779109) := rfl
  have hInt2 : 0 < (34888407282036020779109 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((46193174338 : Int)-1) * 34888407282036020779109 < (1465747372950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21300014896063395474266 rfl
  have hInt4 : (1465747372950000000000 : Int) * 1099511627776 ≤ (46193174338 : Int) * 34888407282036020779109 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13588392385972625304842 rfl
  have hBridge5 : (rup q11EdgeS003G017082F04AtanRatio) = N3.frac (46193174338) 1099511627776 := root129_rup_cert (46193174338 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082F04AtanUp = N3.frac (23096587169) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46193174338 : Int) * 549755813888 = (23096587169 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G017082F04AtanRatio) = q11EdgeS003G017082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G017082F04AtanH0 : Rat := ((993581905455535537377832705406900499141161785997497967088672079864639509081778322077014506473594926196077363026752603416157 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G017082F04AtanH1 : Rat := ((821485208786598109701875558093921120207092115878587753532193885935248531915257656543156372724025961 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G017082F04AtanH2 : Rat := ((135875937991716902189878984531008208555219950054539101063724397916843998557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G017082F04AtanH3 : Rat := ((16054479824166267230754520705554214187376268077831 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G017082F04AtanH4 : Rat := ((13278979731562964643261815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G017082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082F04AtanP1 : Rat := ((2133809355328475389569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G017082F04AtanP2 : Rat := ((4553142364887323743407099317542506314005761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G017082F04AtanP3 : Rat := ((9715537774338990136665169710591785926662109142903839585385307009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G017082F04AtanP4 : Rat := ((20731105394931731150167202627730535567669088280951032737261024775066591353749941189121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G017082F04AtanP5 : Rat := ((44236226638005955435367884768942743536083284271161296286043274742108550913623898032886153048062359579678849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G017082F04AtanP6 : Rat := ((94391674244607818031682671739506558566970261272198944138484572609139535893491074843977251799817839390380636235372764021184526081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G017082F04AtanH6_exact : hsum (-q11EdgeS003G017082F04AtanDown ^ 2) 6 0 = q11EdgeS003G017082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G017082F04AtanDown = N3.frac (46193174337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46193174337 : Int) * (46193174337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2133809355328475389569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanDown) = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F04AtanDown ^ 2) = (q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanDown) := pow_two q11EdgeS003G017082F04AtanDown
  have hBridge8 : (q11EdgeS003G017082F04AtanDown ^ 2) = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F04AtanDown ^ 2)) = N3.frac (-2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G017082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G017082F04AtanH5_exact : hsum (-q11EdgeS003G017082F04AtanDown ^ 2) 5 1 = q11EdgeS003G017082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G017082F04AtanDown = N3.frac (46193174337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46193174337 : Int) * (46193174337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2133809355328475389569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanDown) = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F04AtanDown ^ 2) = (q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanDown) := pow_two q11EdgeS003G017082F04AtanDown
  have hBridge8 : (q11EdgeS003G017082F04AtanDown ^ 2) = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F04AtanDown ^ 2)) = N3.frac (-2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2133809355328475389569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F04AtanDown ^ 2)) * q11EdgeS003G017082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082F04AtanDown ^ 2)) * q11EdgeS003G017082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082F04AtanDown ^ 2)) * q11EdgeS003G017082F04AtanH6)) = q11EdgeS003G017082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F04AtanDown ^ 2) 5 0 q11EdgeS003G017082F04AtanH6 q11EdgeS003G017082F04AtanH5 q11EdgeS003G017082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_894cf866999a934c : q11EdgeS003G017082F04AtanH4 = N3.frac (13278979731562964643261815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G017082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F04AtanH4_exact : hsum (-q11EdgeS003G017082F04AtanDown ^ 2) 4 2 = q11EdgeS003G017082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G017082F04AtanDown = N3.frac (46193174337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46193174337 : Int) * (46193174337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2133809355328475389569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanDown) = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F04AtanDown ^ 2) = (q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanDown) := pow_two q11EdgeS003G017082F04AtanDown
  have hBridge8 : (q11EdgeS003G017082F04AtanDown ^ 2) = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F04AtanDown ^ 2)) = N3.frac (-2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F04AtanH4 = N3.frac (13278979731562964643261815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_894cf866999a934c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2133809355328475389569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2133809355328475389569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F04AtanDown ^ 2)) * q11EdgeS003G017082F04AtanH5) = N3.frac (-2133809355328475389569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2133809355328475389569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13278979731562964643261815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082F04AtanDown ^ 2)) * q11EdgeS003G017082F04AtanH5)) = N3.frac (13278979731562964643261815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13278979731562964643261815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13278979731562964643261815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082F04AtanDown ^ 2)) * q11EdgeS003G017082F04AtanH5)) = q11EdgeS003G017082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F04AtanDown ^ 2) 4 1 q11EdgeS003G017082F04AtanH5 q11EdgeS003G017082F04AtanH4 q11EdgeS003G017082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_00b4c47bfbc17671 : q11EdgeS003G017082F04AtanH3 = N3.frac (16054479824166267230754520705554214187376268077831) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G017082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F04AtanH3_exact : hsum (-q11EdgeS003G017082F04AtanDown ^ 2) 3 3 = q11EdgeS003G017082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G017082F04AtanDown = N3.frac (46193174337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46193174337 : Int) * (46193174337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2133809355328475389569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanDown) = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F04AtanDown ^ 2) = (q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanDown) := pow_two q11EdgeS003G017082F04AtanDown
  have hBridge8 : (q11EdgeS003G017082F04AtanDown ^ 2) = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F04AtanDown ^ 2)) = N3.frac (-2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F04AtanH3 = N3.frac (16054479824166267230754520705554214187376268077831) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_00b4c47bfbc17671
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F04AtanH4 = N3.frac (13278979731562964643261815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_894cf866999a934c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2133809355328475389569 : Int) * (13278979731562964643261815 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-3148312353380695640858922046414146976998556415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F04AtanDown ^ 2)) * q11EdgeS003G017082F04AtanH4) = N3.frac (-3148312353380695640858922046414146976998556415) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-3148312353380695640858922046414146976998556415 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16054479824166267230754520705554214187376268077831 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082F04AtanDown ^ 2)) * q11EdgeS003G017082F04AtanH4)) = N3.frac (16054479824166267230754520705554214187376268077831) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16054479824166267230754520705554214187376268077831 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16054479824166267230754520705554214187376268077831 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082F04AtanDown ^ 2)) * q11EdgeS003G017082F04AtanH4)) = q11EdgeS003G017082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F04AtanDown ^ 2) 3 2 q11EdgeS003G017082F04AtanH4 q11EdgeS003G017082F04AtanH3 q11EdgeS003G017082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_879c7b9f62aa44a6 : q11EdgeS003G017082F04AtanH2 = N3.frac (135875937991716902189878984531008208555219950054539101063724397916843998557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G017082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F04AtanH2_exact : hsum (-q11EdgeS003G017082F04AtanDown ^ 2) 2 4 = q11EdgeS003G017082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G017082F04AtanDown = N3.frac (46193174337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46193174337 : Int) * (46193174337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2133809355328475389569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanDown) = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F04AtanDown ^ 2) = (q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanDown) := pow_two q11EdgeS003G017082F04AtanDown
  have hBridge8 : (q11EdgeS003G017082F04AtanDown ^ 2) = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F04AtanDown ^ 2)) = N3.frac (-2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F04AtanH2 = N3.frac (135875937991716902189878984531008208555219950054539101063724397916843998557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_879c7b9f62aa44a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F04AtanH3 = N3.frac (16054479824166267230754520705554214187376268077831) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_00b4c47bfbc17671
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2133809355328475389569 : Int) * (16054479824166267230754520705554214187376268077831 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-34257199243738237606984605239303432699262000976711742327855916537544839 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F04AtanDown ^ 2)) * q11EdgeS003G017082F04AtanH3) = N3.frac (-34257199243738237606984605239303432699262000976711742327855916537544839) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-34257199243738237606984605239303432699262000976711742327855916537544839 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135875937991716902189878984531008208555219950054539101063724397916843998557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082F04AtanDown ^ 2)) * q11EdgeS003G017082F04AtanH3)) = N3.frac (135875937991716902189878984531008208555219950054539101063724397916843998557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135875937991716902189878984531008208555219950054539101063724397916843998557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135875937991716902189878984531008208555219950054539101063724397916843998557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082F04AtanDown ^ 2)) * q11EdgeS003G017082F04AtanH3)) = q11EdgeS003G017082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F04AtanDown ^ 2) 2 3 q11EdgeS003G017082F04AtanH3 q11EdgeS003G017082F04AtanH2 q11EdgeS003G017082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1804fec86380ec15 : q11EdgeS003G017082F04AtanH1 = N3.frac (821485208786598109701875558093921120207092115878587753532193885935248531915257656543156372724025961) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G017082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F04AtanH1_exact : hsum (-q11EdgeS003G017082F04AtanDown ^ 2) 1 5 = q11EdgeS003G017082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G017082F04AtanDown = N3.frac (46193174337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46193174337 : Int) * (46193174337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2133809355328475389569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanDown) = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F04AtanDown ^ 2) = (q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanDown) := pow_two q11EdgeS003G017082F04AtanDown
  have hBridge8 : (q11EdgeS003G017082F04AtanDown ^ 2) = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F04AtanDown ^ 2)) = N3.frac (-2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F04AtanH1 = N3.frac (821485208786598109701875558093921120207092115878587753532193885935248531915257656543156372724025961) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1804fec86380ec15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F04AtanH2 = N3.frac (135875937991716902189878984531008208555219950054539101063724397916843998557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_879c7b9f62aa44a6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2133809355328475389569 : Int) * (135875937991716902189878984531008208555219950054539101063724397916843998557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-289933347650757340069266260452147971649708409574520965805711025435354170096318405228010248851933 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F04AtanDown ^ 2)) * q11EdgeS003G017082F04AtanH2) = N3.frac (-289933347650757340069266260452147971649708409574520965805711025435354170096318405228010248851933) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-289933347650757340069266260452147971649708409574520965805711025435354170096318405228010248851933 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821485208786598109701875558093921120207092115878587753532193885935248531915257656543156372724025961 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082F04AtanDown ^ 2)) * q11EdgeS003G017082F04AtanH2)) = N3.frac (821485208786598109701875558093921120207092115878587753532193885935248531915257656543156372724025961) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821485208786598109701875558093921120207092115878587753532193885935248531915257656543156372724025961 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821485208786598109701875558093921120207092115878587753532193885935248531915257656543156372724025961 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082F04AtanDown ^ 2)) * q11EdgeS003G017082F04AtanH2)) = q11EdgeS003G017082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F04AtanDown ^ 2) 1 4 q11EdgeS003G017082F04AtanH2 q11EdgeS003G017082F04AtanH1 q11EdgeS003G017082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_29d2c50e228a7828 : q11EdgeS003G017082F04AtanH0 = N3.frac (993581905455535537377832705406900499141161785997497967088672079864639509081778322077014506473594926196077363026752603416157) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G017082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F04AtanH0_exact : hsum (-q11EdgeS003G017082F04AtanDown ^ 2) 0 6 = q11EdgeS003G017082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G017082F04AtanDown = N3.frac (46193174337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46193174337 : Int) * (46193174337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2133809355328475389569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanDown) = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F04AtanDown ^ 2) = (q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanDown) := pow_two q11EdgeS003G017082F04AtanDown
  have hBridge8 : (q11EdgeS003G017082F04AtanDown ^ 2) = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F04AtanDown ^ 2)) = N3.frac (-2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F04AtanH0 = N3.frac (993581905455535537377832705406900499141161785997497967088672079864639509081778322077014506473594926196077363026752603416157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_29d2c50e228a7828
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F04AtanH1 = N3.frac (821485208786598109701875558093921120207092115878587753532193885935248531915257656543156372724025961) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1804fec86380ec15
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2133809355328475389569 : Int) * (821485208786598109701875558093921120207092115878587753532193885935248531915257656543156372724025961 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-584297607924269639696175814259072475774944241753085351131772403509825394705537855398954539258138906745358182755181533603 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F04AtanDown ^ 2)) * q11EdgeS003G017082F04AtanH1) = N3.frac (-584297607924269639696175814259072475774944241753085351131772403509825394705537855398954539258138906745358182755181533603) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-584297607924269639696175814259072475774944241753085351131772403509825394705537855398954539258138906745358182755181533603 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993581905455535537377832705406900499141161785997497967088672079864639509081778322077014506473594926196077363026752603416157 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082F04AtanDown ^ 2)) * q11EdgeS003G017082F04AtanH1)) = N3.frac (993581905455535537377832705406900499141161785997497967088672079864639509081778322077014506473594926196077363026752603416157) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993581905455535537377832705406900499141161785997497967088672079864639509081778322077014506473594926196077363026752603416157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993581905455535537377832705406900499141161785997497967088672079864639509081778322077014506473594926196077363026752603416157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082F04AtanDown ^ 2)) * q11EdgeS003G017082F04AtanH1)) = q11EdgeS003G017082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F04AtanDown ^ 2) 0 5 q11EdgeS003G017082F04AtanH1 q11EdgeS003G017082F04AtanH0 q11EdgeS003G017082F04AtanH1_exact hBridge33
theorem q11EdgeS003G017082F04AtanP0_exact : (q11EdgeS003G017082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G017082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G017082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9edf3ee24e0e1e84 : q11EdgeS003G017082F04AtanP1 = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G017082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F04AtanP1_exact : (q11EdgeS003G017082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G017082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G017082F04AtanP1 = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9edf3ee24e0e1e84
  have hBridge2 : q11EdgeS003G017082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082F04AtanDown = N3.frac (46193174337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46193174337 : Int) * (46193174337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2133809355328475389569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanDown) = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F04AtanDown ^ 2) = (q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanDown) := pow_two q11EdgeS003G017082F04AtanDown
  have hBridge10 : (q11EdgeS003G017082F04AtanDown ^ 2) = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2133809355328475389569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2133809355328475389569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F04AtanP0 * (q11EdgeS003G017082F04AtanDown ^ 2)) = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2133809355328475389569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2133809355328475389569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F04AtanP0 * (q11EdgeS003G017082F04AtanDown ^ 2)) = q11EdgeS003G017082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F04AtanDown ^ 2) 0 q11EdgeS003G017082F04AtanP0 q11EdgeS003G017082F04AtanP1 q11EdgeS003G017082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_aeb332dd5c8e583d : q11EdgeS003G017082F04AtanP2 = N3.frac (4553142364887323743407099317542506314005761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G017082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F04AtanP2_exact : (q11EdgeS003G017082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G017082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G017082F04AtanP2 = N3.frac (4553142364887323743407099317542506314005761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aeb332dd5c8e583d
  have hBridge2 : q11EdgeS003G017082F04AtanP1 = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9edf3ee24e0e1e84
  have hBridge3 : q11EdgeS003G017082F04AtanDown = N3.frac (46193174337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46193174337 : Int) * (46193174337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2133809355328475389569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanDown) = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F04AtanDown ^ 2) = (q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanDown) := pow_two q11EdgeS003G017082F04AtanDown
  have hBridge10 : (q11EdgeS003G017082F04AtanDown ^ 2) = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2133809355328475389569 : Int) * (2133809355328475389569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4553142364887323743407099317542506314005761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F04AtanP1 * (q11EdgeS003G017082F04AtanDown ^ 2)) = N3.frac (4553142364887323743407099317542506314005761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4553142364887323743407099317542506314005761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4553142364887323743407099317542506314005761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F04AtanP1 * (q11EdgeS003G017082F04AtanDown ^ 2)) = q11EdgeS003G017082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F04AtanDown ^ 2) 1 q11EdgeS003G017082F04AtanP1 q11EdgeS003G017082F04AtanP2 q11EdgeS003G017082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0606bc6cc0983966 : q11EdgeS003G017082F04AtanP3 = N3.frac (9715537774338990136665169710591785926662109142903839585385307009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G017082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F04AtanP3_exact : (q11EdgeS003G017082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G017082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G017082F04AtanP3 = N3.frac (9715537774338990136665169710591785926662109142903839585385307009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0606bc6cc0983966
  have hBridge2 : q11EdgeS003G017082F04AtanP2 = N3.frac (4553142364887323743407099317542506314005761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aeb332dd5c8e583d
  have hBridge3 : q11EdgeS003G017082F04AtanDown = N3.frac (46193174337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46193174337 : Int) * (46193174337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2133809355328475389569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanDown) = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F04AtanDown ^ 2) = (q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanDown) := pow_two q11EdgeS003G017082F04AtanDown
  have hBridge10 : (q11EdgeS003G017082F04AtanDown ^ 2) = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4553142364887323743407099317542506314005761 : Int) * (2133809355328475389569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (9715537774338990136665169710591785926662109142903839585385307009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F04AtanP2 * (q11EdgeS003G017082F04AtanDown ^ 2)) = N3.frac (9715537774338990136665169710591785926662109142903839585385307009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9715537774338990136665169710591785926662109142903839585385307009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (9715537774338990136665169710591785926662109142903839585385307009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F04AtanP2 * (q11EdgeS003G017082F04AtanDown ^ 2)) = q11EdgeS003G017082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F04AtanDown ^ 2) 2 q11EdgeS003G017082F04AtanP2 q11EdgeS003G017082F04AtanP3 q11EdgeS003G017082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_669d05d6f0b99c17 : q11EdgeS003G017082F04AtanP4 = N3.frac (20731105394931731150167202627730535567669088280951032737261024775066591353749941189121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G017082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F04AtanP4_exact : (q11EdgeS003G017082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G017082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G017082F04AtanP4 = N3.frac (20731105394931731150167202627730535567669088280951032737261024775066591353749941189121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_669d05d6f0b99c17
  have hBridge2 : q11EdgeS003G017082F04AtanP3 = N3.frac (9715537774338990136665169710591785926662109142903839585385307009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0606bc6cc0983966
  have hBridge3 : q11EdgeS003G017082F04AtanDown = N3.frac (46193174337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46193174337 : Int) * (46193174337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2133809355328475389569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanDown) = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F04AtanDown ^ 2) = (q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanDown) := pow_two q11EdgeS003G017082F04AtanDown
  have hBridge10 : (q11EdgeS003G017082F04AtanDown ^ 2) = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9715537774338990136665169710591785926662109142903839585385307009 : Int) * (2133809355328475389569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (20731105394931731150167202627730535567669088280951032737261024775066591353749941189121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F04AtanP3 * (q11EdgeS003G017082F04AtanDown ^ 2)) = N3.frac (20731105394931731150167202627730535567669088280951032737261024775066591353749941189121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20731105394931731150167202627730535567669088280951032737261024775066591353749941189121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (20731105394931731150167202627730535567669088280951032737261024775066591353749941189121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F04AtanP3 * (q11EdgeS003G017082F04AtanDown ^ 2)) = q11EdgeS003G017082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F04AtanDown ^ 2) 3 q11EdgeS003G017082F04AtanP3 q11EdgeS003G017082F04AtanP4 q11EdgeS003G017082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_501d5c97150e60f4 : q11EdgeS003G017082F04AtanP5 = N3.frac (44236226638005955435367884768942743536083284271161296286043274742108550913623898032886153048062359579678849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G017082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F04AtanP5_exact : (q11EdgeS003G017082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G017082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G017082F04AtanP5 = N3.frac (44236226638005955435367884768942743536083284271161296286043274742108550913623898032886153048062359579678849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_501d5c97150e60f4
  have hBridge2 : q11EdgeS003G017082F04AtanP4 = N3.frac (20731105394931731150167202627730535567669088280951032737261024775066591353749941189121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_669d05d6f0b99c17
  have hBridge3 : q11EdgeS003G017082F04AtanDown = N3.frac (46193174337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46193174337 : Int) * (46193174337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2133809355328475389569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanDown) = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F04AtanDown ^ 2) = (q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanDown) := pow_two q11EdgeS003G017082F04AtanDown
  have hBridge10 : (q11EdgeS003G017082F04AtanDown ^ 2) = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20731105394931731150167202627730535567669088280951032737261024775066591353749941189121 : Int) * (2133809355328475389569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (44236226638005955435367884768942743536083284271161296286043274742108550913623898032886153048062359579678849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F04AtanP4 * (q11EdgeS003G017082F04AtanDown ^ 2)) = N3.frac (44236226638005955435367884768942743536083284271161296286043274742108550913623898032886153048062359579678849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44236226638005955435367884768942743536083284271161296286043274742108550913623898032886153048062359579678849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (44236226638005955435367884768942743536083284271161296286043274742108550913623898032886153048062359579678849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F04AtanP4 * (q11EdgeS003G017082F04AtanDown ^ 2)) = q11EdgeS003G017082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F04AtanDown ^ 2) 4 q11EdgeS003G017082F04AtanP4 q11EdgeS003G017082F04AtanP5 q11EdgeS003G017082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b09cb1b5feb3ba6f : q11EdgeS003G017082F04AtanP6 = N3.frac (94391674244607818031682671739506558566970261272198944138484572609139535893491074843977251799817839390380636235372764021184526081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G017082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F04AtanP6_exact : (q11EdgeS003G017082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G017082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G017082F04AtanP6 = N3.frac (94391674244607818031682671739506558566970261272198944138484572609139535893491074843977251799817839390380636235372764021184526081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b09cb1b5feb3ba6f
  have hBridge2 : q11EdgeS003G017082F04AtanP5 = N3.frac (44236226638005955435367884768942743536083284271161296286043274742108550913623898032886153048062359579678849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_501d5c97150e60f4
  have hBridge3 : q11EdgeS003G017082F04AtanDown = N3.frac (46193174337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46193174337 : Int) * (46193174337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2133809355328475389569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanDown) = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F04AtanDown ^ 2) = (q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanDown) := pow_two q11EdgeS003G017082F04AtanDown
  have hBridge10 : (q11EdgeS003G017082F04AtanDown ^ 2) = N3.frac (2133809355328475389569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44236226638005955435367884768942743536083284271161296286043274742108550913623898032886153048062359579678849 : Int) * (2133809355328475389569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (94391674244607818031682671739506558566970261272198944138484572609139535893491074843977251799817839390380636235372764021184526081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F04AtanP5 * (q11EdgeS003G017082F04AtanDown ^ 2)) = N3.frac (94391674244607818031682671739506558566970261272198944138484572609139535893491074843977251799817839390380636235372764021184526081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94391674244607818031682671739506558566970261272198944138484572609139535893491074843977251799817839390380636235372764021184526081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (94391674244607818031682671739506558566970261272198944138484572609139535893491074843977251799817839390380636235372764021184526081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F04AtanP5 * (q11EdgeS003G017082F04AtanDown ^ 2)) = q11EdgeS003G017082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F04AtanDown ^ 2) 5 q11EdgeS003G017082F04AtanP5 q11EdgeS003G017082F04AtanP6 q11EdgeS003G017082F04AtanP5_exact hBridge19
def q11EdgeS003G017082F04AtanSeries : QI := ⟨((721314207856994522528606691781808051922959321108983585724199767824543687282424839082266685307348503148313834119761782850895259662808136988878068377427761168447 : Rat) / (5005 * 2 ^ 520)), ((721314207872618877380331552443583870866705299215481842312235738442260201076333267444626118873273393736590936910788726089097168225756014158499146615280158638017 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G017082F04AtanShifted : QI := ⟨((721314207856994522528606691781808051922959321108983585724199767824543687282424839082266685307348503148313834119761782850895259662808136988878068377427761168447 : Rat) / (5005 * 2 ^ 520)), ((721314207872618877380331552443583870866705299215481842312235738442260201076333267444626118873273393736590936910788726089097168225756014158499146615280158638017 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G017082F04AtanPositive : QI := ⟨((500939200616981443600146763160141045646523415735192832189829658431477695551929002960746724515054724483692631112794133352578757782548769398391511977566528339300866512575249923 : Rat) / (95462799072265625 * 2 ^ 520)), ((500939200617279454520435242800799616374872281470342295637765140071544979615820540672756508119642051714917847602486886064015131086138280915073384671824242648521654181356388861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G017082F04AtanValue : QI := ⟨((1680942800783 : Rat) / 1099511627776), ((1680942800785 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_91f11a45d2e9cf8e : q11EdgeS003G017082F04AtanSeries.lo = N3.frac (721314207856994522528606691781808051922959321108983585724199767824543687282424839082266685307348503148313834119761782850895259662808136988878068377427761168447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_57e3edfbe457184c : q11EdgeS003G017082F04AtanSeries.hi = N3.frac (721314207872618877380331552443583870866705299215481842312235738442260201076333267444626118873273393736590936910788726089097168225756014158499146615280158638017) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F04AtanSeries_exact : atser q11EdgeS003G017082F04AtanRatio = q11EdgeS003G017082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G017082F04AtanRatio q11EdgeS003G017082F04AtanDown q11EdgeS003G017082F04AtanUp q11EdgeS003G017082F04AtanH0 q11EdgeS003G017082F04AtanP6 q11EdgeS003G017082F04AtanSeries
    q11EdgeS003G017082F04AtanDown_exact q11EdgeS003G017082F04AtanUp_exact q11EdgeS003G017082F04AtanH0_exact q11EdgeS003G017082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F04AtanDown = N3.frac (46193174337) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G017082F04AtanUp = N3.frac (23096587169) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G017082F04AtanH0 = N3.frac (993581905455535537377832705406900499141161785997497967088672079864639509081778322077014506473594926196077363026752603416157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_29d2c50e228a7828
  have hBridge7 : q11EdgeS003G017082F04AtanP6 = N3.frac (94391674244607818031682671739506558566970261272198944138484572609139535893491074843977251799817839390380636235372764021184526081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b09cb1b5feb3ba6f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (46193174337 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46193174337 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G017082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (46193174337 : Int) * (993581905455535537377832705406900499141161785997497967088672079864639509081778322077014506473594926196077363026752603416157 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (45896702176796204479793206000081317279640005153304709039530117723011680204672680821690867038012785512894049875834021004571162063562909 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanH0) = N3.frac (45896702176796204479793206000081317279640005153304709039530117723011680204672680821690867038012785512894049875834021004571162063562909) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (46193174337 : Int) * (94391674244607818031682671739506558566970261272198944138484572609139535893491074843977251799817839390380636235372764021184526081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4360251064342481720530689845124969510238958168841125237936342133518917541087302283821356266851132479802518530409553454612137974506356383297 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanP6) = N3.frac (4360251064342481720530689845124969510238958168841125237936342133518917541087302283821356266851132479802518530409553454612137974506356383297) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4360251064342481720530689845124969510238958168841125237936342133518917541087302283821356266851132479802518530409553454612137974506356383297 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4360251064342481720530689845124969510238958168841125237936342133518917541087302283821356266851132479802518530409553454612137974506356383297 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanP6) / (13 : Rat)) = N3.frac (4360251064342481720530689845124969510238958168841125237936342133518917541087302283821356266851132479802518530409553454612137974506356383297) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((45896702176796204479793206000081317279640005153304709039530117723011680204672680821690867038012785512894049875834021004571162063562909 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4360251064342481720530689845124969510238958168841125237936342133518917541087302283821356266851132479802518530409553454612137974506356383297 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (721314207856994522528606691781808051922959321108983585724199767824543687282424839082266685307348503148313834119761782850895259662808136988878068377427761168447 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanH0) - ((q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanP6) / (13 : Rat))) = N3.frac (721314207856994522528606691781808051922959321108983585724199767824543687282424839082266685307348503148313834119761782850895259662808136988878068377427761168447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((45896702176796204479793206000081317279640005153304709039530117723011680204672680821690867038012785512894049875834021004571162063562909 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4360251064342481720530689845124969510238958168841125237936342133518917541087302283821356266851132479802518530409553454612137974506356383297 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (721314207856994525886000011325518976731590501855210108608197557832210120493408281891833191944571261690758159595133792298834528078164297040224308747322176307137 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanH0) + ((q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanP6) / (13 : Rat))) = N3.frac (721314207856994525886000011325518976731590501855210108608197557832210120493408281891833191944571261690758159595133792298834528078164297040224308747322176307137) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23096587169 : Int) * 1099511627776 - (46193174337 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G017082F04AtanUp - q11EdgeS003G017082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((721314207856994525886000011325518976731590501855210108608197557832210120493408281891833191944571261690758159595133792298834528078164297040224308747322176307137 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (721314207872618877380331552443583870866705299215481842312235738442260201076333267444626118873273393736590936910788726089097168225756014158499146615280158638017 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanH0) + ((q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G017082F04AtanUp - q11EdgeS003G017082F04AtanDown)) = N3.frac (721314207872618877380331552443583870866705299215481842312235738442260201076333267444626118873273393736590936910788726089097168225756014158499146615280158638017) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G017082F04AtanSeries.lo = N3.frac (721314207856994522528606691781808051922959321108983585724199767824543687282424839082266685307348503148313834119761782850895259662808136988878068377427761168447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91f11a45d2e9cf8e
  have hBridge52 : q11EdgeS003G017082F04AtanSeries.hi = N3.frac (721314207872618877380331552443583870866705299215481842312235738442260201076333267444626118873273393736590936910788726089097168225756014158499146615280158638017) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57e3edfbe457184c
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (721314207856994522528606691781808051922959321108983585724199767824543687282424839082266685307348503148313834119761782850895259662808136988878068377427761168447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (721314207856994522528606691781808051922959321108983585724199767824543687282424839082266685307348503148313834119761782850895259662808136988878068377427761168447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanH0) - ((q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanP6) / (13 : Rat))) = q11EdgeS003G017082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (721314207872618877380331552443583870866705299215481842312235738442260201076333267444626118873273393736590936910788726089097168225756014158499146615280158638017 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (721314207872618877380331552443583870866705299215481842312235738442260201076333267444626118873273393736590936910788726089097168225756014158499146615280158638017 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanH0) + ((q11EdgeS003G017082F04AtanDown * q11EdgeS003G017082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G017082F04AtanUp - q11EdgeS003G017082F04AtanDown)) = q11EdgeS003G017082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bd506dd2e520997b : q11EdgeS003G017082F04AtanShifted.lo = N3.frac (721314207856994522528606691781808051922959321108983585724199767824543687282424839082266685307348503148313834119761782850895259662808136988878068377427761168447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6cdc758f621a154f : q11EdgeS003G017082F04AtanShifted.hi = N3.frac (721314207872618877380331552443583870866705299215481842312235738442260201076333267444626118873273393736590936910788726089097168225756014158499146615280158638017) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F04AtanShifted_exact : atanS q11EdgeS003G017082F04AtanReduced = q11EdgeS003G017082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G017082F04AtanReduced q11EdgeS003G017082F04AtanRatio q11EdgeS003G017082F04AtanIndex q11EdgeS003G017082F04AtanSeries q11EdgeS003G017082F04AtanShifted
    q11EdgeS003G017082F04AtanIndex_exact q11EdgeS003G017082F04AtanRatio_exact q11EdgeS003G017082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F04AtanSeries.lo = N3.frac (721314207856994522528606691781808051922959321108983585724199767824543687282424839082266685307348503148313834119761782850895259662808136988878068377427761168447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91f11a45d2e9cf8e
  have hBridge5 : q11EdgeS003G017082F04AtanSeries.hi = N3.frac (721314207872618877380331552443583870866705299215481842312235738442260201076333267444626118873273393736590936910788726089097168225756014158499146615280158638017) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57e3edfbe457184c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (721314207856994522528606691781808051922959321108983585724199767824543687282424839082266685307348503148313834119761782850895259662808136988878068377427761168447 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (721314207856994522528606691781808051922959321108983585724199767824543687282424839082266685307348503148313834119761782850895259662808136988878068377427761168447 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G017082F04AtanSeries.lo) = N3.frac (721314207856994522528606691781808051922959321108983585724199767824543687282424839082266685307348503148313834119761782850895259662808136988878068377427761168447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (721314207872618877380331552443583870866705299215481842312235738442260201076333267444626118873273393736590936910788726089097168225756014158499146615280158638017 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (721314207872618877380331552443583870866705299215481842312235738442260201076333267444626118873273393736590936910788726089097168225756014158499146615280158638017 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G017082F04AtanSeries.hi) = N3.frac (721314207872618877380331552443583870866705299215481842312235738442260201076333267444626118873273393736590936910788726089097168225756014158499146615280158638017) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G017082F04AtanShifted.lo = N3.frac (721314207856994522528606691781808051922959321108983585724199767824543687282424839082266685307348503148313834119761782850895259662808136988878068377427761168447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd506dd2e520997b
  have hBridge17 : q11EdgeS003G017082F04AtanShifted.hi = N3.frac (721314207872618877380331552443583870866705299215481842312235738442260201076333267444626118873273393736590936910788726089097168225756014158499146615280158638017) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6cdc758f621a154f
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (721314207856994522528606691781808051922959321108983585724199767824543687282424839082266685307348503148313834119761782850895259662808136988878068377427761168447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (721314207856994522528606691781808051922959321108983585724199767824543687282424839082266685307348503148313834119761782850895259662808136988878068377427761168447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G017082F04AtanSeries.lo) = q11EdgeS003G017082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (721314207872618877380331552443583870866705299215481842312235738442260201076333267444626118873273393736590936910788726089097168225756014158499146615280158638017 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (721314207872618877380331552443583870866705299215481842312235738442260201076333267444626118873273393736590936910788726089097168225756014158499146615280158638017 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G017082F04AtanSeries.hi) = q11EdgeS003G017082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G017082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_16ad746454d5234a : q11EdgeS003G017082F04AtanPositive.lo = N3.frac (500939200616981443600146763160141045646523415735192832189829658431477695551929002960746724515054724483692631112794133352578757782548769398391511977566528339300866512575249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_11f919495bcae5d0 : q11EdgeS003G017082F04AtanPositive.hi = N3.frac (500939200617279454520435242800799616374872281470342295637765140071544979615820540672756508119642051714917847602486886064015131086138280915073384671824242648521654181356388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F04AtanPositive_exact : atanP q11EdgeS003G017082F04AtanMagnitude = q11EdgeS003G017082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G017082F04AtanMagnitude q11EdgeS003G017082F04AtanReduced q11EdgeS003G017082F04AtanShifted q11EdgeS003G017082F04AtanPositive
    q11EdgeS003G017082F04AtanReduced_exact q11EdgeS003G017082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F04AtanMagnitude = N3.frac (34888407282036020779109) (1465747372950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1465747372950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465747372949999999999 rfl
  have hInt7 : (1 : Int) * 1465747372950000000000 < (34888407282036020779109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33422659909086020779108 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G017082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G017082F04AtanShifted.lo = N3.frac (721314207856994522528606691781808051922959321108983585724199767824543687282424839082266685307348503148313834119761782850895259662808136988878068377427761168447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd506dd2e520997b
  have hBridge24 : q11EdgeS003G017082F04AtanShifted.hi = N3.frac (721314207872618877380331552443583870866705299215481842312235738442260201076333267444626118873273393736590936910788726089097168225756014158499146615280158638017) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6cdc758f621a154f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (721314207872618877380331552443583870866705299215481842312235738442260201076333267444626118873273393736590936910788726089097168225756014158499146615280158638017 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (500939200616981443600146763160141045646523415735192832189829658431477695551929002960746724515054724483692631112794133352578757782548769398391511977566528339300866512575249923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082F04AtanShifted.hi) = N3.frac (500939200616981443600146763160141045646523415735192832189829658431477695551929002960746724515054724483692631112794133352578757782548769398391511977566528339300866512575249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (721314207856994522528606691781808051922959321108983585724199767824543687282424839082266685307348503148313834119761782850895259662808136988878068377427761168447 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (500939200617279454520435242800799616374872281470342295637765140071544979615820540672756508119642051714917847602486886064015131086138280915073384671824242648521654181356388861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082F04AtanShifted.lo) = N3.frac (500939200617279454520435242800799616374872281470342295637765140071544979615820540672756508119642051714917847602486886064015131086138280915073384671824242648521654181356388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G017082F04AtanPositive.lo = N3.frac (500939200616981443600146763160141045646523415735192832189829658431477695551929002960746724515054724483692631112794133352578757782548769398391511977566528339300866512575249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16ad746454d5234a
  have hBridge46 : q11EdgeS003G017082F04AtanPositive.hi = N3.frac (500939200617279454520435242800799616374872281470342295637765140071544979615820540672756508119642051714917847602486886064015131086138280915073384671824242648521654181356388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11f919495bcae5d0
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (500939200616981443600146763160141045646523415735192832189829658431477695551929002960746724515054724483692631112794133352578757782548769398391511977566528339300866512575249923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (500939200616981443600146763160141045646523415735192832189829658431477695551929002960746724515054724483692631112794133352578757782548769398391511977566528339300866512575249923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082F04AtanShifted.hi) = q11EdgeS003G017082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (500939200617279454520435242800799616374872281470342295637765140071544979615820540672756508119642051714917847602486886064015131086138280915073384671824242648521654181356388861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (500939200617279454520435242800799616374872281470342295637765140071544979615820540672756508119642051714917847602486886064015131086138280915073384671824242648521654181356388861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082F04AtanShifted.lo) = q11EdgeS003G017082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G017082F04AtanValue_exact : atanI q11EdgeS003G017082F04AtanArgument = q11EdgeS003G017082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G017082F04AtanArgument q11EdgeS003G017082F04AtanMagnitude q11EdgeS003G017082F04AtanPositive q11EdgeS003G017082F04AtanValue
    q11EdgeS003G017082F04AtanMagnitude_exact q11EdgeS003G017082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F04AtanArgument = N3.frac (34888407282036020779109) (1465747372950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1465747372950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465747372949999999999 rfl
  have hInt7 : (0 : Int) * 1465747372950000000000 ≤ (34888407282036020779109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34888407282036020779109 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G017082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082F04AtanPositive.lo = N3.frac (500939200616981443600146763160141045646523415735192832189829658431477695551929002960746724515054724483692631112794133352578757782548769398391511977566528339300866512575249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16ad746454d5234a
  have hBridge10 : q11EdgeS003G017082F04AtanPositive.hi = N3.frac (500939200617279454520435242800799616374872281470342295637765140071544979615820540672756508119642051714917847602486886064015131086138280915073384671824242648521654181356388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11f919495bcae5d0
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1680942800783 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (500939200616981443600146763160141045646523415735192832189829658431477695551929002960746724515054724483692631112794133352578757782548769398391511977566528339300866512575249923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 165352777379095600004227661609748922036646806583093399712952285688940952049656853729215027506238523125590096185649232389944788676661759199384372070260832248901416527748661248 rfl
  have hInt13 : (500939200616981443600146763160141045646523415735192832189829658431477695551929002960746724515054724483692631112794133352578757782548769398391511977566528339300866512575249923 : Int) * 1099511627776 < ((1680942800783 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 162313622471308201184092627042693753100239062225817385714325180257482040970451069214600308735584483005213660895519530718077858703581368645253813541435705351098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS003G017082F04AtanPositive.lo) = N3.frac (1680942800783) 1099511627776 := root129_rdn_cert (1680942800783 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1680942800785 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (500939200617279454520435242800799616374872281470342295637765140071544979615820540672756508119642051714917847602486886064015131086138280915073384671824242648521654181356388861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 165352849590101832016648027129793520157218392066737458982616462995286973873116806302728596010024434434861598966124891365616572724003055770052414635079950527319828135344603135 rfl
  have hInt17 : (500939200617279454520435242800799616374872281470342295637765140071544979615820540672756508119642051714917847602486886064015131086138280915073384671824242648521654181356388861 : Int) * 1099511627776 ≤ (1680942800785 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 162313550260301969171672261522649154979667476742173326444661002951136019146991116641086740231798571695942158115043871742406074656240072074585770976616587072680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS003G017082F04AtanPositive.hi) = N3.frac (1680942800785) 1099511627776 := root129_rup_cert (1680942800785 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G017082F04AtanValue.lo = N3.frac (1680942800783) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G017082F04AtanValue.hi = N3.frac (1680942800785) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1680942800783 : Int) * 1099511627776 = (1680942800783 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G017082F04AtanPositive.lo) = q11EdgeS003G017082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1680942800785 : Int) * 1099511627776 = (1680942800785 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G017082F04AtanPositive.hi) = q11EdgeS003G017082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G017082F04 : EV := ⟨⟨((1871183672411 : Rat) / 274877906944), ((3742367344991 : Rat) / 549755813888)⟩, ⟨((4238274199191 : Rat) / 2199023255552), ((4238274199289 : Rat) / 2199023255552)⟩, ⟨((1680942800783 : Rat) / 1099511627776), ((1680942800785 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G017082F04AtU_exact : edge q11EdgeS003G017082F04U q11EdgeS003G017082Y = q11EdgeS003G017082F04 := by
  refine q11Edge082_exact q11EdgeS003G017082F04U q11EdgeS003G017082Y q11EdgeS003G017082F04LogArgument q11EdgeS003G017082F04AtanArgument q11EdgeS003G017082F04LogValue q11EdgeS003G017082F04AtanValue q11EdgeS003G017082F04
    q11EdgeS003G017082F04LogArgument_exact q11EdgeS003G017082F04AtanArgument_exact q11EdgeS003G017082F04LogValue_exact q11EdgeS003G017082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F04U = N3.frac (34888407282036020779109) (5081936475708313205000) := rfl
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
  have hInt18 : (0 : Int) * 5081936475708313205000 ≤ (34888407282036020779109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34888407282036020779109 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G017082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1016387295141662641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016387295141662640 rfl
  have hInt22 : (0 : Int) * 1016387295141662641 ≤ (293149474590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293149474590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G017082F04LogValue.lo = N3.frac (4238274199191) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G017082F04LogValue.hi = N3.frac (4238274199289) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4238274199191 : Int) * (2199023255552 : Int) = (4238274199191 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F04LogValue.lo) = N3.frac (4238274199191) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4238274199289 : Int) * (2199023255552 : Int) = (4238274199289 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F04LogValue.hi) = N3.frac (4238274199289) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G017082F04AtanValue.lo = N3.frac (1680942800783) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G017082F04AtanValue.hi = N3.frac (1680942800785) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4238274199191 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2039250943639 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F04LogValue.lo) - (1 : Rat)) = N3.frac (2039250943639) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11175296493320552269209571164160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34888407282036020779109 : Int) * (2039250943639 : Int) * (11175296493320552269209571164160000 : Int) = (71146217471953714586986640227637651 : Int) * 5081936475708313205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F04LogValue.lo) - (1 : Rat))) = N3.frac (71146217471953714586986640227637651) (11175296493320552269209571164160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8730700385406681460319977472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (293149474590000000 : Int) * (1680942800783 : Int) * (8730700385406681460319977472 : Int) = (3849746084885777270343515625 : Int) * 1016387295141662641 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G017082Y * q11EdgeS003G017082F04AtanValue.lo) = N3.frac (3849746084885777270343515625) (8730700385406681460319977472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11175296493320552269209571164160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8730700385406681460319977472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11175296493320552269209571164160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((71146217471953714586986640227637651 : Int) * 8730700385406681460319977472 + (3849746084885777270343515625 : Int) * 11175296493320552269209571164160000) * (11175296493320552269209571164160000 : Int) = (76073892460607509493026340227637651 : Int) * 11175296493320552269209571164160000 * 8730700385406681460319977472 := rfl
  have hBridge57 : ((q11EdgeS003G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F04AtanValue.lo)) = N3.frac (76073892460607509493026340227637651) (11175296493320552269209571164160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4238274199289 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2039250943737 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F04LogValue.hi) - (1 : Rat)) = N3.frac (2039250943737) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11175296493320552269209571164160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34888407282036020779109 : Int) * (2039250943737 : Int) * (11175296493320552269209571164160000 : Int) = (71146217475372778500626170263990333 : Int) * 5081936475708313205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F04LogValue.hi) - (1 : Rat))) = N3.frac (71146217475372778500626170263990333) (11175296493320552269209571164160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8730700385406681460319977472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (293149474590000000 : Int) * (1680942800785 : Int) * (8730700385406681460319977472 : Int) = (3849746084890357730883984375 : Int) * 1016387295141662641 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G017082Y * q11EdgeS003G017082F04AtanValue.hi) = N3.frac (3849746084890357730883984375) (8730700385406681460319977472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11175296493320552269209571164160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8730700385406681460319977472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11175296493320552269209571164160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((71146217475372778500626170263990333 : Int) * 8730700385406681460319977472 + (3849746084890357730883984375 : Int) * 11175296493320552269209571164160000) * (11175296493320552269209571164160000 : Int) = (76073892464032436396157670263990333 : Int) * 11175296493320552269209571164160000 * 8730700385406681460319977472 := rfl
  have hBridge77 : ((q11EdgeS003G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F04AtanValue.hi)) = N3.frac (76073892464032436396157670263990333) (11175296493320552269209571164160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11175296493320552269209571164160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7484734689644 : Int) * 11175296493320552269209571164160000 ≤ (76073892460607509493026340227637651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5651412837784299560434658155954176 rfl
  have hInt80 : (76073892460607509493026340227637651 : Int) * 1099511627776 < ((7484734689644 : Int)+1) * 11175296493320552269209571164160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5523883655536252708774913008205823 rfl
  have hBridge81 : (rdn ((q11EdgeS003G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F04AtanValue.lo))) = N3.frac (7484734689644) 1099511627776 := root129_rdn_cert (7484734689644 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11175296493320552269209571164160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7484734689982 : Int)-1) * 11175296493320552269209571164160000 < (76073892464032436396157670263990333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5323448864501544610827815677329407 rfl
  have hInt84 : (76073892464032436396157670263990333 : Int) * 1099511627776 ≤ (7484734689982 : Int) * 11175296493320552269209571164160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5851847628819007658381755486830592 rfl
  have hBridge85 : (rup ((q11EdgeS003G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F04AtanValue.hi))) = N3.frac (7484734689982) 1099511627776 := root129_rup_cert (7484734689982 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G017082F04.g.lo = N3.frac (1871183672411) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7484734689644 : Int) * 274877906944 = (1871183672411 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F04AtanValue.lo))) = q11EdgeS003G017082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G017082F04.g.hi = N3.frac (3742367344991) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7484734689982 : Int) * 549755813888 = (3742367344991 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F04AtanValue.hi))) = q11EdgeS003G017082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G017082F04.l.lo = N3.frac (4238274199191) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4238274199191 : Int) * 2199023255552 = (4238274199191 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F04LogValue.lo) = q11EdgeS003G017082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G017082F04.l.hi = N3.frac (4238274199289) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4238274199289 : Int) * 2199023255552 = (4238274199289 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F04LogValue.hi) = q11EdgeS003G017082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G017082F04.a.lo = N3.frac (1680942800783) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1680942800783 : Int) * 1099511627776 = (1680942800783 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G017082F04AtanValue.lo = q11EdgeS003G017082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G017082F04.a.hi = N3.frac (1680942800785) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1680942800785 : Int) * 1099511627776 = (1680942800785 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G017082F04AtanValue.hi = q11EdgeS003G017082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G017082F04_exact : edge (q11EdgeS003G017082X + frequencyEdge 4) q11EdgeS003G017082Y = q11EdgeS003G017082F04 := by
  rw [q11EdgeS003G017082F04U_exact]
  exact q11EdgeS003G017082F04AtU_exact

end Li2Lean.P0.Q11Data
end
