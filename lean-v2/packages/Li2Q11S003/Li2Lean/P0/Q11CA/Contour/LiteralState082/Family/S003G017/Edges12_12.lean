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
def q11EdgeS003G017082F03U : Rat := ((29806470806327707574109 : Rat) / 5081936475708313205000)
def q11EdgeS003G017082F03LogArgument : Rat := ((890574117289775728508979872177836405727143881 : Rat) / 25826078343134631049929012346377372025000000)
def q11EdgeS003G017082F03AtanArgument : Rat := ((431977837772865327161 : Rat) / 21242715550000000000)
theorem q11EdgeS003G017082F03U_exact : q11EdgeS003G017082X + frequencyEdge 3 = q11EdgeS003G017082F03U := by
  have hBridge1 : q11EdgeS003G017082X = N3.frac (12019693141348611356609) (5081936475708313205000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019693141348611356609 : Int) * 2 + (7 : Int) * 5081936475708313205000) * (5081936475708313205000 : Int) = (29806470806327707574109 : Int) * 5081936475708313205000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G017082X + frequencyEdge 3) = N3.frac (29806470806327707574109) (5081936475708313205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G017082F03U = N3.frac (29806470806327707574109) (5081936475708313205000) := rfl
  have hInt9 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29806470806327707574109 : Int) * 5081936475708313205000 = (29806470806327707574109 : Int) * 5081936475708313205000 := rfl
  have hBridge12 : (q11EdgeS003G017082X + frequencyEdge 3) = q11EdgeS003G017082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G017082F03LogArgument_exact : q11EdgeS003G017082F03U ^ 2 + q11EdgeS003G017082Y ^ 2 = q11EdgeS003G017082F03LogArgument := by
  have hBridge1 : q11EdgeS003G017082F03U = N3.frac (29806470806327707574109) (5081936475708313205000) := rfl
  have hInt2 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29806470806327707574109 : Int) * (29806470806327707574109 : Int) * (25826078343134631049929012346377372025000000 : Int) = (888425701928465902117277372177836405727143881 : Int) * 5081936475708313205000 * 5081936475708313205000 := rfl
  have hBridge6 : (q11EdgeS003G017082F03U * q11EdgeS003G017082F03U) = N3.frac (888425701928465902117277372177836405727143881) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F03U ^ 2) = (q11EdgeS003G017082F03U * q11EdgeS003G017082F03U) := pow_two q11EdgeS003G017082F03U
  have hBridge8 : (q11EdgeS003G017082F03U ^ 2) = N3.frac (888425701928465902117277372177836405727143881) (25826078343134631049929012346377372025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((888425701928465902117277372177836405727143881 : Int) * 1033043133725385241997160493855094881 + (85936614452393055668100000000000000 : Int) * 25826078343134631049929012346377372025000000) * (25826078343134631049929012346377372025000000 : Int) = (890574117289775728508979872177836405727143881 : Int) * 25826078343134631049929012346377372025000000 * 1033043133725385241997160493855094881 := rfl
  have hBridge21 : ((q11EdgeS003G017082F03U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = N3.frac (890574117289775728508979872177836405727143881) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G017082F03LogArgument = N3.frac (890574117289775728508979872177836405727143881) (25826078343134631049929012346377372025000000) := rfl
  have hInt23 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (890574117289775728508979872177836405727143881 : Int) * 25826078343134631049929012346377372025000000 = (890574117289775728508979872177836405727143881 : Int) * 25826078343134631049929012346377372025000000 := rfl
  have hBridge26 : ((q11EdgeS003G017082F03U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = q11EdgeS003G017082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G017082F03AtanArgument_exact : q11EdgeS003G017082F03U / q11EdgeS003G017082Y = q11EdgeS003G017082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G017082F03U = N3.frac (29806470806327707574109) (5081936475708313205000) := rfl
  have hBridge2 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21242715550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (293149474590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29806470806327707574109 : Int) * 1016387295141662641 * (21242715550000000000 : Int) = (431977837772865327161 : Int) * 5081936475708313205000 * (293149474590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G017082F03U / q11EdgeS003G017082Y) = N3.frac (431977837772865327161) (21242715550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G017082F03AtanArgument = N3.frac (431977837772865327161) (21242715550000000000) := rfl
  have hInt10 : (21242715550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21242715550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (431977837772865327161 : Int) * 21242715550000000000 = (431977837772865327161 : Int) * 21242715550000000000 := rfl
  have hBridge13 : (q11EdgeS003G017082F03U / q11EdgeS003G017082Y) = q11EdgeS003G017082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G017082F03LogK : Int := 5
def q11EdgeS003G017082F03LogDown : Rat := ((296211190689 : Rat) / 274877906944)
def q11EdgeS003G017082F03LogUp : Rat := ((1184844762757 : Rat) / 1099511627776)
def q11EdgeS003G017082F03LogY : Rat := ((21333283745 : Rat) / 571089097633)
theorem q11EdgeS003G017082F03LogK_exact : logRed q11EdgeS003G017082F03LogArgument = q11EdgeS003G017082F03LogK := by
  have hBridge1 : q11EdgeS003G017082F03LogArgument = N3.frac (890574117289775728508979872177836405727143881) (25826078343134631049929012346377372025000000) := rfl
  have hInt2 : (25826078343134631049929012346377372025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (498206266054691892386118683013424736798521 : Int) * 890574117289775728508979872177836405727143881 + (-17179906284061853495859596965675924689953963 : Int) * 25826078343134631049929012346377372025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G017082F03LogArgument.num = (890574117289775728508979872177836405727143881 : Int) ∧ q11EdgeS003G017082F03LogArgument.den = (25826078343134631049929012346377372025000000 : Nat) := N3.canonical hInt2 (498206266054691892386118683013424736798521) (-17179906284061853495859596965675924689953963) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 890574117289775728508979872177836405727143881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (890574117289775728508979872177836405727143881 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 890574117289775728508979872177836405727143881 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (890574117289775728508979872177836405727143881 : Int) * 1 * (826434506980308193597728395084075904800000000 : Int) = (890574117289775728508979872177836405727143881 : Int) * 25826078343134631049929012346377372025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G017082F03LogArgument / pow2z (5 : Int)) = N3.frac (890574117289775728508979872177836405727143881) (826434506980308193597728395084075904800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (826434506980308193597728395084075904800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 826434506980308193597728395084075904799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (890574117289775728508979872177836405727143881 : Int) * 3 ≤ (4 : Int) * 826434506980308193597728395084075904800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 634015676051905588863973963802794402018568357 rfl
  have hBridge42 : (q11EdgeS003G017082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (826434506980308193597728395084075904800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 826434506980308193597728395084075904799999999 rfl
  have hInt45 : (2 : Int) * 826434506980308193597728395084075904800000000 ≤ (890574117289775728508979872177836405727143881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1018853337908710798331482826365357407581431643 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G017082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G017082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G017082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 890574117289775728508979872177836405727143881 : Int) - (Nat.log2 25826078343134631049929012346377372025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G017082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G017082F03LogDown_exact : rdn (q11EdgeS003G017082F03LogArgument / pow2z q11EdgeS003G017082F03LogK) = q11EdgeS003G017082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G017082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G017082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F03LogArgument = N3.frac (890574117289775728508979872177836405727143881) (25826078343134631049929012346377372025000000) := rfl
  have hInt10 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (826434506980308193597728395084075904800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (890574117289775728508979872177836405727143881 : Int) * 1 * (826434506980308193597728395084075904800000000 : Int) = (890574117289775728508979872177836405727143881 : Int) * 25826078343134631049929012346377372025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F03LogArgument / pow2z q11EdgeS003G017082F03LogK) = N3.frac (890574117289775728508979872177836405727143881) (826434506980308193597728395084075904800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (826434506980308193597728395084075904800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1184844762756 : Int) * 826434506980308193597728395084075904800000000 ≤ (890574117289775728508979872177836405727143881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 569127821290317556768514633095876868038656 rfl
  have hInt18 : (890574117289775728508979872177836405727143881 : Int) * 1099511627776 < ((1184844762756 : Int)+1) * 826434506980308193597728395084075904800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 825865379159017876040959880450980027931961343 rfl
  have hBridge19 : (rdn (q11EdgeS003G017082F03LogArgument / pow2z q11EdgeS003G017082F03LogK)) = N3.frac (1184844762756) 1099511627776 := root129_rdn_cert (1184844762756 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082F03LogDown = N3.frac (296211190689) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1184844762756 : Int) * 274877906944 = (296211190689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G017082F03LogArgument / pow2z q11EdgeS003G017082F03LogK)) = q11EdgeS003G017082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082F03LogUp_exact : rup (q11EdgeS003G017082F03LogArgument / pow2z q11EdgeS003G017082F03LogK) = q11EdgeS003G017082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G017082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G017082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F03LogArgument = N3.frac (890574117289775728508979872177836405727143881) (25826078343134631049929012346377372025000000) := rfl
  have hInt10 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (826434506980308193597728395084075904800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (890574117289775728508979872177836405727143881 : Int) * 1 * (826434506980308193597728395084075904800000000 : Int) = (890574117289775728508979872177836405727143881 : Int) * 25826078343134631049929012346377372025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F03LogArgument / pow2z q11EdgeS003G017082F03LogK) = N3.frac (890574117289775728508979872177836405727143881) (826434506980308193597728395084075904800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (826434506980308193597728395084075904800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1184844762757 : Int)-1) * 826434506980308193597728395084075904800000000 < (890574117289775728508979872177836405727143881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 569127821290317556768514633095876868038655 rfl
  have hInt18 : (890574117289775728508979872177836405727143881 : Int) * 1099511627776 ≤ (1184844762757 : Int) * 826434506980308193597728395084075904800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 825865379159017876040959880450980027931961344 rfl
  have hBridge19 : (rup (q11EdgeS003G017082F03LogArgument / pow2z q11EdgeS003G017082F03LogK)) = N3.frac (1184844762757) 1099511627776 := root129_rup_cert (1184844762757 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082F03LogUp = N3.frac (1184844762757) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1184844762757 : Int) * 1099511627776 = (1184844762757 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G017082F03LogArgument / pow2z q11EdgeS003G017082F03LogK)) = q11EdgeS003G017082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082F03LogY_exact : logCoordinate q11EdgeS003G017082F03LogDown = q11EdgeS003G017082F03LogY := by
  have hBridge1 : q11EdgeS003G017082F03LogDown = N3.frac (296211190689) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((296211190689 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (21333283745 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G017082F03LogDown - (1 : Rat)) = N3.frac (21333283745) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((296211190689 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (571089097633 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G017082F03LogDown + (1 : Rat)) = N3.frac (571089097633) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21333283745 : Int) * 274877906944 * (571089097633 : Int) = (21333283745 : Int) * 274877906944 * (571089097633 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G017082F03LogDown - (1 : Rat)) / (q11EdgeS003G017082F03LogDown + (1 : Rat))) = N3.frac (21333283745) (571089097633) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G017082F03LogDown = ((q11EdgeS003G017082F03LogDown - (1 : Rat)) / (q11EdgeS003G017082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G017082F03LogDown = N3.frac (21333283745) (571089097633) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G017082F03LogY = N3.frac (21333283745) (571089097633) := rfl
  have hInt23 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21333283745 : Int) * 571089097633 = (21333283745 : Int) * 571089097633 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G017082F03LogDown = q11EdgeS003G017082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G017082F03LogH0 : Rat := ((2558433066009984005206388420598694657555034506807821410926120411494471333959666858382391503875203351608345443066849847932 : Rat) / 2557242585798465538854575613404280257179233259353738725646756662289970836775406264366005512028905826473039340766834567157)
def q11EdgeS003G017082F03LogH1 : Rat := ((2615813406669416811603941386806525815817981719351110205841466153964460138543402411811418238092231 : Rat) / 7840868845005616900470859716765999754785263384407475224722681341845550780355836678343298184229813)
def q11EdgeS003G017082F03LogH2 : Rat := ((24065205880540915094175179577955841052076856806375109135608972600478461792 : Rat) / 120206085621289685739717232595146893231968623358536615093429286098140384585)
def q11EdgeS003G017082F03LogH3 : Rat := ((10541982922051377293875094632333391014202986132079 : Rat) / 73713785071646487199735345672841227022818925689653)
def q11EdgeS003G017082F03LogH4 : Rat := ((3591666312746118399254804 : Rat) / 32288132986092146414066211)
def q11EdgeS003G017082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082F03LogP1 : Rat := ((455108995344681225025 : Rat) / 326142757435274206202689)
def q11EdgeS003G017082F03LogP2 : Rat := ((207124197643645076951798346634734686250625 : Rat) / 106369098227484108513326617132527023120950830721)
def q11EdgeS003G017082F03LogP3 : Rat := ((94264085501172501284362412509651982145992199744599449171890625 : Rat) / 34691511001815205119687513014472407859154003855277522393486085454008769)
def q11EdgeS003G017082F03LogP4 : Rat := ((42900433249523748847567865589580563614111683146103931792235754862179357420312890625 : Rat) / 11314385057728162915542366113659451305606440670140656889931719108002237778291250618099997379841)
def q11EdgeS003G017082F03LogP5 : Rat := ((19524373076042311453198106753379216681193108476823754887476712464509674634805973194789442834423837890625 : Rat) / 3690104741411927184494337104479480890590524183771628752737022600707028624495535735015880969738680846281442050168592449)
def q11EdgeS003G017082F03LogP6 : Rat := ((8885717815372359772637371290854039547430504963861795387345188351262775474250419969766654908951922369551680356077636962890625 : Rat) / 1203500935589065416757086318234965151332626696684258447246020393924765964461213055871374250728446569837470938905643279100327345082692328895361)
theorem q11EdgeS003G017082F03LogH6_exact : hsum (q11EdgeS003G017082F03LogY ^ 2) 6 0 = q11EdgeS003G017082F03LogH6 := by
  have hBridge1 : q11EdgeS003G017082F03LogY = N3.frac (21333283745) (571089097633) := rfl
  have hInt2 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21333283745 : Int) * (21333283745 : Int) * (326142757435274206202689 : Int) = (455108995344681225025 : Int) * 571089097633 * 571089097633 := rfl
  have hBridge6 : (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogY) = N3.frac (455108995344681225025) (326142757435274206202689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F03LogY ^ 2) = (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogY) := pow_two q11EdgeS003G017082F03LogY
  have hBridge8 : (q11EdgeS003G017082F03LogY ^ 2) = N3.frac (455108995344681225025) (326142757435274206202689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G017082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G017082F03LogH5_exact : hsum (q11EdgeS003G017082F03LogY ^ 2) 5 1 = q11EdgeS003G017082F03LogH5 := by
  have hBridge1 : q11EdgeS003G017082F03LogY = N3.frac (21333283745) (571089097633) := rfl
  have hInt2 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21333283745 : Int) * (21333283745 : Int) * (326142757435274206202689 : Int) = (455108995344681225025 : Int) * 571089097633 * 571089097633 := rfl
  have hBridge6 : (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogY) = N3.frac (455108995344681225025) (326142757435274206202689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F03LogY ^ 2) = (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogY) := pow_two q11EdgeS003G017082F03LogY
  have hBridge8 : (q11EdgeS003G017082F03LogY ^ 2) = N3.frac (455108995344681225025) (326142757435274206202689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (455108995344681225025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 326142757435274206202689 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G017082F03LogY ^ 2) * q11EdgeS003G017082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082F03LogY ^ 2) * q11EdgeS003G017082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082F03LogY ^ 2) * q11EdgeS003G017082F03LogH6)) = q11EdgeS003G017082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F03LogY ^ 2) 5 0 q11EdgeS003G017082F03LogH6 q11EdgeS003G017082F03LogH5 q11EdgeS003G017082F03LogH6_exact hBridge32
theorem q11EdgeS003G017082F03LogH4_exact : hsum (q11EdgeS003G017082F03LogY ^ 2) 4 2 = q11EdgeS003G017082F03LogH4 := by
  have hBridge1 : q11EdgeS003G017082F03LogY = N3.frac (21333283745) (571089097633) := rfl
  have hInt2 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21333283745 : Int) * (21333283745 : Int) * (326142757435274206202689 : Int) = (455108995344681225025 : Int) * 571089097633 * 571089097633 := rfl
  have hBridge6 : (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogY) = N3.frac (455108995344681225025) (326142757435274206202689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F03LogY ^ 2) = (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogY) := pow_two q11EdgeS003G017082F03LogY
  have hBridge8 : (q11EdgeS003G017082F03LogY ^ 2) = N3.frac (455108995344681225025) (326142757435274206202689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F03LogH4 = N3.frac (3591666312746118399254804) (32288132986092146414066211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3587570331788016268229579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (455108995344681225025 : Int) * (1 : Int) * (3587570331788016268229579 : Int) = (455108995344681225025 : Int) * 326142757435274206202689 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G017082F03LogY ^ 2) * q11EdgeS003G017082F03LogH5) = N3.frac (455108995344681225025) (3587570331788016268229579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3587570331788016268229579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32288132986092146414066211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3587570331788016268229579 + (455108995344681225025 : Int) * 9) * (32288132986092146414066211 : Int) = (3591666312746118399254804 : Int) * 9 * 3587570331788016268229579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082F03LogY ^ 2) * q11EdgeS003G017082F03LogH5)) = N3.frac (3591666312746118399254804) (32288132986092146414066211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32288132986092146414066211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32288132986092146414066211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3591666312746118399254804 : Int) * 32288132986092146414066211 = (3591666312746118399254804 : Int) * 32288132986092146414066211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082F03LogY ^ 2) * q11EdgeS003G017082F03LogH5)) = q11EdgeS003G017082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F03LogY ^ 2) 4 1 q11EdgeS003G017082F03LogH5 q11EdgeS003G017082F03LogH4 q11EdgeS003G017082F03LogH5_exact hBridge32
theorem q11EdgeS003G017082F03LogH3_exact : hsum (q11EdgeS003G017082F03LogY ^ 2) 3 3 = q11EdgeS003G017082F03LogH3 := by
  have hBridge1 : q11EdgeS003G017082F03LogY = N3.frac (21333283745) (571089097633) := rfl
  have hInt2 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21333283745 : Int) * (21333283745 : Int) * (326142757435274206202689 : Int) = (455108995344681225025 : Int) * 571089097633 * 571089097633 := rfl
  have hBridge6 : (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogY) = N3.frac (455108995344681225025) (326142757435274206202689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F03LogY ^ 2) = (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogY) := pow_two q11EdgeS003G017082F03LogY
  have hBridge8 : (q11EdgeS003G017082F03LogY ^ 2) = N3.frac (455108995344681225025) (326142757435274206202689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F03LogH3 = N3.frac (10541982922051377293875094632333391014202986132079) (73713785071646487199735345672841227022818925689653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F03LogH4 = N3.frac (3591666312746118399254804) (32288132986092146414066211) := rfl
  have hInt19 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32288132986092146414066211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10530540724520926742819335096120175288974132241379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (455108995344681225025 : Int) * (3591666312746118399254804 : Int) * (10530540724520926742819335096120175288974132241379 : Int) = (1634599647207221579394219459030817889836270100 : Int) * 326142757435274206202689 * 32288132986092146414066211 := rfl
  have hBridge23 : ((q11EdgeS003G017082F03LogY ^ 2) * q11EdgeS003G017082F03LogH4) = N3.frac (1634599647207221579394219459030817889836270100) (10530540724520926742819335096120175288974132241379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10530540724520926742819335096120175288974132241379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (73713785071646487199735345672841227022818925689653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10530540724520926742819335096120175288974132241379 + (1634599647207221579394219459030817889836270100 : Int) * 7) * (73713785071646487199735345672841227022818925689653 : Int) = (10541982922051377293875094632333391014202986132079 : Int) * 7 * 10530540724520926742819335096120175288974132241379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082F03LogY ^ 2) * q11EdgeS003G017082F03LogH4)) = N3.frac (10541982922051377293875094632333391014202986132079) (73713785071646487199735345672841227022818925689653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (73713785071646487199735345672841227022818925689653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73713785071646487199735345672841227022818925689653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10541982922051377293875094632333391014202986132079 : Int) * 73713785071646487199735345672841227022818925689653 = (10541982922051377293875094632333391014202986132079 : Int) * 73713785071646487199735345672841227022818925689653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082F03LogY ^ 2) * q11EdgeS003G017082F03LogH4)) = q11EdgeS003G017082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F03LogY ^ 2) 3 2 q11EdgeS003G017082F03LogH4 q11EdgeS003G017082F03LogH3 q11EdgeS003G017082F03LogH4_exact hBridge32
theorem q11EdgeS003G017082F03LogH2_exact : hsum (q11EdgeS003G017082F03LogY ^ 2) 2 4 = q11EdgeS003G017082F03LogH2 := by
  have hBridge1 : q11EdgeS003G017082F03LogY = N3.frac (21333283745) (571089097633) := rfl
  have hInt2 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21333283745 : Int) * (21333283745 : Int) * (326142757435274206202689 : Int) = (455108995344681225025 : Int) * 571089097633 * 571089097633 := rfl
  have hBridge6 : (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogY) = N3.frac (455108995344681225025) (326142757435274206202689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F03LogY ^ 2) = (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogY) := pow_two q11EdgeS003G017082F03LogY
  have hBridge8 : (q11EdgeS003G017082F03LogY ^ 2) = N3.frac (455108995344681225025) (326142757435274206202689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F03LogH2 = N3.frac (24065205880540915094175179577955841052076856806375109135608972600478461792) (120206085621289685739717232595146893231968623358536615093429286098140384585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F03LogH3 = N3.frac (10541982922051377293875094632333391014202986132079) (73713785071646487199735345672841227022818925689653) := rfl
  have hInt19 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (73713785071646487199735345672841227022818925689653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24041217124257937147943446519029378646393724671707323018685857219628076917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (455108995344681225025 : Int) * (10541982922051377293875094632333391014202986132079 : Int) * (24041217124257937147943446519029378646393724671707323018685857219628076917 : Int) = (4797751256595589246346611785292481136626426933557223384623076170076975 : Int) * 326142757435274206202689 * 73713785071646487199735345672841227022818925689653 := rfl
  have hBridge23 : ((q11EdgeS003G017082F03LogY ^ 2) * q11EdgeS003G017082F03LogH3) = N3.frac (4797751256595589246346611785292481136626426933557223384623076170076975) (24041217124257937147943446519029378646393724671707323018685857219628076917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24041217124257937147943446519029378646393724671707323018685857219628076917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (120206085621289685739717232595146893231968623358536615093429286098140384585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24041217124257937147943446519029378646393724671707323018685857219628076917 + (4797751256595589246346611785292481136626426933557223384623076170076975 : Int) * 5) * (120206085621289685739717232595146893231968623358536615093429286098140384585 : Int) = (24065205880540915094175179577955841052076856806375109135608972600478461792 : Int) * 5 * 24041217124257937147943446519029378646393724671707323018685857219628076917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082F03LogY ^ 2) * q11EdgeS003G017082F03LogH3)) = N3.frac (24065205880540915094175179577955841052076856806375109135608972600478461792) (120206085621289685739717232595146893231968623358536615093429286098140384585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (120206085621289685739717232595146893231968623358536615093429286098140384585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (120206085621289685739717232595146893231968623358536615093429286098140384585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24065205880540915094175179577955841052076856806375109135608972600478461792 : Int) * 120206085621289685739717232595146893231968623358536615093429286098140384585 = (24065205880540915094175179577955841052076856806375109135608972600478461792 : Int) * 120206085621289685739717232595146893231968623358536615093429286098140384585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082F03LogY ^ 2) * q11EdgeS003G017082F03LogH3)) = q11EdgeS003G017082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F03LogY ^ 2) 2 3 q11EdgeS003G017082F03LogH3 q11EdgeS003G017082F03LogH2 q11EdgeS003G017082F03LogH3_exact hBridge32
theorem q11EdgeS003G017082F03LogH1_exact : hsum (q11EdgeS003G017082F03LogY ^ 2) 1 5 = q11EdgeS003G017082F03LogH1 := by
  have hBridge1 : q11EdgeS003G017082F03LogY = N3.frac (21333283745) (571089097633) := rfl
  have hInt2 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21333283745 : Int) * (21333283745 : Int) * (326142757435274206202689 : Int) = (455108995344681225025 : Int) * 571089097633 * 571089097633 := rfl
  have hBridge6 : (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogY) = N3.frac (455108995344681225025) (326142757435274206202689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F03LogY ^ 2) = (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogY) := pow_two q11EdgeS003G017082F03LogY
  have hBridge8 : (q11EdgeS003G017082F03LogY ^ 2) = N3.frac (455108995344681225025) (326142757435274206202689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F03LogH1 = N3.frac (2615813406669416811603941386806525815817981719351110205841466153964460138543402411811418238092231) (7840868845005616900470859716765999754785263384407475224722681341845550780355836678343298184229813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F03LogH2 = N3.frac (24065205880540915094175179577955841052076856806375109135608972600478461792) (120206085621289685739717232595146893231968623358536615093429286098140384585) := rfl
  have hInt19 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (120206085621289685739717232595146893231968623358536615093429286098140384585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7840868845005616900470859716765999754785263384407475224722681341845550780355836678343298184229813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (455108995344681225025 : Int) * (24065205880540915094175179577955841052076856806375109135608972600478461792 : Int) * (7840868845005616900470859716765999754785263384407475224722681341845550780355836678343298184229813 : Int) = (2190458334211178113654814551192564222893924548618464267239040015943211758123519030318843348960 : Int) * 326142757435274206202689 * 120206085621289685739717232595146893231968623358536615093429286098140384585 := rfl
  have hBridge23 : ((q11EdgeS003G017082F03LogY ^ 2) * q11EdgeS003G017082F03LogH2) = N3.frac (2190458334211178113654814551192564222893924548618464267239040015943211758123519030318843348960) (7840868845005616900470859716765999754785263384407475224722681341845550780355836678343298184229813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7840868845005616900470859716765999754785263384407475224722681341845550780355836678343298184229813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7840868845005616900470859716765999754785263384407475224722681341845550780355836678343298184229813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7840868845005616900470859716765999754785263384407475224722681341845550780355836678343298184229813 + (2190458334211178113654814551192564222893924548618464267239040015943211758123519030318843348960 : Int) * 3) * (7840868845005616900470859716765999754785263384407475224722681341845550780355836678343298184229813 : Int) = (2615813406669416811603941386806525815817981719351110205841466153964460138543402411811418238092231 : Int) * 3 * 7840868845005616900470859716765999754785263384407475224722681341845550780355836678343298184229813 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082F03LogY ^ 2) * q11EdgeS003G017082F03LogH2)) = N3.frac (2615813406669416811603941386806525815817981719351110205841466153964460138543402411811418238092231) (7840868845005616900470859716765999754785263384407475224722681341845550780355836678343298184229813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7840868845005616900470859716765999754785263384407475224722681341845550780355836678343298184229813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7840868845005616900470859716765999754785263384407475224722681341845550780355836678343298184229813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2615813406669416811603941386806525815817981719351110205841466153964460138543402411811418238092231 : Int) * 7840868845005616900470859716765999754785263384407475224722681341845550780355836678343298184229813 = (2615813406669416811603941386806525815817981719351110205841466153964460138543402411811418238092231 : Int) * 7840868845005616900470859716765999754785263384407475224722681341845550780355836678343298184229813 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082F03LogY ^ 2) * q11EdgeS003G017082F03LogH2)) = q11EdgeS003G017082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F03LogY ^ 2) 1 4 q11EdgeS003G017082F03LogH2 q11EdgeS003G017082F03LogH1 q11EdgeS003G017082F03LogH2_exact hBridge32
theorem q11EdgeS003G017082F03LogH0_exact : hsum (q11EdgeS003G017082F03LogY ^ 2) 0 6 = q11EdgeS003G017082F03LogH0 := by
  have hBridge1 : q11EdgeS003G017082F03LogY = N3.frac (21333283745) (571089097633) := rfl
  have hInt2 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21333283745 : Int) * (21333283745 : Int) * (326142757435274206202689 : Int) = (455108995344681225025 : Int) * 571089097633 * 571089097633 := rfl
  have hBridge6 : (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogY) = N3.frac (455108995344681225025) (326142757435274206202689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F03LogY ^ 2) = (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogY) := pow_two q11EdgeS003G017082F03LogY
  have hBridge8 : (q11EdgeS003G017082F03LogY ^ 2) = N3.frac (455108995344681225025) (326142757435274206202689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F03LogH0 = N3.frac (2558433066009984005206388420598694657555034506807821410926120411494471333959666858382391503875203351608345443066849847932) (2557242585798465538854575613404280257179233259353738725646756662289970836775406264366005512028905826473039340766834567157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F03LogH1 = N3.frac (2615813406669416811603941386806525815817981719351110205841466153964460138543402411811418238092231) (7840868845005616900470859716765999754785263384407475224722681341845550780355836678343298184229813) := rfl
  have hInt19 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7840868845005616900470859716765999754785263384407475224722681341845550780355836678343298184229813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2557242585798465538854575613404280257179233259353738725646756662289970836775406264366005512028905826473039340766834567157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (455108995344681225025 : Int) * (2615813406669416811603941386806525815817981719351110205841466153964460138543402411811418238092231 : Int) * (2557242585798465538854575613404280257179233259353738725646756662289970836775406264366005512028905826473039340766834567157 : Int) = (1190480211518466351812807194414400375801247454082685279363749204500497184260594016385991846297525135306102300015280775 : Int) * 326142757435274206202689 * 7840868845005616900470859716765999754785263384407475224722681341845550780355836678343298184229813 := rfl
  have hBridge23 : ((q11EdgeS003G017082F03LogY ^ 2) * q11EdgeS003G017082F03LogH1) = N3.frac (1190480211518466351812807194414400375801247454082685279363749204500497184260594016385991846297525135306102300015280775) (2557242585798465538854575613404280257179233259353738725646756662289970836775406264366005512028905826473039340766834567157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2557242585798465538854575613404280257179233259353738725646756662289970836775406264366005512028905826473039340766834567157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2557242585798465538854575613404280257179233259353738725646756662289970836775406264366005512028905826473039340766834567157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2557242585798465538854575613404280257179233259353738725646756662289970836775406264366005512028905826473039340766834567157 + (1190480211518466351812807194414400375801247454082685279363749204500497184260594016385991846297525135306102300015280775 : Int) * 1) * (2557242585798465538854575613404280257179233259353738725646756662289970836775406264366005512028905826473039340766834567157 : Int) = (2558433066009984005206388420598694657555034506807821410926120411494471333959666858382391503875203351608345443066849847932 : Int) * 1 * 2557242585798465538854575613404280257179233259353738725646756662289970836775406264366005512028905826473039340766834567157 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082F03LogY ^ 2) * q11EdgeS003G017082F03LogH1)) = N3.frac (2558433066009984005206388420598694657555034506807821410926120411494471333959666858382391503875203351608345443066849847932) (2557242585798465538854575613404280257179233259353738725646756662289970836775406264366005512028905826473039340766834567157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2557242585798465538854575613404280257179233259353738725646756662289970836775406264366005512028905826473039340766834567157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2557242585798465538854575613404280257179233259353738725646756662289970836775406264366005512028905826473039340766834567157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2558433066009984005206388420598694657555034506807821410926120411494471333959666858382391503875203351608345443066849847932 : Int) * 2557242585798465538854575613404280257179233259353738725646756662289970836775406264366005512028905826473039340766834567157 = (2558433066009984005206388420598694657555034506807821410926120411494471333959666858382391503875203351608345443066849847932 : Int) * 2557242585798465538854575613404280257179233259353738725646756662289970836775406264366005512028905826473039340766834567157 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082F03LogY ^ 2) * q11EdgeS003G017082F03LogH1)) = q11EdgeS003G017082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F03LogY ^ 2) 0 5 q11EdgeS003G017082F03LogH1 q11EdgeS003G017082F03LogH0 q11EdgeS003G017082F03LogH1_exact hBridge32
theorem q11EdgeS003G017082F03LogP0_exact : (q11EdgeS003G017082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G017082F03LogP0 := by
  have hBridge1 : q11EdgeS003G017082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G017082F03LogP1_exact : (q11EdgeS003G017082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G017082F03LogP1 := by
  have hBridge1 : q11EdgeS003G017082F03LogP1 = N3.frac (455108995344681225025) (326142757435274206202689) := rfl
  have hBridge2 : q11EdgeS003G017082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082F03LogY = N3.frac (21333283745) (571089097633) := rfl
  have hInt4 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21333283745 : Int) * (21333283745 : Int) * (326142757435274206202689 : Int) = (455108995344681225025 : Int) * 571089097633 * 571089097633 := rfl
  have hBridge8 : (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogY) = N3.frac (455108995344681225025) (326142757435274206202689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F03LogY ^ 2) = (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogY) := pow_two q11EdgeS003G017082F03LogY
  have hBridge10 : (q11EdgeS003G017082F03LogY ^ 2) = N3.frac (455108995344681225025) (326142757435274206202689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (455108995344681225025 : Int) * (326142757435274206202689 : Int) = (455108995344681225025 : Int) * 1 * 326142757435274206202689 := rfl
  have hBridge15 : (q11EdgeS003G017082F03LogP0 * (q11EdgeS003G017082F03LogY ^ 2)) = N3.frac (455108995344681225025) (326142757435274206202689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (455108995344681225025 : Int) * 326142757435274206202689 = (455108995344681225025 : Int) * 326142757435274206202689 := rfl
  have hBridge19 : (q11EdgeS003G017082F03LogP0 * (q11EdgeS003G017082F03LogY ^ 2)) = q11EdgeS003G017082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F03LogY ^ 2) 0 q11EdgeS003G017082F03LogP0 q11EdgeS003G017082F03LogP1 q11EdgeS003G017082F03LogP0_exact hBridge19
theorem q11EdgeS003G017082F03LogP2_exact : (q11EdgeS003G017082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G017082F03LogP2 := by
  have hBridge1 : q11EdgeS003G017082F03LogP2 = N3.frac (207124197643645076951798346634734686250625) (106369098227484108513326617132527023120950830721) := rfl
  have hBridge2 : q11EdgeS003G017082F03LogP1 = N3.frac (455108995344681225025) (326142757435274206202689) := rfl
  have hBridge3 : q11EdgeS003G017082F03LogY = N3.frac (21333283745) (571089097633) := rfl
  have hInt4 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21333283745 : Int) * (21333283745 : Int) * (326142757435274206202689 : Int) = (455108995344681225025 : Int) * 571089097633 * 571089097633 := rfl
  have hBridge8 : (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogY) = N3.frac (455108995344681225025) (326142757435274206202689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F03LogY ^ 2) = (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogY) := pow_two q11EdgeS003G017082F03LogY
  have hBridge10 : (q11EdgeS003G017082F03LogY ^ 2) = N3.frac (455108995344681225025) (326142757435274206202689) := hBridge9.trans hBridge8
  have hInt11 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (106369098227484108513326617132527023120950830721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (455108995344681225025 : Int) * (455108995344681225025 : Int) * (106369098227484108513326617132527023120950830721 : Int) = (207124197643645076951798346634734686250625 : Int) * 326142757435274206202689 * 326142757435274206202689 := rfl
  have hBridge15 : (q11EdgeS003G017082F03LogP1 * (q11EdgeS003G017082F03LogY ^ 2)) = N3.frac (207124197643645076951798346634734686250625) (106369098227484108513326617132527023120950830721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (106369098227484108513326617132527023120950830721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (106369098227484108513326617132527023120950830721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (207124197643645076951798346634734686250625 : Int) * 106369098227484108513326617132527023120950830721 = (207124197643645076951798346634734686250625 : Int) * 106369098227484108513326617132527023120950830721 := rfl
  have hBridge19 : (q11EdgeS003G017082F03LogP1 * (q11EdgeS003G017082F03LogY ^ 2)) = q11EdgeS003G017082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F03LogY ^ 2) 1 q11EdgeS003G017082F03LogP1 q11EdgeS003G017082F03LogP2 q11EdgeS003G017082F03LogP1_exact hBridge19
theorem q11EdgeS003G017082F03LogP3_exact : (q11EdgeS003G017082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G017082F03LogP3 := by
  have hBridge1 : q11EdgeS003G017082F03LogP3 = N3.frac (94264085501172501284362412509651982145992199744599449171890625) (34691511001815205119687513014472407859154003855277522393486085454008769) := rfl
  have hBridge2 : q11EdgeS003G017082F03LogP2 = N3.frac (207124197643645076951798346634734686250625) (106369098227484108513326617132527023120950830721) := rfl
  have hBridge3 : q11EdgeS003G017082F03LogY = N3.frac (21333283745) (571089097633) := rfl
  have hInt4 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21333283745 : Int) * (21333283745 : Int) * (326142757435274206202689 : Int) = (455108995344681225025 : Int) * 571089097633 * 571089097633 := rfl
  have hBridge8 : (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogY) = N3.frac (455108995344681225025) (326142757435274206202689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F03LogY ^ 2) = (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogY) := pow_two q11EdgeS003G017082F03LogY
  have hBridge10 : (q11EdgeS003G017082F03LogY ^ 2) = N3.frac (455108995344681225025) (326142757435274206202689) := hBridge9.trans hBridge8
  have hInt11 : (106369098227484108513326617132527023120950830721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34691511001815205119687513014472407859154003855277522393486085454008769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (207124197643645076951798346634734686250625 : Int) * (455108995344681225025 : Int) * (34691511001815205119687513014472407859154003855277522393486085454008769 : Int) = (94264085501172501284362412509651982145992199744599449171890625 : Int) * 106369098227484108513326617132527023120950830721 * 326142757435274206202689 := rfl
  have hBridge15 : (q11EdgeS003G017082F03LogP2 * (q11EdgeS003G017082F03LogY ^ 2)) = N3.frac (94264085501172501284362412509651982145992199744599449171890625) (34691511001815205119687513014472407859154003855277522393486085454008769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34691511001815205119687513014472407859154003855277522393486085454008769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34691511001815205119687513014472407859154003855277522393486085454008769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94264085501172501284362412509651982145992199744599449171890625 : Int) * 34691511001815205119687513014472407859154003855277522393486085454008769 = (94264085501172501284362412509651982145992199744599449171890625 : Int) * 34691511001815205119687513014472407859154003855277522393486085454008769 := rfl
  have hBridge19 : (q11EdgeS003G017082F03LogP2 * (q11EdgeS003G017082F03LogY ^ 2)) = q11EdgeS003G017082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F03LogY ^ 2) 2 q11EdgeS003G017082F03LogP2 q11EdgeS003G017082F03LogP3 q11EdgeS003G017082F03LogP2_exact hBridge19
theorem q11EdgeS003G017082F03LogP4_exact : (q11EdgeS003G017082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G017082F03LogP4 := by
  have hBridge1 : q11EdgeS003G017082F03LogP4 = N3.frac (42900433249523748847567865589580563614111683146103931792235754862179357420312890625) (11314385057728162915542366113659451305606440670140656889931719108002237778291250618099997379841) := rfl
  have hBridge2 : q11EdgeS003G017082F03LogP3 = N3.frac (94264085501172501284362412509651982145992199744599449171890625) (34691511001815205119687513014472407859154003855277522393486085454008769) := rfl
  have hBridge3 : q11EdgeS003G017082F03LogY = N3.frac (21333283745) (571089097633) := rfl
  have hInt4 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21333283745 : Int) * (21333283745 : Int) * (326142757435274206202689 : Int) = (455108995344681225025 : Int) * 571089097633 * 571089097633 := rfl
  have hBridge8 : (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogY) = N3.frac (455108995344681225025) (326142757435274206202689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F03LogY ^ 2) = (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogY) := pow_two q11EdgeS003G017082F03LogY
  have hBridge10 : (q11EdgeS003G017082F03LogY ^ 2) = N3.frac (455108995344681225025) (326142757435274206202689) := hBridge9.trans hBridge8
  have hInt11 : (34691511001815205119687513014472407859154003855277522393486085454008769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11314385057728162915542366113659451305606440670140656889931719108002237778291250618099997379841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94264085501172501284362412509651982145992199744599449171890625 : Int) * (455108995344681225025 : Int) * (11314385057728162915542366113659451305606440670140656889931719108002237778291250618099997379841 : Int) = (42900433249523748847567865589580563614111683146103931792235754862179357420312890625 : Int) * 34691511001815205119687513014472407859154003855277522393486085454008769 * 326142757435274206202689 := rfl
  have hBridge15 : (q11EdgeS003G017082F03LogP3 * (q11EdgeS003G017082F03LogY ^ 2)) = N3.frac (42900433249523748847567865589580563614111683146103931792235754862179357420312890625) (11314385057728162915542366113659451305606440670140656889931719108002237778291250618099997379841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11314385057728162915542366113659451305606440670140656889931719108002237778291250618099997379841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11314385057728162915542366113659451305606440670140656889931719108002237778291250618099997379841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42900433249523748847567865589580563614111683146103931792235754862179357420312890625 : Int) * 11314385057728162915542366113659451305606440670140656889931719108002237778291250618099997379841 = (42900433249523748847567865589580563614111683146103931792235754862179357420312890625 : Int) * 11314385057728162915542366113659451305606440670140656889931719108002237778291250618099997379841 := rfl
  have hBridge19 : (q11EdgeS003G017082F03LogP3 * (q11EdgeS003G017082F03LogY ^ 2)) = q11EdgeS003G017082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F03LogY ^ 2) 3 q11EdgeS003G017082F03LogP3 q11EdgeS003G017082F03LogP4 q11EdgeS003G017082F03LogP3_exact hBridge19
theorem q11EdgeS003G017082F03LogP5_exact : (q11EdgeS003G017082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G017082F03LogP5 := by
  have hBridge1 : q11EdgeS003G017082F03LogP5 = N3.frac (19524373076042311453198106753379216681193108476823754887476712464509674634805973194789442834423837890625) (3690104741411927184494337104479480890590524183771628752737022600707028624495535735015880969738680846281442050168592449) := rfl
  have hBridge2 : q11EdgeS003G017082F03LogP4 = N3.frac (42900433249523748847567865589580563614111683146103931792235754862179357420312890625) (11314385057728162915542366113659451305606440670140656889931719108002237778291250618099997379841) := rfl
  have hBridge3 : q11EdgeS003G017082F03LogY = N3.frac (21333283745) (571089097633) := rfl
  have hInt4 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21333283745 : Int) * (21333283745 : Int) * (326142757435274206202689 : Int) = (455108995344681225025 : Int) * 571089097633 * 571089097633 := rfl
  have hBridge8 : (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogY) = N3.frac (455108995344681225025) (326142757435274206202689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F03LogY ^ 2) = (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogY) := pow_two q11EdgeS003G017082F03LogY
  have hBridge10 : (q11EdgeS003G017082F03LogY ^ 2) = N3.frac (455108995344681225025) (326142757435274206202689) := hBridge9.trans hBridge8
  have hInt11 : (11314385057728162915542366113659451305606440670140656889931719108002237778291250618099997379841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3690104741411927184494337104479480890590524183771628752737022600707028624495535735015880969738680846281442050168592449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42900433249523748847567865589580563614111683146103931792235754862179357420312890625 : Int) * (455108995344681225025 : Int) * (3690104741411927184494337104479480890590524183771628752737022600707028624495535735015880969738680846281442050168592449 : Int) = (19524373076042311453198106753379216681193108476823754887476712464509674634805973194789442834423837890625 : Int) * 11314385057728162915542366113659451305606440670140656889931719108002237778291250618099997379841 * 326142757435274206202689 := rfl
  have hBridge15 : (q11EdgeS003G017082F03LogP4 * (q11EdgeS003G017082F03LogY ^ 2)) = N3.frac (19524373076042311453198106753379216681193108476823754887476712464509674634805973194789442834423837890625) (3690104741411927184494337104479480890590524183771628752737022600707028624495535735015880969738680846281442050168592449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3690104741411927184494337104479480890590524183771628752737022600707028624495535735015880969738680846281442050168592449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3690104741411927184494337104479480890590524183771628752737022600707028624495535735015880969738680846281442050168592449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19524373076042311453198106753379216681193108476823754887476712464509674634805973194789442834423837890625 : Int) * 3690104741411927184494337104479480890590524183771628752737022600707028624495535735015880969738680846281442050168592449 = (19524373076042311453198106753379216681193108476823754887476712464509674634805973194789442834423837890625 : Int) * 3690104741411927184494337104479480890590524183771628752737022600707028624495535735015880969738680846281442050168592449 := rfl
  have hBridge19 : (q11EdgeS003G017082F03LogP4 * (q11EdgeS003G017082F03LogY ^ 2)) = q11EdgeS003G017082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F03LogY ^ 2) 4 q11EdgeS003G017082F03LogP4 q11EdgeS003G017082F03LogP5 q11EdgeS003G017082F03LogP4_exact hBridge19
theorem q11EdgeS003G017082F03LogP6_exact : (q11EdgeS003G017082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G017082F03LogP6 := by
  have hBridge1 : q11EdgeS003G017082F03LogP6 = N3.frac (8885717815372359772637371290854039547430504963861795387345188351262775474250419969766654908951922369551680356077636962890625) (1203500935589065416757086318234965151332626696684258447246020393924765964461213055871374250728446569837470938905643279100327345082692328895361) := rfl
  have hBridge2 : q11EdgeS003G017082F03LogP5 = N3.frac (19524373076042311453198106753379216681193108476823754887476712464509674634805973194789442834423837890625) (3690104741411927184494337104479480890590524183771628752737022600707028624495535735015880969738680846281442050168592449) := rfl
  have hBridge3 : q11EdgeS003G017082F03LogY = N3.frac (21333283745) (571089097633) := rfl
  have hInt4 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21333283745 : Int) * (21333283745 : Int) * (326142757435274206202689 : Int) = (455108995344681225025 : Int) * 571089097633 * 571089097633 := rfl
  have hBridge8 : (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogY) = N3.frac (455108995344681225025) (326142757435274206202689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F03LogY ^ 2) = (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogY) := pow_two q11EdgeS003G017082F03LogY
  have hBridge10 : (q11EdgeS003G017082F03LogY ^ 2) = N3.frac (455108995344681225025) (326142757435274206202689) := hBridge9.trans hBridge8
  have hInt11 : (3690104741411927184494337104479480890590524183771628752737022600707028624495535735015880969738680846281442050168592449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1203500935589065416757086318234965151332626696684258447246020393924765964461213055871374250728446569837470938905643279100327345082692328895361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19524373076042311453198106753379216681193108476823754887476712464509674634805973194789442834423837890625 : Int) * (455108995344681225025 : Int) * (1203500935589065416757086318234965151332626696684258447246020393924765964461213055871374250728446569837470938905643279100327345082692328895361 : Int) = (8885717815372359772637371290854039547430504963861795387345188351262775474250419969766654908951922369551680356077636962890625 : Int) * 3690104741411927184494337104479480890590524183771628752737022600707028624495535735015880969738680846281442050168592449 * 326142757435274206202689 := rfl
  have hBridge15 : (q11EdgeS003G017082F03LogP5 * (q11EdgeS003G017082F03LogY ^ 2)) = N3.frac (8885717815372359772637371290854039547430504963861795387345188351262775474250419969766654908951922369551680356077636962890625) (1203500935589065416757086318234965151332626696684258447246020393924765964461213055871374250728446569837470938905643279100327345082692328895361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1203500935589065416757086318234965151332626696684258447246020393924765964461213055871374250728446569837470938905643279100327345082692328895361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1203500935589065416757086318234965151332626696684258447246020393924765964461213055871374250728446569837470938905643279100327345082692328895361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8885717815372359772637371290854039547430504963861795387345188351262775474250419969766654908951922369551680356077636962890625 : Int) * 1203500935589065416757086318234965151332626696684258447246020393924765964461213055871374250728446569837470938905643279100327345082692328895361 = (8885717815372359772637371290854039547430504963861795387345188351262775474250419969766654908951922369551680356077636962890625 : Int) * 1203500935589065416757086318234965151332626696684258447246020393924765964461213055871374250728446569837470938905643279100327345082692328895361 := rfl
  have hBridge19 : (q11EdgeS003G017082F03LogP5 * (q11EdgeS003G017082F03LogY ^ 2)) = q11EdgeS003G017082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F03LogY ^ 2) 5 q11EdgeS003G017082F03LogP5 q11EdgeS003G017082F03LogP6 q11EdgeS003G017082F03LogP5_exact hBridge19
def q11EdgeS003G017082F03LogPositive : QI := ⟨((243300040227 : Rat) / 68719476736), ((1946400321817 : Rat) / 549755813888)⟩
theorem q11EdgeS003G017082F03LogPositive_exact : logPos q11EdgeS003G017082F03LogArgument q11EdgeS003G017082F03LogK = q11EdgeS003G017082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G017082F03LogArgument q11EdgeS003G017082F03LogK q11EdgeS003G017082F03LogDown q11EdgeS003G017082F03LogUp q11EdgeS003G017082F03LogY q11EdgeS003G017082F03LogH0 q11EdgeS003G017082F03LogP6 q11EdgeS003G017082F03LogPositive
    q11EdgeS003G017082F03LogDown_exact q11EdgeS003G017082F03LogUp_exact q11EdgeS003G017082F03LogY_exact q11EdgeS003G017082F03LogH0_exact q11EdgeS003G017082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F03LogDown = N3.frac (296211190689) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G017082F03LogUp = N3.frac (1184844762757) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G017082F03LogY = N3.frac (21333283745) (571089097633) := rfl
  have hBridge7 : q11EdgeS003G017082F03LogH0 = N3.frac (2558433066009984005206388420598694657555034506807821410926120411494471333959666858382391503875203351608345443066849847932) (2557242585798465538854575613404280257179233259353738725646756662289970836775406264366005512028905826473039340766834567157) := rfl
  have hBridge8 : q11EdgeS003G017082F03LogP6 = N3.frac (8885717815372359772637371290854039547430504963861795387345188351262775474250419969766654908951922369551680356077636962890625) (1203500935589065416757086318234965151332626696684258447246020393924765964461213055871374250728446569837470938905643279100327345082692328895361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (296211190689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296211190688 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G017082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (571089097633 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 571089097632 rfl
  have hInt15 : (0 : Int) * 571089097633 ≤ (21333283745 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21333283745 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G017082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2557242585798465538854575613404280257179233259353738725646756662289970836775406264366005512028905826473039340766834567157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1460413360752325265380506687472217871292325492031148105574453616580310364559952695003757530705291955452824120121440743211483268239381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21333283745 : Int) * (2558433066009984005206388420598694657555034506807821410926120411494471333959666858382391503875203351608345443066849847932 : Int) * (1460413360752325265380506687472217871292325492031148105574453616580310364559952695003757530705291955452824120121440743211483268239381 : Int) = (54579778539781303785979441463314355906237159086997388344573169970447716466130227475544289663846980169435835446922850809243457465340 : Int) * 571089097633 * 2557242585798465538854575613404280257179233259353738725646756662289970836775406264366005512028905826473039340766834567157 := rfl
  have hBridge21 : (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogH0) = N3.frac (54579778539781303785979441463314355906237159086997388344573169970447716466130227475544289663846980169435835446922850809243457465340) (1460413360752325265380506687472217871292325492031148105574453616580310364559952695003757530705291955452824120121440743211483268239381) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1460413360752325265380506687472217871292325492031148105574453616580310364559952695003757530705291955452824120121440743211483268239381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1460413360752325265380506687472217871292325492031148105574453616580310364559952695003757530705291955452824120121440743211483268239381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (54579778539781303785979441463314355906237159086997388344573169970447716466130227475544289663846980169435835446922850809243457465340 : Int) * (1460413360752325265380506687472217871292325492031148105574453616580310364559952695003757530705291955452824120121440743211483268239381 : Int) = (109159557079562607571958882926628711812474318173994776689146339940895432932260454951088579327693960338871670893845701618486914930680 : Int) * 1 * 1460413360752325265380506687472217871292325492031148105574453616580310364559952695003757530705291955452824120121440743211483268239381 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogH0)) = N3.frac (109159557079562607571958882926628711812474318173994776689146339940895432932260454951088579327693960338871670893845701618486914930680) (1460413360752325265380506687472217871292325492031148105574453616580310364559952695003757530705291955452824120121440743211483268239381) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1203500935589065416757086318234965151332626696684258447246020393924765964461213055871374250728446569837470938905643279100327345082692328895361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (687306263306030624157611502639096521543751067641058749753487520716809789934865111106141533364140044492335393970485092792797111578189361875022965169780513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21333283745 : Int) * (8885717815372359772637371290854039547430504963861795387345188351262775474250419969766654908951922369551680356077636962890625 : Int) * (687306263306030624157611502639096521543751067641058749753487520716809789934865111106141533364140044492335393970485092792797111578189361875022965169780513 : Int) = (189561539433340073859896728738706149044786348062694651963367085357957518248411150400446370612168500472858745477746864578445738525390625 : Int) * 571089097633 * 1203500935589065416757086318234965151332626696684258447246020393924765964461213055871374250728446569837470938905643279100327345082692328895361 := rfl
  have hBridge31 : (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogP6) = N3.frac (189561539433340073859896728738706149044786348062694651963367085357957518248411150400446370612168500472858745477746864578445738525390625) (687306263306030624157611502639096521543751067641058749753487520716809789934865111106141533364140044492335393970485092792797111578189361875022965169780513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (571089097633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (21333283745 : Int) * (21333283745 : Int) * (326142757435274206202689 : Int) = (455108995344681225025 : Int) * 571089097633 * 571089097633 := rfl
  have hBridge36 : (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogY) = N3.frac (455108995344681225025) (326142757435274206202689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G017082F03LogY ^ 2) = (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogY) := pow_two q11EdgeS003G017082F03LogY
  have hBridge38 : (q11EdgeS003G017082F03LogY ^ 2) = N3.frac (455108995344681225025) (326142757435274206202689) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 326142757435274206202689 - (455108995344681225025 : Int) * 1) * (326142757435274206202689 : Int) = (325687648439929524977664 : Int) * 1 * 326142757435274206202689 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G017082F03LogY ^ 2)) = N3.frac (325687648439929524977664) (326142757435274206202689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (687306263306030624157611502639096521543751067641058749753487520716809789934865111106141533364140044492335393970485092792797111578189361875022965169780513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (326142757435274206202689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (686347176354515558844960103765770588739107462327318615765755232855911390092569430419241200823024730775612033741515417005041906426954411497135323729625088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (325687648439929524977664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (189561539433340073859896728738706149044786348062694651963367085357957518248411150400446370612168500472858745477746864578445738525390625 : Int) * 326142757435274206202689 * (686347176354515558844960103765770588739107462327318615765755232855911390092569430419241200823024730775612033741515417005041906426954411497135323729625088 : Int) = (189561539433340073859896728738706149044786348062694651963367085357957518248411150400446370612168500472858745477746864578445738525390625 : Int) * 687306263306030624157611502639096521543751067641058749753487520716809789934865111106141533364140044492335393970485092792797111578189361875022965169780513 * (325687648439929524977664 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogP6) / ((1 : Rat) - (q11EdgeS003G017082F03LogY ^ 2))) = N3.frac (189561539433340073859896728738706149044786348062694651963367085357957518248411150400446370612168500472858745477746864578445738525390625) (686347176354515558844960103765770588739107462327318615765755232855911390092569430419241200823024730775612033741515417005041906426954411497135323729625088) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (686347176354515558844960103765770588739107462327318615765755232855911390092569430419241200823024730775612033741515417005041906426954411497135323729625088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (343173588177257779422480051882885294369553731163659307882877616427955695046284715209620600411512365387806016870757708502520953213477205748567661864812544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (189561539433340073859896728738706149044786348062694651963367085357957518248411150400446370612168500472858745477746864578445738525390625 : Int) * (343173588177257779422480051882885294369553731163659307882877616427955695046284715209620600411512365387806016870757708502520953213477205748567661864812544 : Int) = (189561539433340073859896728738706149044786348062694651963367085357957518248411150400446370612168500472858745477746864578445738525390625 : Int) * 1 * 686347176354515558844960103765770588739107462327318615765755232855911390092569430419241200823024730775612033741515417005041906426954411497135323729625088 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogP6) / ((1 : Rat) - (q11EdgeS003G017082F03LogY ^ 2)))) = N3.frac (189561539433340073859896728738706149044786348062694651963367085357957518248411150400446370612168500472858745477746864578445738525390625) (343173588177257779422480051882885294369553731163659307882877616427955695046284715209620600411512365387806016870757708502520953213477205748567661864812544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G017082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G017082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G017082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G017082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1184844762757 : Int) * 274877906944 - (296211190689 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G017082F03LogUp - q11EdgeS003G017082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1184844762756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (296211190689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1184844762756 : Int) = (1 : Int) * 1099511627776 * (296211190689 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G017082F03LogUp - q11EdgeS003G017082F03LogDown) / q11EdgeS003G017082F03LogDown) = N3.frac (1) (1184844762756) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1460413360752325265380506687472217871292325492031148105574453616580310364559952695003757530705291955452824120121440743211483268239381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (343173588177257779422480051882885294369553731163659307882877616427955695046284715209620600411512365387806016870757708502520953213477205748567661864812544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8808122096549616338510321331660722555485212433200588902327192154984196172854641023713595410562150711620354433016114518231371132479248280879903321196855296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((109159557079562607571958882926628711812474318173994776689146339940895432932260454951088579327693960338871670893845701618486914930680 : Int) * 343173588177257779422480051882885294369553731163659307882877616427955695046284715209620600411512365387806016870757708502520953213477205748567661864812544 - (189561539433340073859896728738706149044786348062694651963367085357957518248411150400446370612168500472858745477746864578445738525390625 : Int) * 1460413360752325265380506687472217871292325492031148105574453616580310364559952695003757530705291955452824120121440743211483268239381) * (8808122096549616338510321331660722555485212433200588902327192154984196172854641023713595410562150711620354433016114518231371132479248280879903321196855296 : Int) = (658368878703463080720558573489553400599496613789256073519266356645681103666310256035920979287806299376359937188266731366840790844811852735798944424387505 : Int) * 1460413360752325265380506687472217871292325492031148105574453616580310364559952695003757530705291955452824120121440743211483268239381 * 343173588177257779422480051882885294369553731163659307882877616427955695046284715209620600411512365387806016870757708502520953213477205748567661864812544 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogP6) / ((1 : Rat) - (q11EdgeS003G017082F03LogY ^ 2))))) = N3.frac (658368878703463080720558573489553400599496613789256073519266356645681103666310256035920979287806299376359937188266731366840790844811852735798944424387505) (8808122096549616338510321331660722555485212433200588902327192154984196172854641023713595410562150711620354433016114518231371132479248280879903321196855296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G017082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (8808122096549616338510321331660722555485212433200588902327192154984196172854641023713595410562150711620354433016114518231371132479248280879903321196855296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (840007981924974092341453679243156676815530055351313486321181502817554108891929724093780079895224639093432849217997981856476891754078701103201229209600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((658368878703463080720558573489553400599496613789256073519266356645681103666310256035920979287806299376359937188266731366840790844811852735798944424387505 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 8808122096549616338510321331660722555485212433200588902327192154984196172854641023713595410562150711620354433016114518231371132479248280879903321196855296) * (840007981924974092341453679243156676815530055351313486321181502817554108891929724093780079895224639093432849217997981856476891754078701103201229209600000000000000000000 : Int) = (2974032770629793912887409217544644225655425368465774542411671231944451687388272176485393126743998077834457647042521533762415643042817459741195236021983511207143952124641 : Int) * 8808122096549616338510321331660722555485212433200588902327192154984196172854641023713595410562150711620354433016114518231371132479248280879903321196855296 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogP6) / ((1 : Rat) - (q11EdgeS003G017082F03LogY ^ 2))))) + ((q11EdgeS003G017082F03LogK : Rat) * L2.lo)) = N3.frac (2974032770629793912887409217544644225655425368465774542411671231944451687388272176485393126743998077834457647042521533762415643042817459741195236021983511207143952124641) (840007981924974092341453679243156676815530055351313486321181502817554108891929724093780079895224639093432849217997981856476891754078701103201229209600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1460413360752325265380506687472217871292325492031148105574453616580310364559952695003757530705291955452824120121440743211483268239381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (343173588177257779422480051882885294369553731163659307882877616427955695046284715209620600411512365387806016870757708502520953213477205748567661864812544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (26424366289648849015530963994982167666455637299601766706981576464952588518563923071140786231686452134861063299048343554694113397437744842639709963590565888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((109159557079562607571958882926628711812474318173994776689146339940895432932260454951088579327693960338871670893845701618486914930680 : Int) * 343173588177257779422480051882885294369553731163659307882877616427955695046284715209620600411512365387806016870757708502520953213477205748567661864812544 + (189561539433340073859896728738706149044786348062694651963367085357957518248411150400446370612168500472858745477746864578445738525390625 : Int) * 1460413360752325265380506687472217871292325492031148105574453616580310364559952695003757530705291955452824120121440743211483268239381) * (26424366289648849015530963994982167666455637299601766706981576464952588518563923071140786231686452134861063299048343554694113397437744842639709963590565888 : Int) = (1975106636110389271354152793203031576222586067128515173454896671592019713357461913233220748118736059797820885838749266920769176107452703288040566183318765 : Int) * 1460413360752325265380506687472217871292325492031148105574453616580310364559952695003757530705291955452824120121440743211483268239381 * 343173588177257779422480051882885294369553731163659307882877616427955695046284715209620600411512365387806016870757708502520953213477205748567661864812544 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogP6) / ((1 : Rat) - (q11EdgeS003G017082F03LogY ^ 2))))) = N3.frac (1975106636110389271354152793203031576222586067128515173454896671592019713357461913233220748118736059797820885838749266920769176107452703288040566183318765) (26424366289648849015530963994982167666455637299601766706981576464952588518563923071140786231686452134861063299048343554694113397437744842639709963590565888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (26424366289648849015530963994982167666455637299601766706981576464952588518563923071140786231686452134861063299048343554694113397437744842639709963590565888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1184844762756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (8808122096549616338510321331660722555485212433200588902327192154984196172854641023713595410562150711620354433016114518231371132479248280879903321196855296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1975106636110389271354152793203031576222586067128515173454896671592019713357461913233220748118736059797820885838749266920769176107452703288040566183318765 : Int) * 1184844762756 + (1 : Int) * 26424366289648849015530963994982167666455637299601766706981576464952588518563923071140786231686452134861063299048343554694113397437744842639709963590565888) * (8808122096549616338510321331660722555485212433200588902327192154984196172854641023713595410562150711620354433016114518231371132479248280879903321196855296 : Int) = (658368878710897078745396337847841692481427911165252939589037722799443173876228171223891164047102480604006007591051851600862689565293425124149032454331471 : Int) * 26424366289648849015530963994982167666455637299601766706981576464952588518563923071140786231686452134861063299048343554694113397437744842639709963590565888 * 1184844762756 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogP6) / ((1 : Rat) - (q11EdgeS003G017082F03LogY ^ 2))))) + ((q11EdgeS003G017082F03LogUp - q11EdgeS003G017082F03LogDown) / q11EdgeS003G017082F03LogDown)) = N3.frac (658368878710897078745396337847841692481427911165252939589037722799443173876228171223891164047102480604006007591051851600862689565293425124149032454331471) (8808122096549616338510321331660722555485212433200588902327192154984196172854641023713595410562150711620354433016114518231371132479248280879903321196855296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G017082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (8808122096549616338510321331660722555485212433200588902327192154984196172854641023713595410562150711620354433016114518231371132479248280879903321196855296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (840007981924974092341453679243156676815530055351313486321181502817554108891929724093780079895224639093432849217997981856476891754078701103201229209600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((658368878710897078745396337847841692481427911165252939589037722799443173876228171223891164047102480604006007591051851600862689565293425124149032454331471 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 8808122096549616338510321331660722555485212433200588902327192154984196172854641023713595410562150711620354433016114518231371132479248280879903321196855296) * (840007981924974092341453679243156676815530055351313486321181502817554108891929724093780079895224639093432849217997981856476891754078701103201229209600000000000000000000 : Int) = (2974032770630502874190059514217564106863319016998098425358372036494600175883293412520062160330840556238141695452517172971411812217542243159803610016080286968214157489439 : Int) * 8808122096549616338510321331660722555485212433200588902327192154984196172854641023713595410562150711620354433016114518231371132479248280879903321196855296 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogP6) / ((1 : Rat) - (q11EdgeS003G017082F03LogY ^ 2))))) + ((q11EdgeS003G017082F03LogUp - q11EdgeS003G017082F03LogDown) / q11EdgeS003G017082F03LogDown)) + ((q11EdgeS003G017082F03LogK : Rat) * L2.hi)) = N3.frac (2974032770630502874190059514217564106863319016998098425358372036494600175883293412520062160330840556238141695452517172971411812217542243159803610016080286968214157489439) (840007981924974092341453679243156676815530055351313486321181502817554108891929724093780079895224639093432849217997981856476891754078701103201229209600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (840007981924974092341453679243156676815530055351313486321181502817554108891929724093780079895224639093432849217997981856476891754078701103201229209600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3892800643632 : Int) * 840007981924974092341453679243156676815530055351313486321181502817554108891929724093780079895224639093432849217997981856476891754078701103201229209600000000000000000000 ≤ (2974032770629793912887409217544644225655425368465774542411671231944451687388272176485393126743998077834457647042521533762415643042817459741195236021983511207143952124641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 775380840515768525663480362282195762654621443981002892927667849578786616805674529584747211839368141659572225275462863681633709550628119603162694331585520517839549628416 rfl
  have hInt114 : (2974032770629793912887409217544644225655425368465774542411671231944451687388272176485393126743998077834457647042521533762415643042817459741195236021983511207143952124641 : Int) * 1099511627776 < ((3892800643632 : Int)+1) * 840007981924974092341453679243156676815530055351313486321181502817554108891929724093780079895224639093432849217997981856476891754078701103201229209600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64627141409205566677973316960960914160908611370310593393513653238767492086255194509032868055856497433860623942535118174843182203450581500038534878014479482160450371583 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogP6) / ((1 : Rat) - (q11EdgeS003G017082F03LogY ^ 2))))) + ((q11EdgeS003G017082F03LogK : Rat) * L2.lo))) = N3.frac (3892800643632) 1099511627776 := root129_rdn_cert (3892800643632 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (840007981924974092341453679243156676815530055351313486321181502817554108891929724093780079895224639093432849217997981856476891754078701103201229209600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3892800643634 : Int)-1) * 840007981924974092341453679243156676815530055351313486321181502817554108891929724093780079895224639093432849217997981856476891754078701103201229209600000000000000000000 < (2974032770630502874190059514217564106863319016998098425358372036494600175883293412520062160330840556238141695452517172971411812217542243159803610016080286968214157489439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 714884054498015511053482328762737643906157279397578466389078354428040212080201493980956417680917605046029271802451914075077991199696717413893997049548272981496419057663 rfl
  have hInt118 : (2974032770630502874190059514217564106863319016998098425358372036494600175883293412520062160330840556238141695452517172971411812217542243159803610016080286968214157489439 : Int) * 1099511627776 ≤ (3892800643634 : Int) * 840007981924974092341453679243156676815530055351313486321181502817554108891929724093780079895224639093432849217997981856476891754078701103201229209600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125123927426958581287971350480419032909372775953735019932103148389513896811728230112823662214307034047403577415546067781398900554381983689307232160051727018503580942336 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogP6) / ((1 : Rat) - (q11EdgeS003G017082F03LogY ^ 2))))) + ((q11EdgeS003G017082F03LogUp - q11EdgeS003G017082F03LogDown) / q11EdgeS003G017082F03LogDown)) + ((q11EdgeS003G017082F03LogK : Rat) * L2.hi))) = N3.frac (3892800643634) 1099511627776 := root129_rup_cert (3892800643634 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G017082F03LogPositive.lo = N3.frac (243300040227) (68719476736) := rfl
  have hBridge121 : q11EdgeS003G017082F03LogPositive.hi = N3.frac (1946400321817) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3892800643632 : Int) * 68719476736 = (243300040227 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogP6) / ((1 : Rat) - (q11EdgeS003G017082F03LogY ^ 2))))) + ((q11EdgeS003G017082F03LogK : Rat) * L2.lo))) = q11EdgeS003G017082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3892800643634 : Int) * 549755813888 = (1946400321817 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082F03LogY * q11EdgeS003G017082F03LogP6) / ((1 : Rat) - (q11EdgeS003G017082F03LogY ^ 2))))) + ((q11EdgeS003G017082F03LogUp - q11EdgeS003G017082F03LogDown) / q11EdgeS003G017082F03LogDown)) + ((q11EdgeS003G017082F03LogK : Rat) * L2.hi))) = q11EdgeS003G017082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G017082F03LogValue : QI := ⟨((243300040227 : Rat) / 68719476736), ((1946400321817 : Rat) / 549755813888)⟩
theorem q11EdgeS003G017082F03LogValue_exact : logI q11EdgeS003G017082F03LogArgument = q11EdgeS003G017082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G017082F03LogArgument q11EdgeS003G017082F03LogK q11EdgeS003G017082F03LogPositive q11EdgeS003G017082F03LogValue q11EdgeS003G017082F03LogK_exact q11EdgeS003G017082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F03LogArgument = N3.frac (890574117289775728508979872177836405727143881) (25826078343134631049929012346377372025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25826078343134631049929012346377372025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25826078343134631049929012346377372024999999 rfl
  have hInt7 : (0 : Int) * 25826078343134631049929012346377372025000000 < (890574117289775728508979872177836405727143881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 890574117289775728508979872177836405727143880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G017082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082F03LogPositive.lo = N3.frac (243300040227) (68719476736) := rfl
  have hBridge10 : q11EdgeS003G017082F03LogPositive.hi = N3.frac (1946400321817) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G017082F03LogValue.lo = N3.frac (243300040227) (68719476736) := rfl
  have hBridge12 : q11EdgeS003G017082F03LogValue.hi = N3.frac (1946400321817) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (243300040227 : Int) * 68719476736 = (243300040227 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS003G017082F03LogPositive.lo = q11EdgeS003G017082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1946400321817 : Int) * 549755813888 = (1946400321817 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G017082F03LogPositive.hi = q11EdgeS003G017082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G017082F03AtanMagnitude : Rat := ((431977837772865327161 : Rat) / 21242715550000000000)
def q11EdgeS003G017082F03AtanReduced : Rat := ((21242715550000000000 : Rat) / 431977837772865327161)
def q11EdgeS003G017082F03AtanRatio : Rat := ((21242715550000000000 : Rat) / 431977837772865327161)
def q11EdgeS003G017082F03AtanDown : Rat := ((27034503521 : Rat) / 549755813888)
def q11EdgeS003G017082F03AtanUp : Rat := ((54069007043 : Rat) / 1099511627776)
def q11EdgeS003G017082F03AtanIndex : Nat := 0
theorem q11EdgeS003G017082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G017082F03AtanArgument = q11EdgeS003G017082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G017082F03AtanArgument = N3.frac (431977837772865327161) (21242715550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21242715550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21242715549999999999 rfl
  have hInt5 : (0 : Int) * 21242715550000000000 ≤ (431977837772865327161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 431977837772865327161 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G017082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G017082F03AtanMagnitude = N3.frac (431977837772865327161) (21242715550000000000) := rfl
  have hInt8 : (21242715550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21242715550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (431977837772865327161 : Int) * 21242715550000000000 = (431977837772865327161 : Int) * 21242715550000000000 := rfl
  have hBridge11 : q11EdgeS003G017082F03AtanArgument = q11EdgeS003G017082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G017082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G017082F03AtanMagnitude = q11EdgeS003G017082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G017082F03AtanMagnitude = N3.frac (431977837772865327161) (21242715550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21242715550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21242715549999999999 rfl
  have hInt5 : (1 : Int) * 21242715550000000000 < (431977837772865327161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 410735122222865327160 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G017082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (21242715550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (431977837772865327161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (431977837772865327161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 21242715550000000000 * (431977837772865327161 : Int) = (21242715550000000000 : Int) * 1 * (431977837772865327161 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G017082F03AtanMagnitude) = N3.frac (21242715550000000000) (431977837772865327161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G017082F03AtanReduced = N3.frac (21242715550000000000) (431977837772865327161) := rfl
  have hInt14 : (431977837772865327161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (431977837772865327161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (21242715550000000000 : Int) * 431977837772865327161 = (21242715550000000000 : Int) * 431977837772865327161 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G017082F03AtanMagnitude) = q11EdgeS003G017082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G017082F03AtanIndex_exact : atIdx q11EdgeS003G017082F03AtanReduced = q11EdgeS003G017082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G017082F03AtanReduced = N3.frac (21242715550000000000) (431977837772865327161) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (431977837772865327161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 431977837772865327160 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (21242715550000000000 : Int) * 8 < (1 : Int) * 431977837772865327161 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 262036113372865327160 rfl
  have hBridge13 : q11EdgeS003G017082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G017082F03AtanIndex]
theorem q11EdgeS003G017082F03AtanRatio_exact : (q11EdgeS003G017082F03AtanReduced - (q11EdgeS003G017082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G017082F03AtanReduced * ((q11EdgeS003G017082F03AtanIndex : Rat) / 4)) = q11EdgeS003G017082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G017082F03AtanReduced = N3.frac (21242715550000000000) (431977837772865327161) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G017082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G017082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G017082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G017082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (431977837772865327161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (431977837772865327161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21242715550000000000 : Int) * 1 - (0 : Int) * 431977837772865327161) * (431977837772865327161 : Int) = (21242715550000000000 : Int) * 431977837772865327161 * 1 := rfl
  have hBridge16 : (q11EdgeS003G017082F03AtanReduced - ((q11EdgeS003G017082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (21242715550000000000) (431977837772865327161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (431977837772865327161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21242715550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 431977837772865327161 * 1 := rfl
  have hBridge22 : (q11EdgeS003G017082F03AtanReduced * ((q11EdgeS003G017082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G017082F03AtanReduced * ((q11EdgeS003G017082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (431977837772865327161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (431977837772865327161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (21242715550000000000 : Int) * 1 * (431977837772865327161 : Int) = (21242715550000000000 : Int) * 431977837772865327161 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G017082F03AtanReduced - ((q11EdgeS003G017082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082F03AtanReduced * ((q11EdgeS003G017082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (21242715550000000000) (431977837772865327161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G017082F03AtanRatio = N3.frac (21242715550000000000) (431977837772865327161) := rfl
  have hInt35 : (431977837772865327161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (431977837772865327161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (21242715550000000000 : Int) * 431977837772865327161 = (21242715550000000000 : Int) * 431977837772865327161 := rfl
  have hBridge38 : ((q11EdgeS003G017082F03AtanReduced - ((q11EdgeS003G017082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082F03AtanReduced * ((q11EdgeS003G017082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G017082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G017082F03AtanDown_exact : rdn q11EdgeS003G017082F03AtanRatio = q11EdgeS003G017082F03AtanDown := by
  have hBridge1 : q11EdgeS003G017082F03AtanRatio = N3.frac (21242715550000000000) (431977837772865327161) := rfl
  have hInt2 : 0 < (431977837772865327161 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (54069007042 : Int) * 431977837772865327161 ≤ (21242715550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 234058146014257132238 rfl
  have hInt4 : (21242715550000000000 : Int) * 1099511627776 < ((54069007042 : Int)+1) * 431977837772865327161 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197919691758608194922 rfl
  have hBridge5 : (rdn q11EdgeS003G017082F03AtanRatio) = N3.frac (54069007042) 1099511627776 := root129_rdn_cert (54069007042 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082F03AtanDown = N3.frac (27034503521) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54069007042 : Int) * 549755813888 = (27034503521 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G017082F03AtanRatio) = q11EdgeS003G017082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G017082F03AtanUp_exact : rup q11EdgeS003G017082F03AtanRatio = q11EdgeS003G017082F03AtanUp := by
  have hBridge1 : q11EdgeS003G017082F03AtanRatio = N3.frac (21242715550000000000) (431977837772865327161) := rfl
  have hInt2 : 0 < (431977837772865327161 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((54069007043 : Int)-1) * 431977837772865327161 < (21242715550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234058146014257132237 rfl
  have hInt4 : (21242715550000000000 : Int) * 1099511627776 ≤ (54069007043 : Int) * 431977837772865327161 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 197919691758608194923 rfl
  have hBridge5 : (rup q11EdgeS003G017082F03AtanRatio) = N3.frac (54069007043) 1099511627776 := root129_rup_cert (54069007043 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082F03AtanUp = N3.frac (54069007043) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54069007043 : Int) * 1099511627776 = (54069007043 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G017082F03AtanRatio) = q11EdgeS003G017082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G017082F03AtanH0 : Rat := ((8730755775776146229401509356718234931907650439126242775661201242494065015490855348483992709307495052680322737535803361157 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G017082F03AtanH1 : Rat := ((9623014231806210425965379639170686108374853057341792435852820383875045241485989884889207283751483 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G017082F03AtanH2 : Rat := ((19098656720839219628327481833246178368360450623290794625822193039279526917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G017082F03AtanH3 : Rat := ((9026066487445513256464990294818385079695431623359 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G017082F03AtanH4 : Rat := ((3317968224514587577865015 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G017082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082F03AtanP1 : Rat := ((730864380626961397441 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G017082F03AtanP2 : Rat := ((534162742869231906442380697041171561348481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G017082F03AtanP3 : Rat := ((390400522221120018108439767852383260222446106021651510142637121 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G017082F03AtanP4 : Rat := ((285329835869581161913863183456222645333764571592308956683105666806385734619121007361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G017082F03AtanP5 : Rat := ((208537413767213989390259001678442568394416038648465252061455593654796355030046138949164179834132207563201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G017082F03AtanP6 : Rat := ((152412567750523225037262738358535218320438390753890893651624703736425177055671928016385626630955972166458370123750768287168641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G017082F03AtanH6_exact : hsum (-q11EdgeS003G017082F03AtanDown ^ 2) 6 0 = q11EdgeS003G017082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G017082F03AtanDown = N3.frac (27034503521) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27034503521 : Int) * (27034503521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (730864380626961397441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanDown) = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F03AtanDown ^ 2) = (q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanDown) := pow_two q11EdgeS003G017082F03AtanDown
  have hBridge8 : (q11EdgeS003G017082F03AtanDown ^ 2) = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F03AtanDown ^ 2)) = N3.frac (-730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G017082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G017082F03AtanH5_exact : hsum (-q11EdgeS003G017082F03AtanDown ^ 2) 5 1 = q11EdgeS003G017082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G017082F03AtanDown = N3.frac (27034503521) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27034503521 : Int) * (27034503521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (730864380626961397441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanDown) = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F03AtanDown ^ 2) = (q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanDown) := pow_two q11EdgeS003G017082F03AtanDown
  have hBridge8 : (q11EdgeS003G017082F03AtanDown ^ 2) = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F03AtanDown ^ 2)) = N3.frac (-730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-730864380626961397441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F03AtanDown ^ 2)) * q11EdgeS003G017082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082F03AtanDown ^ 2)) * q11EdgeS003G017082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082F03AtanDown ^ 2)) * q11EdgeS003G017082F03AtanH6)) = q11EdgeS003G017082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F03AtanDown ^ 2) 5 0 q11EdgeS003G017082F03AtanH6 q11EdgeS003G017082F03AtanH5 q11EdgeS003G017082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_36ad6973b50d6822 : q11EdgeS003G017082F03AtanH4 = N3.frac (3317968224514587577865015) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G017082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F03AtanH4_exact : hsum (-q11EdgeS003G017082F03AtanDown ^ 2) 4 2 = q11EdgeS003G017082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G017082F03AtanDown = N3.frac (27034503521) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27034503521 : Int) * (27034503521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (730864380626961397441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanDown) = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F03AtanDown ^ 2) = (q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanDown) := pow_two q11EdgeS003G017082F03AtanDown
  have hBridge8 : (q11EdgeS003G017082F03AtanDown ^ 2) = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F03AtanDown ^ 2)) = N3.frac (-730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F03AtanH4 = N3.frac (3317968224514587577865015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_36ad6973b50d6822
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-730864380626961397441 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-730864380626961397441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F03AtanDown ^ 2)) * q11EdgeS003G017082F03AtanH5) = N3.frac (-730864380626961397441) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-730864380626961397441 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3317968224514587577865015 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082F03AtanDown ^ 2)) * q11EdgeS003G017082F03AtanH5)) = N3.frac (3317968224514587577865015) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3317968224514587577865015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3317968224514587577865015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082F03AtanDown ^ 2)) * q11EdgeS003G017082F03AtanH5)) = q11EdgeS003G017082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F03AtanDown ^ 2) 4 1 q11EdgeS003G017082F03AtanH5 q11EdgeS003G017082F03AtanH4 q11EdgeS003G017082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9032d66540be1c03 : q11EdgeS003G017082F03AtanH3 = N3.frac (9026066487445513256464990294818385079695431623359) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G017082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F03AtanH3_exact : hsum (-q11EdgeS003G017082F03AtanDown ^ 2) 3 3 = q11EdgeS003G017082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G017082F03AtanDown = N3.frac (27034503521) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27034503521 : Int) * (27034503521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (730864380626961397441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanDown) = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F03AtanDown ^ 2) = (q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanDown) := pow_two q11EdgeS003G017082F03AtanDown
  have hBridge8 : (q11EdgeS003G017082F03AtanDown ^ 2) = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F03AtanDown ^ 2)) = N3.frac (-730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F03AtanH3 = N3.frac (9026066487445513256464990294818385079695431623359) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9032d66540be1c03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F03AtanH4 = N3.frac (3317968224514587577865015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_36ad6973b50d6822
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-730864380626961397441 : Int) * (3317968224514587577865015 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2424984791349792845758515373373729203664426615 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F03AtanDown ^ 2)) * q11EdgeS003G017082F03AtanH4) = N3.frac (-2424984791349792845758515373373729203664426615) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2424984791349792845758515373373729203664426615 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9026066487445513256464990294818385079695431623359 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082F03AtanDown ^ 2)) * q11EdgeS003G017082F03AtanH4)) = N3.frac (9026066487445513256464990294818385079695431623359) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9026066487445513256464990294818385079695431623359 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9026066487445513256464990294818385079695431623359 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082F03AtanDown ^ 2)) * q11EdgeS003G017082F03AtanH4)) = q11EdgeS003G017082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F03AtanDown ^ 2) 3 2 q11EdgeS003G017082F03AtanH4 q11EdgeS003G017082F03AtanH3 q11EdgeS003G017082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0336604031036b8b : q11EdgeS003G017082F03AtanH2 = N3.frac (19098656720839219628327481833246178368360450623290794625822193039279526917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G017082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F03AtanH2_exact : hsum (-q11EdgeS003G017082F03AtanDown ^ 2) 2 4 = q11EdgeS003G017082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G017082F03AtanDown = N3.frac (27034503521) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27034503521 : Int) * (27034503521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (730864380626961397441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanDown) = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F03AtanDown ^ 2) = (q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanDown) := pow_two q11EdgeS003G017082F03AtanDown
  have hBridge8 : (q11EdgeS003G017082F03AtanDown ^ 2) = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F03AtanDown ^ 2)) = N3.frac (-730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F03AtanH2 = N3.frac (19098656720839219628327481833246178368360450623290794625822193039279526917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0336604031036b8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F03AtanH3 = N3.frac (9026066487445513256464990294818385079695431623359) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9032d66540be1c03
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-730864380626961397441 : Int) * (9026066487445513256464990294818385079695431623359 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-6596830492844638088332283397147237166804689513103381017664821818424319 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F03AtanDown ^ 2)) * q11EdgeS003G017082F03AtanH3) = N3.frac (-6596830492844638088332283397147237166804689513103381017664821818424319) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-6596830492844638088332283397147237166804689513103381017664821818424319 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19098656720839219628327481833246178368360450623290794625822193039279526917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082F03AtanDown ^ 2)) * q11EdgeS003G017082F03AtanH3)) = N3.frac (19098656720839219628327481833246178368360450623290794625822193039279526917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19098656720839219628327481833246178368360450623290794625822193039279526917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19098656720839219628327481833246178368360450623290794625822193039279526917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082F03AtanDown ^ 2)) * q11EdgeS003G017082F03AtanH3)) = q11EdgeS003G017082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F03AtanDown ^ 2) 2 3 q11EdgeS003G017082F03AtanH3 q11EdgeS003G017082F03AtanH2 q11EdgeS003G017082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d8863b436d6feae8 : q11EdgeS003G017082F03AtanH1 = N3.frac (9623014231806210425965379639170686108374853057341792435852820383875045241485989884889207283751483) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G017082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F03AtanH1_exact : hsum (-q11EdgeS003G017082F03AtanDown ^ 2) 1 5 = q11EdgeS003G017082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G017082F03AtanDown = N3.frac (27034503521) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27034503521 : Int) * (27034503521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (730864380626961397441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanDown) = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F03AtanDown ^ 2) = (q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanDown) := pow_two q11EdgeS003G017082F03AtanDown
  have hBridge8 : (q11EdgeS003G017082F03AtanDown ^ 2) = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F03AtanDown ^ 2)) = N3.frac (-730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F03AtanH1 = N3.frac (9623014231806210425965379639170686108374853057341792435852820383875045241485989884889207283751483) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d8863b436d6feae8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F03AtanH2 = N3.frac (19098656720839219628327481833246178368360450623290794625822193039279526917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0336604031036b8b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-730864380626961397441 : Int) * (19098656720839219628327481833246178368360450623290794625822193039279526917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-13958527915083109840284699211472846180317736884512053556683745166610161938384471659703694419397 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F03AtanDown ^ 2)) * q11EdgeS003G017082F03AtanH2) = N3.frac (-13958527915083109840284699211472846180317736884512053556683745166610161938384471659703694419397) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-13958527915083109840284699211472846180317736884512053556683745166610161938384471659703694419397 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9623014231806210425965379639170686108374853057341792435852820383875045241485989884889207283751483 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082F03AtanDown ^ 2)) * q11EdgeS003G017082F03AtanH2)) = N3.frac (9623014231806210425965379639170686108374853057341792435852820383875045241485989884889207283751483) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9623014231806210425965379639170686108374853057341792435852820383875045241485989884889207283751483 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9623014231806210425965379639170686108374853057341792435852820383875045241485989884889207283751483 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082F03AtanDown ^ 2)) * q11EdgeS003G017082F03AtanH2)) = q11EdgeS003G017082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F03AtanDown ^ 2) 1 4 q11EdgeS003G017082F03AtanH2 q11EdgeS003G017082F03AtanH1 q11EdgeS003G017082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5d77dfad47d7c162 : q11EdgeS003G017082F03AtanH0 = N3.frac (8730755775776146229401509356718234931907650439126242775661201242494065015490855348483992709307495052680322737535803361157) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G017082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F03AtanH0_exact : hsum (-q11EdgeS003G017082F03AtanDown ^ 2) 0 6 = q11EdgeS003G017082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G017082F03AtanDown = N3.frac (27034503521) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27034503521 : Int) * (27034503521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (730864380626961397441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanDown) = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F03AtanDown ^ 2) = (q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanDown) := pow_two q11EdgeS003G017082F03AtanDown
  have hBridge8 : (q11EdgeS003G017082F03AtanDown ^ 2) = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F03AtanDown ^ 2)) = N3.frac (-730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F03AtanH0 = N3.frac (8730755775776146229401509356718234931907650439126242775661201242494065015490855348483992709307495052680322737535803361157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5d77dfad47d7c162
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F03AtanH1 = N3.frac (9623014231806210425965379639170686108374853057341792435852820383875045241485989884889207283751483) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d8863b436d6feae8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-730864380626961397441 : Int) * (9623014231806210425965379639170686108374853057341792435852820383875045241485989884889207283751483 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-7033118336293480713490575889612865506832541492174677423012302831466244556366076703234975375783839824955085594636155003 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F03AtanDown ^ 2)) * q11EdgeS003G017082F03AtanH1) = N3.frac (-7033118336293480713490575889612865506832541492174677423012302831466244556366076703234975375783839824955085594636155003) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-7033118336293480713490575889612865506832541492174677423012302831466244556366076703234975375783839824955085594636155003 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8730755775776146229401509356718234931907650439126242775661201242494065015490855348483992709307495052680322737535803361157 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082F03AtanDown ^ 2)) * q11EdgeS003G017082F03AtanH1)) = N3.frac (8730755775776146229401509356718234931907650439126242775661201242494065015490855348483992709307495052680322737535803361157) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8730755775776146229401509356718234931907650439126242775661201242494065015490855348483992709307495052680322737535803361157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8730755775776146229401509356718234931907650439126242775661201242494065015490855348483992709307495052680322737535803361157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082F03AtanDown ^ 2)) * q11EdgeS003G017082F03AtanH1)) = q11EdgeS003G017082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F03AtanDown ^ 2) 0 5 q11EdgeS003G017082F03AtanH1 q11EdgeS003G017082F03AtanH0 q11EdgeS003G017082F03AtanH1_exact hBridge33
theorem q11EdgeS003G017082F03AtanP0_exact : (q11EdgeS003G017082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G017082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G017082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a77ed3f8c71511d0 : q11EdgeS003G017082F03AtanP1 = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G017082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F03AtanP1_exact : (q11EdgeS003G017082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G017082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G017082F03AtanP1 = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a77ed3f8c71511d0
  have hBridge2 : q11EdgeS003G017082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082F03AtanDown = N3.frac (27034503521) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27034503521 : Int) * (27034503521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (730864380626961397441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanDown) = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F03AtanDown ^ 2) = (q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanDown) := pow_two q11EdgeS003G017082F03AtanDown
  have hBridge10 : (q11EdgeS003G017082F03AtanDown ^ 2) = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (730864380626961397441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (730864380626961397441 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F03AtanP0 * (q11EdgeS003G017082F03AtanDown ^ 2)) = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (730864380626961397441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (730864380626961397441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F03AtanP0 * (q11EdgeS003G017082F03AtanDown ^ 2)) = q11EdgeS003G017082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F03AtanDown ^ 2) 0 q11EdgeS003G017082F03AtanP0 q11EdgeS003G017082F03AtanP1 q11EdgeS003G017082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_277434f58696deab : q11EdgeS003G017082F03AtanP2 = N3.frac (534162742869231906442380697041171561348481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G017082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F03AtanP2_exact : (q11EdgeS003G017082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G017082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G017082F03AtanP2 = N3.frac (534162742869231906442380697041171561348481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_277434f58696deab
  have hBridge2 : q11EdgeS003G017082F03AtanP1 = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a77ed3f8c71511d0
  have hBridge3 : q11EdgeS003G017082F03AtanDown = N3.frac (27034503521) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27034503521 : Int) * (27034503521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (730864380626961397441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanDown) = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F03AtanDown ^ 2) = (q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanDown) := pow_two q11EdgeS003G017082F03AtanDown
  have hBridge10 : (q11EdgeS003G017082F03AtanDown ^ 2) = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (730864380626961397441 : Int) * (730864380626961397441 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (534162742869231906442380697041171561348481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F03AtanP1 * (q11EdgeS003G017082F03AtanDown ^ 2)) = N3.frac (534162742869231906442380697041171561348481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (534162742869231906442380697041171561348481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (534162742869231906442380697041171561348481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F03AtanP1 * (q11EdgeS003G017082F03AtanDown ^ 2)) = q11EdgeS003G017082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F03AtanDown ^ 2) 1 q11EdgeS003G017082F03AtanP1 q11EdgeS003G017082F03AtanP2 q11EdgeS003G017082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5bbd6b15fcecaf59 : q11EdgeS003G017082F03AtanP3 = N3.frac (390400522221120018108439767852383260222446106021651510142637121) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G017082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F03AtanP3_exact : (q11EdgeS003G017082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G017082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G017082F03AtanP3 = N3.frac (390400522221120018108439767852383260222446106021651510142637121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5bbd6b15fcecaf59
  have hBridge2 : q11EdgeS003G017082F03AtanP2 = N3.frac (534162742869231906442380697041171561348481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_277434f58696deab
  have hBridge3 : q11EdgeS003G017082F03AtanDown = N3.frac (27034503521) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27034503521 : Int) * (27034503521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (730864380626961397441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanDown) = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F03AtanDown ^ 2) = (q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanDown) := pow_two q11EdgeS003G017082F03AtanDown
  have hBridge10 : (q11EdgeS003G017082F03AtanDown ^ 2) = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (534162742869231906442380697041171561348481 : Int) * (730864380626961397441 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (390400522221120018108439767852383260222446106021651510142637121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F03AtanP2 * (q11EdgeS003G017082F03AtanDown ^ 2)) = N3.frac (390400522221120018108439767852383260222446106021651510142637121) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (390400522221120018108439767852383260222446106021651510142637121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (390400522221120018108439767852383260222446106021651510142637121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F03AtanP2 * (q11EdgeS003G017082F03AtanDown ^ 2)) = q11EdgeS003G017082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F03AtanDown ^ 2) 2 q11EdgeS003G017082F03AtanP2 q11EdgeS003G017082F03AtanP3 q11EdgeS003G017082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6a9654b7b88deceb : q11EdgeS003G017082F03AtanP4 = N3.frac (285329835869581161913863183456222645333764571592308956683105666806385734619121007361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G017082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F03AtanP4_exact : (q11EdgeS003G017082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G017082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G017082F03AtanP4 = N3.frac (285329835869581161913863183456222645333764571592308956683105666806385734619121007361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6a9654b7b88deceb
  have hBridge2 : q11EdgeS003G017082F03AtanP3 = N3.frac (390400522221120018108439767852383260222446106021651510142637121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5bbd6b15fcecaf59
  have hBridge3 : q11EdgeS003G017082F03AtanDown = N3.frac (27034503521) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27034503521 : Int) * (27034503521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (730864380626961397441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanDown) = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F03AtanDown ^ 2) = (q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanDown) := pow_two q11EdgeS003G017082F03AtanDown
  have hBridge10 : (q11EdgeS003G017082F03AtanDown ^ 2) = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (390400522221120018108439767852383260222446106021651510142637121 : Int) * (730864380626961397441 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (285329835869581161913863183456222645333764571592308956683105666806385734619121007361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F03AtanP3 * (q11EdgeS003G017082F03AtanDown ^ 2)) = N3.frac (285329835869581161913863183456222645333764571592308956683105666806385734619121007361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (285329835869581161913863183456222645333764571592308956683105666806385734619121007361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (285329835869581161913863183456222645333764571592308956683105666806385734619121007361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F03AtanP3 * (q11EdgeS003G017082F03AtanDown ^ 2)) = q11EdgeS003G017082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F03AtanDown ^ 2) 3 q11EdgeS003G017082F03AtanP3 q11EdgeS003G017082F03AtanP4 q11EdgeS003G017082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a20016b9743e22fd : q11EdgeS003G017082F03AtanP5 = N3.frac (208537413767213989390259001678442568394416038648465252061455593654796355030046138949164179834132207563201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G017082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F03AtanP5_exact : (q11EdgeS003G017082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G017082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G017082F03AtanP5 = N3.frac (208537413767213989390259001678442568394416038648465252061455593654796355030046138949164179834132207563201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a20016b9743e22fd
  have hBridge2 : q11EdgeS003G017082F03AtanP4 = N3.frac (285329835869581161913863183456222645333764571592308956683105666806385734619121007361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6a9654b7b88deceb
  have hBridge3 : q11EdgeS003G017082F03AtanDown = N3.frac (27034503521) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27034503521 : Int) * (27034503521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (730864380626961397441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanDown) = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F03AtanDown ^ 2) = (q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanDown) := pow_two q11EdgeS003G017082F03AtanDown
  have hBridge10 : (q11EdgeS003G017082F03AtanDown ^ 2) = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (285329835869581161913863183456222645333764571592308956683105666806385734619121007361 : Int) * (730864380626961397441 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (208537413767213989390259001678442568394416038648465252061455593654796355030046138949164179834132207563201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F03AtanP4 * (q11EdgeS003G017082F03AtanDown ^ 2)) = N3.frac (208537413767213989390259001678442568394416038648465252061455593654796355030046138949164179834132207563201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (208537413767213989390259001678442568394416038648465252061455593654796355030046138949164179834132207563201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (208537413767213989390259001678442568394416038648465252061455593654796355030046138949164179834132207563201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F03AtanP4 * (q11EdgeS003G017082F03AtanDown ^ 2)) = q11EdgeS003G017082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F03AtanDown ^ 2) 4 q11EdgeS003G017082F03AtanP4 q11EdgeS003G017082F03AtanP5 q11EdgeS003G017082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cdfe09413c064d42 : q11EdgeS003G017082F03AtanP6 = N3.frac (152412567750523225037262738358535218320438390753890893651624703736425177055671928016385626630955972166458370123750768287168641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G017082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F03AtanP6_exact : (q11EdgeS003G017082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G017082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G017082F03AtanP6 = N3.frac (152412567750523225037262738358535218320438390753890893651624703736425177055671928016385626630955972166458370123750768287168641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cdfe09413c064d42
  have hBridge2 : q11EdgeS003G017082F03AtanP5 = N3.frac (208537413767213989390259001678442568394416038648465252061455593654796355030046138949164179834132207563201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a20016b9743e22fd
  have hBridge3 : q11EdgeS003G017082F03AtanDown = N3.frac (27034503521) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27034503521 : Int) * (27034503521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (730864380626961397441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanDown) = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F03AtanDown ^ 2) = (q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanDown) := pow_two q11EdgeS003G017082F03AtanDown
  have hBridge10 : (q11EdgeS003G017082F03AtanDown ^ 2) = N3.frac (730864380626961397441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (208537413767213989390259001678442568394416038648465252061455593654796355030046138949164179834132207563201 : Int) * (730864380626961397441 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (152412567750523225037262738358535218320438390753890893651624703736425177055671928016385626630955972166458370123750768287168641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F03AtanP5 * (q11EdgeS003G017082F03AtanDown ^ 2)) = N3.frac (152412567750523225037262738358535218320438390753890893651624703736425177055671928016385626630955972166458370123750768287168641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (152412567750523225037262738358535218320438390753890893651624703736425177055671928016385626630955972166458370123750768287168641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (152412567750523225037262738358535218320438390753890893651624703736425177055671928016385626630955972166458370123750768287168641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F03AtanP5 * (q11EdgeS003G017082F03AtanDown ^ 2)) = q11EdgeS003G017082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F03AtanDown ^ 2) 5 q11EdgeS003G017082F03AtanP5 q11EdgeS003G017082F03AtanP6 q11EdgeS003G017082F03AtanP5_exact hBridge19
def q11EdgeS003G017082F03AtanSeries : QI := ⟨((927370447980319960371025235614394411837766611914107356786325213507348112258194461415262518159475933488786858078683830171061496961294435933194340859936858519 : Rat) / (45045 * 2 ^ 507)), ((927370447997485414151090103948859696693675691294930559548563713498836255556429259463119632799018220083308379244876248472129886528815701544945267285317820009 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G017082F03AtanShifted : QI := ⟨((927370447980319960371025235614394411837766611914107356786325213507348112258194461415262518159475933488786858078683830171061496961294435933194340859936858519 : Rat) / (45045 * 2 ^ 507)), ((927370447997485414151090103948859696693675691294930559548563713498836255556429259463119632799018220083308379244876248472129886528815701544945267285317820009 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G017082F03AtanPositive : QI := ⟨((547775019920958531498228258890511519015808073244818409625011399548380159412383820645826263051163436695473441277167810676059026894753291713259650437303720636265958733694971 : Rat) / (859165191650390625 * 2 ^ 507)), ((547775019921285936548018313049511564403040764485371820979108034035693514848733512193991144502376002468528333588337195519250934235888276099453144258846288505628900427118597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G017082F03AtanValue : QI := ⟨((1673083339725 : Rat) / 1099511627776), ((1673083339727 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7eec65d1b0b8f6ec : q11EdgeS003G017082F03AtanSeries.lo = N3.frac (927370447980319960371025235614394411837766611914107356786325213507348112258194461415262518159475933488786858078683830171061496961294435933194340859936858519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd3be01e8e09b8b5 : q11EdgeS003G017082F03AtanSeries.hi = N3.frac (927370447997485414151090103948859696693675691294930559548563713498836255556429259463119632799018220083308379244876248472129886528815701544945267285317820009) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F03AtanSeries_exact : atser q11EdgeS003G017082F03AtanRatio = q11EdgeS003G017082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G017082F03AtanRatio q11EdgeS003G017082F03AtanDown q11EdgeS003G017082F03AtanUp q11EdgeS003G017082F03AtanH0 q11EdgeS003G017082F03AtanP6 q11EdgeS003G017082F03AtanSeries
    q11EdgeS003G017082F03AtanDown_exact q11EdgeS003G017082F03AtanUp_exact q11EdgeS003G017082F03AtanH0_exact q11EdgeS003G017082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F03AtanDown = N3.frac (27034503521) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G017082F03AtanUp = N3.frac (54069007043) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G017082F03AtanH0 = N3.frac (8730755775776146229401509356718234931907650439126242775661201242494065015490855348483992709307495052680322737535803361157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5d77dfad47d7c162
  have hBridge7 : q11EdgeS003G017082F03AtanP6 = N3.frac (152412567750523225037262738358535218320438390753890893651624703736425177055671928016385626630955972166458370123750768287168641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cdfe09413c064d42
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (27034503521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27034503521 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G017082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (27034503521 : Int) * (8730755775776146229401509356718234931907650439126242775661201242494065015490855348483992709307495052680322737535803361157 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (236031647761211311746565978426913567271562571043395606482113558093295375482890448461892182911911804473376265535328034830762551133797 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanH0) = N3.frac (236031647761211311746565978426913567271562571043395606482113558093295375482890448461892182911911804473376265535328034830762551133797) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27034503521 : Int) * (152412567750523225037262738358535218320438390753890893651624703736425177055671928016385626630955972166458370123750768287168641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (4120398099496171176862154856355922120086395381099637208874684600532968305064611150979835768848370597130096805210461350985915764235284961 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanP6) = N3.frac (4120398099496171176862154856355922120086395381099637208874684600532968305064611150979835768848370597130096805210461350985915764235284961) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4120398099496171176862154856355922120086395381099637208874684600532968305064611150979835768848370597130096805210461350985915764235284961 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (4120398099496171176862154856355922120086395381099637208874684600532968305064611150979835768848370597130096805210461350985915764235284961 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanP6) / (13 : Rat)) = N3.frac (4120398099496171176862154856355922120086395381099637208874684600532968305064611150979835768848370597130096805210461350985915764235284961) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((236031647761211311746565978426913567271562571043395606482113558093295375482890448461892182911911804473376265535328034830762551133797 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (4120398099496171176862154856355922120086395381099637208874684600532968305064611150979835768848370597130096805210461350985915764235284961 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (927370447980319960371025235614394411837766611914107356786325213507348112258194461415262518159475933488786858078683830171061496961294435933194340859936858519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanH0) - ((q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanP6) / (13 : Rat))) = N3.frac (927370447980319960371025235614394411837766611914107356786325213507348112258194461415262518159475933488786858078683830171061496961294435933194340859936858519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((236031647761211311746565978426913567271562571043395606482113558093295375482890448461892182911911804473376265535328034830762551133797 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (4120398099496171176862154856355922120086395381099637208874684600532968305064611150979835768848370597130096805210461350985915764235284961 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (927370447980319988925384065122860667492499766460647648985045204527833969759758743108732872257231209779048736197892068282632357069791598265590587010461638249 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanH0) + ((q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanP6) / (13 : Rat))) = N3.frac (927370447980319988925384065122860667492499766460647648985045204527833969759758743108732872257231209779048736197892068282632357069791598265590587010461638249) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((54069007043 : Int) * 549755813888 - (27034503521 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G017082F03AtanUp - q11EdgeS003G017082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((927370447980319988925384065122860667492499766460647648985045204527833969759758743108732872257231209779048736197892068282632357069791598265590587010461638249 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (927370447997485414151090103948859696693675691294930559548563713498836255556429259463119632799018220083308379244876248472129886528815701544945267285317820009 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanH0) + ((q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G017082F03AtanUp - q11EdgeS003G017082F03AtanDown)) = N3.frac (927370447997485414151090103948859696693675691294930559548563713498836255556429259463119632799018220083308379244876248472129886528815701544945267285317820009) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G017082F03AtanSeries.lo = N3.frac (927370447980319960371025235614394411837766611914107356786325213507348112258194461415262518159475933488786858078683830171061496961294435933194340859936858519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7eec65d1b0b8f6ec
  have hBridge52 : q11EdgeS003G017082F03AtanSeries.hi = N3.frac (927370447997485414151090103948859696693675691294930559548563713498836255556429259463119632799018220083308379244876248472129886528815701544945267285317820009) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd3be01e8e09b8b5
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (927370447980319960371025235614394411837766611914107356786325213507348112258194461415262518159475933488786858078683830171061496961294435933194340859936858519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (927370447980319960371025235614394411837766611914107356786325213507348112258194461415262518159475933488786858078683830171061496961294435933194340859936858519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanH0) - ((q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanP6) / (13 : Rat))) = q11EdgeS003G017082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (927370447997485414151090103948859696693675691294930559548563713498836255556429259463119632799018220083308379244876248472129886528815701544945267285317820009 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (927370447997485414151090103948859696693675691294930559548563713498836255556429259463119632799018220083308379244876248472129886528815701544945267285317820009 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanH0) + ((q11EdgeS003G017082F03AtanDown * q11EdgeS003G017082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G017082F03AtanUp - q11EdgeS003G017082F03AtanDown)) = q11EdgeS003G017082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ce291409568a40ac : q11EdgeS003G017082F03AtanShifted.lo = N3.frac (927370447980319960371025235614394411837766611914107356786325213507348112258194461415262518159475933488786858078683830171061496961294435933194340859936858519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7583002ec1c82a17 : q11EdgeS003G017082F03AtanShifted.hi = N3.frac (927370447997485414151090103948859696693675691294930559548563713498836255556429259463119632799018220083308379244876248472129886528815701544945267285317820009) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F03AtanShifted_exact : atanS q11EdgeS003G017082F03AtanReduced = q11EdgeS003G017082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G017082F03AtanReduced q11EdgeS003G017082F03AtanRatio q11EdgeS003G017082F03AtanIndex q11EdgeS003G017082F03AtanSeries q11EdgeS003G017082F03AtanShifted
    q11EdgeS003G017082F03AtanIndex_exact q11EdgeS003G017082F03AtanRatio_exact q11EdgeS003G017082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F03AtanSeries.lo = N3.frac (927370447980319960371025235614394411837766611914107356786325213507348112258194461415262518159475933488786858078683830171061496961294435933194340859936858519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7eec65d1b0b8f6ec
  have hBridge5 : q11EdgeS003G017082F03AtanSeries.hi = N3.frac (927370447997485414151090103948859696693675691294930559548563713498836255556429259463119632799018220083308379244876248472129886528815701544945267285317820009) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd3be01e8e09b8b5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (927370447980319960371025235614394411837766611914107356786325213507348112258194461415262518159475933488786858078683830171061496961294435933194340859936858519 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (927370447980319960371025235614394411837766611914107356786325213507348112258194461415262518159475933488786858078683830171061496961294435933194340859936858519 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G017082F03AtanSeries.lo) = N3.frac (927370447980319960371025235614394411837766611914107356786325213507348112258194461415262518159475933488786858078683830171061496961294435933194340859936858519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (927370447997485414151090103948859696693675691294930559548563713498836255556429259463119632799018220083308379244876248472129886528815701544945267285317820009 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (927370447997485414151090103948859696693675691294930559548563713498836255556429259463119632799018220083308379244876248472129886528815701544945267285317820009 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G017082F03AtanSeries.hi) = N3.frac (927370447997485414151090103948859696693675691294930559548563713498836255556429259463119632799018220083308379244876248472129886528815701544945267285317820009) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G017082F03AtanShifted.lo = N3.frac (927370447980319960371025235614394411837766611914107356786325213507348112258194461415262518159475933488786858078683830171061496961294435933194340859936858519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce291409568a40ac
  have hBridge17 : q11EdgeS003G017082F03AtanShifted.hi = N3.frac (927370447997485414151090103948859696693675691294930559548563713498836255556429259463119632799018220083308379244876248472129886528815701544945267285317820009) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7583002ec1c82a17
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (927370447980319960371025235614394411837766611914107356786325213507348112258194461415262518159475933488786858078683830171061496961294435933194340859936858519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (927370447980319960371025235614394411837766611914107356786325213507348112258194461415262518159475933488786858078683830171061496961294435933194340859936858519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G017082F03AtanSeries.lo) = q11EdgeS003G017082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (927370447997485414151090103948859696693675691294930559548563713498836255556429259463119632799018220083308379244876248472129886528815701544945267285317820009 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (927370447997485414151090103948859696693675691294930559548563713498836255556429259463119632799018220083308379244876248472129886528815701544945267285317820009 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G017082F03AtanSeries.hi) = q11EdgeS003G017082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G017082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9ba11ca21fbff41f : q11EdgeS003G017082F03AtanPositive.lo = N3.frac (547775019920958531498228258890511519015808073244818409625011399548380159412383820645826263051163436695473441277167810676059026894753291713259650437303720636265958733694971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_040570d40b3b2352 : q11EdgeS003G017082F03AtanPositive.hi = N3.frac (547775019921285936548018313049511564403040764485371820979108034035693514848733512193991144502376002468528333588337195519250934235888276099453144258846288505628900427118597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F03AtanPositive_exact : atanP q11EdgeS003G017082F03AtanMagnitude = q11EdgeS003G017082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G017082F03AtanMagnitude q11EdgeS003G017082F03AtanReduced q11EdgeS003G017082F03AtanShifted q11EdgeS003G017082F03AtanPositive
    q11EdgeS003G017082F03AtanReduced_exact q11EdgeS003G017082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F03AtanMagnitude = N3.frac (431977837772865327161) (21242715550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21242715550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21242715549999999999 rfl
  have hInt7 : (1 : Int) * 21242715550000000000 < (431977837772865327161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 410735122222865327160 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G017082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G017082F03AtanShifted.lo = N3.frac (927370447980319960371025235614394411837766611914107356786325213507348112258194461415262518159475933488786858078683830171061496961294435933194340859936858519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce291409568a40ac
  have hBridge24 : q11EdgeS003G017082F03AtanShifted.hi = N3.frac (927370447997485414151090103948859696693675691294930559548563713498836255556429259463119632799018220083308379244876248472129886528815701544945267285317820009) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7583002ec1c82a17
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (927370447997485414151090103948859696693675691294930559548563713498836255556429259463119632799018220083308379244876248472129886528815701544945267285317820009 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (547775019920958531498228258890511519015808073244818409625011399548380159412383820645826263051163436695473441277167810676059026894753291713259650437303720636265958733694971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082F03AtanShifted.hi) = N3.frac (547775019920958531498228258890511519015808073244818409625011399548380159412383820645826263051163436695473441277167810676059026894753291713259650437303720636265958733694971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (927370447980319960371025235614394411837766611914107356786325213507348112258194461415262518159475933488786858078683830171061496961294435933194340859936858519 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (547775019921285936548018313049511564403040764485371820979108034035693514848733512193991144502376002468528333588337195519250934235888276099453144258846288505628900427118597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082F03AtanShifted.lo) = N3.frac (547775019921285936548018313049511564403040764485371820979108034035693514848733512193991144502376002468528333588337195519250934235888276099453144258846288505628900427118597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G017082F03AtanPositive.lo = N3.frac (547775019920958531498228258890511519015808073244818409625011399548380159412383820645826263051163436695473441277167810676059026894753291713259650437303720636265958733694971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9ba11ca21fbff41f
  have hBridge46 : q11EdgeS003G017082F03AtanPositive.hi = N3.frac (547775019921285936548018313049511564403040764485371820979108034035693514848733512193991144502376002468528333588337195519250934235888276099453144258846288505628900427118597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_040570d40b3b2352
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (547775019920958531498228258890511519015808073244818409625011399548380159412383820645826263051163436695473441277167810676059026894753291713259650437303720636265958733694971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (547775019920958531498228258890511519015808073244818409625011399548380159412383820645826263051163436695473441277167810676059026894753291713259650437303720636265958733694971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082F03AtanShifted.hi) = q11EdgeS003G017082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (547775019921285936548018313049511564403040764485371820979108034035693514848733512193991144502376002468528333588337195519250934235888276099453144258846288505628900427118597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (547775019921285936548018313049511564403040764485371820979108034035693514848733512193991144502376002468528333588337195519250934235888276099453144258846288505628900427118597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082F03AtanShifted.lo) = q11EdgeS003G017082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G017082F03AtanValue_exact : atanI q11EdgeS003G017082F03AtanArgument = q11EdgeS003G017082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G017082F03AtanArgument q11EdgeS003G017082F03AtanMagnitude q11EdgeS003G017082F03AtanPositive q11EdgeS003G017082F03AtanValue
    q11EdgeS003G017082F03AtanMagnitude_exact q11EdgeS003G017082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F03AtanArgument = N3.frac (431977837772865327161) (21242715550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21242715550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21242715549999999999 rfl
  have hInt7 : (0 : Int) * 21242715550000000000 ≤ (431977837772865327161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 431977837772865327161 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G017082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082F03AtanPositive.lo = N3.frac (547775019920958531498228258890511519015808073244818409625011399548380159412383820645826263051163436695473441277167810676059026894753291713259650437303720636265958733694971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9ba11ca21fbff41f
  have hBridge10 : q11EdgeS003G017082F03AtanPositive.hi = N3.frac (547775019921285936548018313049511564403040764485371820979108034035693514848733512193991144502376002468528333588337195519250934235888276099453144258846288505628900427118597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_040570d40b3b2352
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1673083339725 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (547775019920958531498228258890511519015808073244818409625011399548380159412383820645826263051163436695473441277167810676059026894753291713259650437303720636265958733694971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 166289391984801044656503844626846280484791485536302023881238284334129464979685077850534334640332259389147823364516198242598539969136694706954934569626705742201263275114496 rfl
  have hInt13 : (547775019920958531498228258890511519015808073244818409625011399548380159412383820645826263051163436695473441277167810676059026894753291713259650437303720636265958733694971 : Int) * 1099511627776 < ((1673083339725 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 193695666444597662703711316246198650695869259004737657374315572296462202156663958586762787695654929963541851163135030757914622435915569770796978333848494257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G017082F03AtanPositive.lo) = N3.frac (1673083339725) 1099511627776 := root129_rdn_cert (1673083339725 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1673083339727 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (547775019921285936548018313049511564403040764485371820979108034035693514848733512193991144502376002468528333588337195519250934235888276099453144258846288505628900427118597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 166289992792147112713627307927897943286228842007773253774891084508845911521614351474034534421393515290695183831381521443576183368037042454070674984355647210190240871350271 rfl
  have hInt17 : (547775019921285936548018313049511564403040764485371820979108034035693514848733512193991144502376002468528333588337195519250934235888276099453144258846288505628900427118597 : Int) * 1099511627776 ≤ (1673083339727 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 193695065637251594646587852945146987894431902533266427480662772121745755614734684963262587914593674061994490696269707556936979037015222023681237919119552789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G017082F03AtanPositive.hi) = N3.frac (1673083339727) 1099511627776 := root129_rup_cert (1673083339727 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G017082F03AtanValue.lo = N3.frac (1673083339725) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G017082F03AtanValue.hi = N3.frac (1673083339727) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1673083339725 : Int) * 1099511627776 = (1673083339725 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G017082F03AtanPositive.lo) = q11EdgeS003G017082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1673083339727 : Int) * 1099511627776 = (1673083339727 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G017082F03AtanPositive.hi) = q11EdgeS003G017082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G017082F03 : EV := ⟨⟨((5449710120821 : Rat) / 1099511627776), ((5449710120829 : Rat) / 1099511627776)⟩, ⟨((243300040227 : Rat) / 137438953472), ((1946400321817 : Rat) / 1099511627776)⟩, ⟨((1673083339725 : Rat) / 1099511627776), ((1673083339727 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G017082F03AtU_exact : edge q11EdgeS003G017082F03U q11EdgeS003G017082Y = q11EdgeS003G017082F03 := by
  refine q11Edge082_exact q11EdgeS003G017082F03U q11EdgeS003G017082Y q11EdgeS003G017082F03LogArgument q11EdgeS003G017082F03AtanArgument q11EdgeS003G017082F03LogValue q11EdgeS003G017082F03AtanValue q11EdgeS003G017082F03
    q11EdgeS003G017082F03LogArgument_exact q11EdgeS003G017082F03AtanArgument_exact q11EdgeS003G017082F03LogValue_exact q11EdgeS003G017082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F03U = N3.frac (29806470806327707574109) (5081936475708313205000) := rfl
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
  have hInt18 : (0 : Int) * 5081936475708313205000 ≤ (29806470806327707574109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29806470806327707574109 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G017082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1016387295141662641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016387295141662640 rfl
  have hInt22 : (0 : Int) * 1016387295141662641 ≤ (293149474590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293149474590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G017082F03LogValue.lo = N3.frac (243300040227) (68719476736) := rfl
  have hBridge25 : q11EdgeS003G017082F03LogValue.hi = N3.frac (1946400321817) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (243300040227 : Int) * (137438953472 : Int) = (243300040227 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F03LogValue.lo) = N3.frac (243300040227) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1946400321817 : Int) * (1099511627776 : Int) = (1946400321817 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F03LogValue.hi) = N3.frac (1946400321817) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G017082F03AtanValue.lo = N3.frac (1673083339725) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G017082F03AtanValue.hi = N3.frac (1673083339727) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((243300040227 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (105861086755 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F03LogValue.lo) - (1 : Rat)) = N3.frac (105861086755) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (139691206166506903365119639552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29806470806327707574109 : Int) * (105861086755 : Int) * (139691206166506903365119639552000 : Int) = (631069078377806450892604688165259 : Int) * 5081936475708313205000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS003G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F03LogValue.lo) - (1 : Rat))) = N3.frac (631069078377806450892604688165259) (139691206166506903365119639552000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8730700385406681460319977472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (293149474590000000 : Int) * (1673083339725 : Int) * (8730700385406681460319977472 : Int) = (3831746109263017383498046875 : Int) * 1016387295141662641 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G017082Y * q11EdgeS003G017082F03AtanValue.lo) = N3.frac (3831746109263017383498046875) (8730700385406681460319977472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (139691206166506903365119639552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8730700385406681460319977472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (139691206166506903365119639552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((631069078377806450892604688165259 : Int) * 8730700385406681460319977472 + (3831746109263017383498046875 : Int) * 139691206166506903365119639552000) * (139691206166506903365119639552000 : Int) = (692377016126014729028573438165259 : Int) * 139691206166506903365119639552000 * 8730700385406681460319977472 := rfl
  have hBridge57 : ((q11EdgeS003G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F03AtanValue.lo)) = N3.frac (692377016126014729028573438165259) (139691206166506903365119639552000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1946400321817 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (846888694041 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F03LogValue.hi) - (1 : Rat)) = N3.frac (846888694041) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29806470806327707574109 : Int) * (846888694041 : Int) * (5587648246660276134604785582080000 : Int) = (25242763135142064506510515234184469 : Int) * 5081936475708313205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F03LogValue.hi) - (1 : Rat))) = N3.frac (25242763135142064506510515234184469) (5587648246660276134604785582080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8730700385406681460319977472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (293149474590000000 : Int) * (1673083339727 : Int) * (8730700385406681460319977472 : Int) = (3831746109267597844038515625 : Int) * 1016387295141662641 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G017082Y * q11EdgeS003G017082F03AtanValue.hi) = N3.frac (3831746109267597844038515625) (8730700385406681460319977472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8730700385406681460319977472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((25242763135142064506510515234184469 : Int) * 8730700385406681460319977472 + (3831746109267597844038515625 : Int) * 5587648246660276134604785582080000) * (5587648246660276134604785582080000 : Int) = (27695080645073327126695165234184469 : Int) * 5587648246660276134604785582080000 * 8730700385406681460319977472 := rfl
  have hBridge77 : ((q11EdgeS003G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F03AtanValue.hi)) = N3.frac (27695080645073327126695165234184469) (5587648246660276134604785582080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (139691206166506903365119639552000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5449710120821 : Int) * 139691206166506903365119639552000 ≤ (692377016126014729028573438165259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98699672501617872190915670441984 rfl
  have hInt80 : (692377016126014729028573438165259 : Int) * 1099511627776 < ((5449710120821 : Int)+1) * 139691206166506903365119639552000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40991533664889031174203969110015 rfl
  have hBridge81 : (rdn ((q11EdgeS003G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F03AtanValue.lo))) = N3.frac (5449710120821) 1099511627776 := root129_rdn_cert (5449710120821 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5587648246660276134604785582080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5449710120829 : Int)-1) * 5587648246660276134604785582080000 < (27695080645073327126695165234184469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 830222967847283443220638485970943 rfl
  have hInt84 : (27695080645073327126695165234184469 : Int) * 1099511627776 ≤ (5449710120829 : Int) * 5587648246660276134604785582080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4757425278812992691384147096109056 rfl
  have hBridge85 : (rup ((q11EdgeS003G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F03AtanValue.hi))) = N3.frac (5449710120829) 1099511627776 := root129_rup_cert (5449710120829 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G017082F03.g.lo = N3.frac (5449710120821) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5449710120821 : Int) * 1099511627776 = (5449710120821 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F03AtanValue.lo))) = q11EdgeS003G017082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G017082F03.g.hi = N3.frac (5449710120829) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5449710120829 : Int) * 1099511627776 = (5449710120829 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F03AtanValue.hi))) = q11EdgeS003G017082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G017082F03.l.lo = N3.frac (243300040227) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (243300040227 : Int) * 137438953472 = (243300040227 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F03LogValue.lo) = q11EdgeS003G017082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G017082F03.l.hi = N3.frac (1946400321817) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1946400321817 : Int) * 1099511627776 = (1946400321817 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F03LogValue.hi) = q11EdgeS003G017082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G017082F03.a.lo = N3.frac (1673083339725) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1673083339725 : Int) * 1099511627776 = (1673083339725 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G017082F03AtanValue.lo = q11EdgeS003G017082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G017082F03.a.hi = N3.frac (1673083339727) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1673083339727 : Int) * 1099511627776 = (1673083339727 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G017082F03AtanValue.hi = q11EdgeS003G017082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G017082F03_exact : edge (q11EdgeS003G017082X + frequencyEdge 3) q11EdgeS003G017082Y = q11EdgeS003G017082F03 := by
  rw [q11EdgeS003G017082F03U_exact]
  exact q11EdgeS003G017082F03AtU_exact

end Li2Lean.P0.Q11Data
end
