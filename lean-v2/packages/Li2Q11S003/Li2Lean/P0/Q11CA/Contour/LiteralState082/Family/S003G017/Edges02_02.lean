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
def q11EdgeS003G017082P02U : Rat := ((9478724903494454754109 : Rat) / 5081936475708313205000)
def q11EdgeS003G017082P02LogArgument : Rat := ((91994641157435786983306425256714991652383881 : Rat) / 25826078343134631049929012346377372025000000)
def q11EdgeS003G017082P02AtanArgument : Rat := ((9478724903494454754109 : Rat) / 1465747372950000000000)
theorem q11EdgeS003G017082P02U_exact : q11EdgeS003G017082X - pinnedEdge 2 = q11EdgeS003G017082P02U := by
  have hBridge1 : q11EdgeS003G017082X = N3.frac (12019693141348611356609) (5081936475708313205000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019693141348611356609 : Int) * 32 - (16 : Int) * 5081936475708313205000) * (5081936475708313205000 : Int) = (9478724903494454754109 : Int) * 5081936475708313205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G017082X - pinnedEdge 2) = N3.frac (9478724903494454754109) (5081936475708313205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G017082P02U = N3.frac (9478724903494454754109) (5081936475708313205000) := rfl
  have hInt9 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9478724903494454754109 : Int) * 5081936475708313205000 = (9478724903494454754109 : Int) * 5081936475708313205000 := rfl
  have hBridge12 : (q11EdgeS003G017082X - pinnedEdge 2) = q11EdgeS003G017082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G017082P02LogArgument_exact : q11EdgeS003G017082P02U ^ 2 + q11EdgeS003G017082Y ^ 2 = q11EdgeS003G017082P02LogArgument := by
  have hBridge1 : q11EdgeS003G017082P02U = N3.frac (9478724903494454754109) (5081936475708313205000) := rfl
  have hInt2 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9478724903494454754109 : Int) * (9478724903494454754109 : Int) * (25826078343134631049929012346377372025000000 : Int) = (89846225796125960591603925256714991652383881 : Int) * 5081936475708313205000 * 5081936475708313205000 := rfl
  have hBridge6 : (q11EdgeS003G017082P02U * q11EdgeS003G017082P02U) = N3.frac (89846225796125960591603925256714991652383881) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P02U ^ 2) = (q11EdgeS003G017082P02U * q11EdgeS003G017082P02U) := pow_two q11EdgeS003G017082P02U
  have hBridge8 : (q11EdgeS003G017082P02U ^ 2) = N3.frac (89846225796125960591603925256714991652383881) (25826078343134631049929012346377372025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((89846225796125960591603925256714991652383881 : Int) * 1033043133725385241997160493855094881 + (85936614452393055668100000000000000 : Int) * 25826078343134631049929012346377372025000000) * (25826078343134631049929012346377372025000000 : Int) = (91994641157435786983306425256714991652383881 : Int) * 25826078343134631049929012346377372025000000 * 1033043133725385241997160493855094881 := rfl
  have hBridge21 : ((q11EdgeS003G017082P02U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = N3.frac (91994641157435786983306425256714991652383881) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G017082P02LogArgument = N3.frac (91994641157435786983306425256714991652383881) (25826078343134631049929012346377372025000000) := rfl
  have hInt23 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91994641157435786983306425256714991652383881 : Int) * 25826078343134631049929012346377372025000000 = (91994641157435786983306425256714991652383881 : Int) * 25826078343134631049929012346377372025000000 := rfl
  have hBridge26 : ((q11EdgeS003G017082P02U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = q11EdgeS003G017082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G017082P02AtanArgument_exact : q11EdgeS003G017082P02U / q11EdgeS003G017082Y = q11EdgeS003G017082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G017082P02U = N3.frac (9478724903494454754109) (5081936475708313205000) := rfl
  have hBridge2 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (293149474590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9478724903494454754109 : Int) * 1016387295141662641 * (1465747372950000000000 : Int) = (9478724903494454754109 : Int) * 5081936475708313205000 * (293149474590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G017082P02U / q11EdgeS003G017082Y) = N3.frac (9478724903494454754109) (1465747372950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G017082P02AtanArgument = N3.frac (9478724903494454754109) (1465747372950000000000) := rfl
  have hInt10 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9478724903494454754109 : Int) * 1465747372950000000000 = (9478724903494454754109 : Int) * 1465747372950000000000 := rfl
  have hBridge13 : (q11EdgeS003G017082P02U / q11EdgeS003G017082Y) = q11EdgeS003G017082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G017082P02LogK : Int := 2
def q11EdgeS003G017082P02LogDown : Rat := ((122392248619 : Rat) / 137438953472)
def q11EdgeS003G017082P02LogUp : Rat := ((979137988953 : Rat) / 1099511627776)
def q11EdgeS003G017082P02LogY : Rat := ((-15046704853 : Rat) / 259831202091)
theorem q11EdgeS003G017082P02LogK_exact : logRed q11EdgeS003G017082P02LogArgument = q11EdgeS003G017082P02LogK := by
  have hBridge1 : q11EdgeS003G017082P02LogArgument = N3.frac (91994641157435786983306425256714991652383881) (25826078343134631049929012346377372025000000) := rfl
  have hInt2 : (25826078343134631049929012346377372025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2238107529573111650558666793242992749041479 : Int) * 91994641157435786983306425256714991652383881 + (7972325349565373123420363889909823094461604 : Int) * 25826078343134631049929012346377372025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G017082P02LogArgument.num = (91994641157435786983306425256714991652383881 : Int) ∧ q11EdgeS003G017082P02LogArgument.den = (25826078343134631049929012346377372025000000 : Nat) := N3.canonical hInt2 (-2238107529573111650558666793242992749041479) (7972325349565373123420363889909823094461604) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91994641157435786983306425256714991652383881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91994641157435786983306425256714991652383881 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91994641157435786983306425256714991652383881 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25826078343134631049929012346377372025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25826078343134631049929012346377372025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25826078343134631049929012346377372025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (103304313372538524199716049385509488100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91994641157435786983306425256714991652383881 : Int) * 1 * (103304313372538524199716049385509488100000000 : Int) = (91994641157435786983306425256714991652383881 : Int) * 25826078343134631049929012346377372025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G017082P02LogArgument / pow2z (2 : Int)) = N3.frac (91994641157435786983306425256714991652383881) (103304313372538524199716049385509488100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (103304313372538524199716049385509488100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103304313372538524199716049385509488099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (91994641157435786983306425256714991652383881 : Int) * 3 ≤ (4 : Int) * 103304313372538524199716049385509488100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137233330017846735848944921771892977442848357 rfl
  have hBridge42 : (q11EdgeS003G017082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (103304313372538524199716049385509488100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103304313372538524199716049385509488099999999 rfl
  have hInt45 : (2 : Int) * 103304313372538524199716049385509488100000000 ≤ (91994641157435786983306425256714991652383881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69375296727230312550487176999125998757151643 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G017082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G017082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G017082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91994641157435786983306425256714991652383881 : Int) - (Nat.log2 25826078343134631049929012346377372025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G017082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G017082P02LogDown_exact : rdn (q11EdgeS003G017082P02LogArgument / pow2z q11EdgeS003G017082P02LogK) = q11EdgeS003G017082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G017082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G017082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P02LogArgument = N3.frac (91994641157435786983306425256714991652383881) (25826078343134631049929012346377372025000000) := rfl
  have hInt10 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (103304313372538524199716049385509488100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91994641157435786983306425256714991652383881 : Int) * 1 * (103304313372538524199716049385509488100000000 : Int) = (91994641157435786983306425256714991652383881 : Int) * 25826078343134631049929012346377372025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P02LogArgument / pow2z q11EdgeS003G017082P02LogK) = N3.frac (91994641157435786983306425256714991652383881) (103304313372538524199716049385509488100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103304313372538524199716049385509488100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (979137988952 : Int) * 103304313372538524199716049385509488100000000 ≤ (91994641157435786983306425256714991652383881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26655464154882367844303598065877477934278656 rfl
  have hInt18 : (91994641157435786983306425256714991652383881 : Int) * 1099511627776 < ((979137988952 : Int)+1) * 103304313372538524199716049385509488100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76648849217656156355412451319632010165721343 rfl
  have hBridge19 : (rdn (q11EdgeS003G017082P02LogArgument / pow2z q11EdgeS003G017082P02LogK)) = N3.frac (979137988952) 1099511627776 := root129_rdn_cert (979137988952 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082P02LogDown = N3.frac (122392248619) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (979137988952 : Int) * 137438953472 = (122392248619 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G017082P02LogArgument / pow2z q11EdgeS003G017082P02LogK)) = q11EdgeS003G017082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082P02LogUp_exact : rup (q11EdgeS003G017082P02LogArgument / pow2z q11EdgeS003G017082P02LogK) = q11EdgeS003G017082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G017082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G017082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P02LogArgument = N3.frac (91994641157435786983306425256714991652383881) (25826078343134631049929012346377372025000000) := rfl
  have hInt10 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (103304313372538524199716049385509488100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91994641157435786983306425256714991652383881 : Int) * 1 * (103304313372538524199716049385509488100000000 : Int) = (91994641157435786983306425256714991652383881 : Int) * 25826078343134631049929012346377372025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P02LogArgument / pow2z q11EdgeS003G017082P02LogK) = N3.frac (91994641157435786983306425256714991652383881) (103304313372538524199716049385509488100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103304313372538524199716049385509488100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((979137988953 : Int)-1) * 103304313372538524199716049385509488100000000 < (91994641157435786983306425256714991652383881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26655464154882367844303598065877477934278655 rfl
  have hInt18 : (91994641157435786983306425256714991652383881 : Int) * 1099511627776 ≤ (979137988953 : Int) * 103304313372538524199716049385509488100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76648849217656156355412451319632010165721344 rfl
  have hBridge19 : (rup (q11EdgeS003G017082P02LogArgument / pow2z q11EdgeS003G017082P02LogK)) = N3.frac (979137988953) 1099511627776 := root129_rup_cert (979137988953 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082P02LogUp = N3.frac (979137988953) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (979137988953 : Int) * 1099511627776 = (979137988953 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G017082P02LogArgument / pow2z q11EdgeS003G017082P02LogK)) = q11EdgeS003G017082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082P02LogY_exact : logCoordinate q11EdgeS003G017082P02LogDown = q11EdgeS003G017082P02LogY := by
  have hBridge1 : q11EdgeS003G017082P02LogDown = N3.frac (122392248619) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((122392248619 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-15046704853 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G017082P02LogDown - (1 : Rat)) = N3.frac (-15046704853) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((122392248619 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (259831202091 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G017082P02LogDown + (1 : Rat)) = N3.frac (259831202091) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-15046704853 : Int) * 137438953472 * (259831202091 : Int) = (-15046704853 : Int) * 137438953472 * (259831202091 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G017082P02LogDown - (1 : Rat)) / (q11EdgeS003G017082P02LogDown + (1 : Rat))) = N3.frac (-15046704853) (259831202091) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G017082P02LogDown = ((q11EdgeS003G017082P02LogDown - (1 : Rat)) / (q11EdgeS003G017082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G017082P02LogDown = N3.frac (-15046704853) (259831202091) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G017082P02LogY = N3.frac (-15046704853) (259831202091) := rfl
  have hInt23 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-15046704853 : Int) * 259831202091 = (-15046704853 : Int) * 259831202091 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G017082P02LogDown = q11EdgeS003G017082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G017082P02LogH0 : Rat := ((180193316340776495448583471077434547326517681672173291512650243641151112823004334334988602745665527135679097805145444 : Rat) / 179991708922071542886366228175255218712763968482930212477421036934885097599419733961114624608821051547405580840559795)
def q11EdgeS003G017082P02LogH1 : Rat := ((890479046557266707851306392680760772909146347163024221542617693771728419245751028480155637561 : Rat) / 2666059853988469910270701611609547279082802461999374338132195092051190553627222935152505765195)
def q11EdgeS003G017082P02LogH2 : Rat := ((7916970944681314355182144268098501316670000566367141350846228065581344 : Rat) / 39490014221301812168365147531232402862662873808634377531479962779218595)
def q11EdgeS003G017082P02LogH3 : Rat := ((16756026227954308946312362674668710921971959725 : Rat) / 116986212508743149779209347447107585028216535999)
def q11EdgeS003G017082P02LogH4 : Rat := ((27580459974925724231836 : Rat) / 247544929793531636831697)
def q11EdgeS003G017082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082P02LogP1 : Rat := ((226403326933293751609 : Rat) / 67512253580054082772281)
def q11EdgeS003G017082P02LogP2 : Rat := ((51258466446463895869628129860401790088881 : Rat) / 4557904383457525316073091458978217598501942961)
def q11EdgeS003G017082P02LogP3 : Rat := ((11605087336978033415345807111690037849609518142357062046759529 : Rat) / 307714396529624510402845305438174567761009406301047097647895813864041)
def q11EdgeS003G017082P02LogP4 : Rat := ((2627430382443265052651758169272129681554750613700254449769895855448843001879832161 : Rat) / 20774492368741323976135337233321147629216642561034085751679442275723562755536802092097447521)
def q11EdgeS003G017082P02LogP5 : Rat := ((594858979870771572941867657855401454617115965385674462670909945170875428198489303375041482934943697049 : Rat) / 1402532796795362671841814765001988717242316637529326330992891196895208552722751173722971100847956245823939590965401)
def q11EdgeS003G017082P02LogP6 : Rat := ((134678052098887903302185457706678575657602753915421485100562758884082604354126987405694807377592905778986340074049552301841 : Rat) / 94688149831590988931316641708140400081551585223839571453567479836557454265634669774004765765715260009836529603504777100502062067232849681)
theorem q11EdgeS003G017082P02LogH6_exact : hsum (q11EdgeS003G017082P02LogY ^ 2) 6 0 = q11EdgeS003G017082P02LogH6 := by
  have hBridge1 : q11EdgeS003G017082P02LogY = N3.frac (-15046704853) (259831202091) := rfl
  have hInt2 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15046704853 : Int) * (-15046704853 : Int) * (67512253580054082772281 : Int) = (226403326933293751609 : Int) * 259831202091 * 259831202091 := rfl
  have hBridge6 : (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogY) = N3.frac (226403326933293751609) (67512253580054082772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P02LogY ^ 2) = (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogY) := pow_two q11EdgeS003G017082P02LogY
  have hBridge8 : (q11EdgeS003G017082P02LogY ^ 2) = N3.frac (226403326933293751609) (67512253580054082772281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G017082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G017082P02LogH5_exact : hsum (q11EdgeS003G017082P02LogY ^ 2) 5 1 = q11EdgeS003G017082P02LogH5 := by
  have hBridge1 : q11EdgeS003G017082P02LogY = N3.frac (-15046704853) (259831202091) := rfl
  have hInt2 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15046704853 : Int) * (-15046704853 : Int) * (67512253580054082772281 : Int) = (226403326933293751609 : Int) * 259831202091 * 259831202091 := rfl
  have hBridge6 : (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogY) = N3.frac (226403326933293751609) (67512253580054082772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P02LogY ^ 2) = (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogY) := pow_two q11EdgeS003G017082P02LogY
  have hBridge8 : (q11EdgeS003G017082P02LogY ^ 2) = N3.frac (226403326933293751609) (67512253580054082772281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (226403326933293751609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 67512253580054082772281 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G017082P02LogY ^ 2) * q11EdgeS003G017082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082P02LogY ^ 2) * q11EdgeS003G017082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082P02LogY ^ 2) * q11EdgeS003G017082P02LogH6)) = q11EdgeS003G017082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P02LogY ^ 2) 5 0 q11EdgeS003G017082P02LogH6 q11EdgeS003G017082P02LogH5 q11EdgeS003G017082P02LogH6_exact hBridge32
theorem q11EdgeS003G017082P02LogH4_exact : hsum (q11EdgeS003G017082P02LogY ^ 2) 4 2 = q11EdgeS003G017082P02LogH4 := by
  have hBridge1 : q11EdgeS003G017082P02LogY = N3.frac (-15046704853) (259831202091) := rfl
  have hInt2 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15046704853 : Int) * (-15046704853 : Int) * (67512253580054082772281 : Int) = (226403326933293751609 : Int) * 259831202091 * 259831202091 := rfl
  have hBridge6 : (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogY) = N3.frac (226403326933293751609) (67512253580054082772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P02LogY ^ 2) = (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogY) := pow_two q11EdgeS003G017082P02LogY
  have hBridge8 : (q11EdgeS003G017082P02LogY ^ 2) = N3.frac (226403326933293751609) (67512253580054082772281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P02LogH4 = N3.frac (27580459974925724231836) (247544929793531636831697) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (742634789380594910495091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (226403326933293751609 : Int) * (1 : Int) * (742634789380594910495091 : Int) = (226403326933293751609 : Int) * 67512253580054082772281 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G017082P02LogY ^ 2) * q11EdgeS003G017082P02LogH5) = N3.frac (226403326933293751609) (742634789380594910495091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (742634789380594910495091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (247544929793531636831697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 742634789380594910495091 + (226403326933293751609 : Int) * 9) * (247544929793531636831697 : Int) = (27580459974925724231836 : Int) * 9 * 742634789380594910495091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082P02LogY ^ 2) * q11EdgeS003G017082P02LogH5)) = N3.frac (27580459974925724231836) (247544929793531636831697) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (247544929793531636831697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (247544929793531636831697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27580459974925724231836 : Int) * 247544929793531636831697 = (27580459974925724231836 : Int) * 247544929793531636831697 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082P02LogY ^ 2) * q11EdgeS003G017082P02LogH5)) = q11EdgeS003G017082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P02LogY ^ 2) 4 1 q11EdgeS003G017082P02LogH5 q11EdgeS003G017082P02LogH4 q11EdgeS003G017082P02LogH5_exact hBridge32
theorem q11EdgeS003G017082P02LogH3_exact : hsum (q11EdgeS003G017082P02LogY ^ 2) 3 3 = q11EdgeS003G017082P02LogH3 := by
  have hBridge1 : q11EdgeS003G017082P02LogY = N3.frac (-15046704853) (259831202091) := rfl
  have hInt2 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15046704853 : Int) * (-15046704853 : Int) * (67512253580054082772281 : Int) = (226403326933293751609 : Int) * 259831202091 * 259831202091 := rfl
  have hBridge6 : (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogY) = N3.frac (226403326933293751609) (67512253580054082772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P02LogY ^ 2) = (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogY) := pow_two q11EdgeS003G017082P02LogY
  have hBridge8 : (q11EdgeS003G017082P02LogY ^ 2) = N3.frac (226403326933293751609) (67512253580054082772281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P02LogH3 = N3.frac (16756026227954308946312362674668710921971959725) (116986212508743149779209347447107585028216535999) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P02LogH4 = N3.frac (27580459974925724231836) (247544929793531636831697) := rfl
  have hInt19 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (247544929793531636831697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16712316072677592825601335349586797861173790857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (226403326933293751609 : Int) * (27580459974925724231836 : Int) * (16712316072677592825601335349586797861173790857 : Int) = (6244307896673731530146760725987580114024124 : Int) * 67512253580054082772281 * 247544929793531636831697 := rfl
  have hBridge23 : ((q11EdgeS003G017082P02LogY ^ 2) * q11EdgeS003G017082P02LogH4) = N3.frac (6244307896673731530146760725987580114024124) (16712316072677592825601335349586797861173790857) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16712316072677592825601335349586797861173790857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (116986212508743149779209347447107585028216535999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16712316072677592825601335349586797861173790857 + (6244307896673731530146760725987580114024124 : Int) * 7) * (116986212508743149779209347447107585028216535999 : Int) = (16756026227954308946312362674668710921971959725 : Int) * 7 * 16712316072677592825601335349586797861173790857 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082P02LogY ^ 2) * q11EdgeS003G017082P02LogH4)) = N3.frac (16756026227954308946312362674668710921971959725) (116986212508743149779209347447107585028216535999) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (116986212508743149779209347447107585028216535999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (116986212508743149779209347447107585028216535999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16756026227954308946312362674668710921971959725 : Int) * 116986212508743149779209347447107585028216535999 = (16756026227954308946312362674668710921971959725 : Int) * 116986212508743149779209347447107585028216535999 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082P02LogY ^ 2) * q11EdgeS003G017082P02LogH4)) = q11EdgeS003G017082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P02LogY ^ 2) 3 2 q11EdgeS003G017082P02LogH4 q11EdgeS003G017082P02LogH3 q11EdgeS003G017082P02LogH4_exact hBridge32
theorem q11EdgeS003G017082P02LogH2_exact : hsum (q11EdgeS003G017082P02LogY ^ 2) 2 4 = q11EdgeS003G017082P02LogH2 := by
  have hBridge1 : q11EdgeS003G017082P02LogY = N3.frac (-15046704853) (259831202091) := rfl
  have hInt2 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15046704853 : Int) * (-15046704853 : Int) * (67512253580054082772281 : Int) = (226403326933293751609 : Int) * 259831202091 * 259831202091 := rfl
  have hBridge6 : (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogY) = N3.frac (226403326933293751609) (67512253580054082772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P02LogY ^ 2) = (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogY) := pow_two q11EdgeS003G017082P02LogY
  have hBridge8 : (q11EdgeS003G017082P02LogY ^ 2) = N3.frac (226403326933293751609) (67512253580054082772281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P02LogH2 = N3.frac (7916970944681314355182144268098501316670000566367141350846228065581344) (39490014221301812168365147531232402862662873808634377531479962779218595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P02LogH3 = N3.frac (16756026227954308946312362674668710921971959725) (116986212508743149779209347447107585028216535999) := rfl
  have hInt19 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (116986212508743149779209347447107585028216535999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7898002844260362433673029506246480572532574761726875506295992555843719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (226403326933293751609 : Int) * (16756026227954308946312362674668710921971959725 : Int) * (7898002844260362433673029506246480572532574761726875506295992555843719 : Int) = (3793620084190384301822952370404148827485160928053168910047101947525 : Int) * 67512253580054082772281 * 116986212508743149779209347447107585028216535999 := rfl
  have hBridge23 : ((q11EdgeS003G017082P02LogY ^ 2) * q11EdgeS003G017082P02LogH3) = N3.frac (3793620084190384301822952370404148827485160928053168910047101947525) (7898002844260362433673029506246480572532574761726875506295992555843719) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7898002844260362433673029506246480572532574761726875506295992555843719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39490014221301812168365147531232402862662873808634377531479962779218595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7898002844260362433673029506246480572532574761726875506295992555843719 + (3793620084190384301822952370404148827485160928053168910047101947525 : Int) * 5) * (39490014221301812168365147531232402862662873808634377531479962779218595 : Int) = (7916970944681314355182144268098501316670000566367141350846228065581344 : Int) * 5 * 7898002844260362433673029506246480572532574761726875506295992555843719 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082P02LogY ^ 2) * q11EdgeS003G017082P02LogH3)) = N3.frac (7916970944681314355182144268098501316670000566367141350846228065581344) (39490014221301812168365147531232402862662873808634377531479962779218595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39490014221301812168365147531232402862662873808634377531479962779218595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39490014221301812168365147531232402862662873808634377531479962779218595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7916970944681314355182144268098501316670000566367141350846228065581344 : Int) * 39490014221301812168365147531232402862662873808634377531479962779218595 = (7916970944681314355182144268098501316670000566367141350846228065581344 : Int) * 39490014221301812168365147531232402862662873808634377531479962779218595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082P02LogY ^ 2) * q11EdgeS003G017082P02LogH3)) = q11EdgeS003G017082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P02LogY ^ 2) 2 3 q11EdgeS003G017082P02LogH3 q11EdgeS003G017082P02LogH2 q11EdgeS003G017082P02LogH3_exact hBridge32
theorem q11EdgeS003G017082P02LogH1_exact : hsum (q11EdgeS003G017082P02LogY ^ 2) 1 5 = q11EdgeS003G017082P02LogH1 := by
  have hBridge1 : q11EdgeS003G017082P02LogY = N3.frac (-15046704853) (259831202091) := rfl
  have hInt2 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15046704853 : Int) * (-15046704853 : Int) * (67512253580054082772281 : Int) = (226403326933293751609 : Int) * 259831202091 * 259831202091 := rfl
  have hBridge6 : (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogY) = N3.frac (226403326933293751609) (67512253580054082772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P02LogY ^ 2) = (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogY) := pow_two q11EdgeS003G017082P02LogY
  have hBridge8 : (q11EdgeS003G017082P02LogY ^ 2) = N3.frac (226403326933293751609) (67512253580054082772281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P02LogH1 = N3.frac (890479046557266707851306392680760772909146347163024221542617693771728419245751028480155637561) (2666059853988469910270701611609547279082802461999374338132195092051190553627222935152505765195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P02LogH2 = N3.frac (7916970944681314355182144268098501316670000566367141350846228065581344) (39490014221301812168365147531232402862662873808634377531479962779218595) := rfl
  have hInt19 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39490014221301812168365147531232402862662873808634377531479962779218595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2666059853988469910270701611609547279082802461999374338132195092051190553627222935152505765195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (226403326933293751609 : Int) * (7916970944681314355182144268098501316670000566367141350846228065581344 : Int) * (2666059853988469910270701611609547279082802461999374338132195092051190553627222935152505765195 : Int) = (1792428561110071094405855477578346548212193163232775498552663087998234703343383429320382496 : Int) * 67512253580054082772281 * 39490014221301812168365147531232402862662873808634377531479962779218595 := rfl
  have hBridge23 : ((q11EdgeS003G017082P02LogY ^ 2) * q11EdgeS003G017082P02LogH2) = N3.frac (1792428561110071094405855477578346548212193163232775498552663087998234703343383429320382496) (2666059853988469910270701611609547279082802461999374338132195092051190553627222935152505765195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2666059853988469910270701611609547279082802461999374338132195092051190553627222935152505765195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2666059853988469910270701611609547279082802461999374338132195092051190553627222935152505765195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2666059853988469910270701611609547279082802461999374338132195092051190553627222935152505765195 + (1792428561110071094405855477578346548212193163232775498552663087998234703343383429320382496 : Int) * 3) * (2666059853988469910270701611609547279082802461999374338132195092051190553627222935152505765195 : Int) = (890479046557266707851306392680760772909146347163024221542617693771728419245751028480155637561 : Int) * 3 * 2666059853988469910270701611609547279082802461999374338132195092051190553627222935152505765195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082P02LogY ^ 2) * q11EdgeS003G017082P02LogH2)) = N3.frac (890479046557266707851306392680760772909146347163024221542617693771728419245751028480155637561) (2666059853988469910270701611609547279082802461999374338132195092051190553627222935152505765195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2666059853988469910270701611609547279082802461999374338132195092051190553627222935152505765195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2666059853988469910270701611609547279082802461999374338132195092051190553627222935152505765195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (890479046557266707851306392680760772909146347163024221542617693771728419245751028480155637561 : Int) * 2666059853988469910270701611609547279082802461999374338132195092051190553627222935152505765195 = (890479046557266707851306392680760772909146347163024221542617693771728419245751028480155637561 : Int) * 2666059853988469910270701611609547279082802461999374338132195092051190553627222935152505765195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082P02LogY ^ 2) * q11EdgeS003G017082P02LogH2)) = q11EdgeS003G017082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P02LogY ^ 2) 1 4 q11EdgeS003G017082P02LogH2 q11EdgeS003G017082P02LogH1 q11EdgeS003G017082P02LogH2_exact hBridge32
theorem q11EdgeS003G017082P02LogH0_exact : hsum (q11EdgeS003G017082P02LogY ^ 2) 0 6 = q11EdgeS003G017082P02LogH0 := by
  have hBridge1 : q11EdgeS003G017082P02LogY = N3.frac (-15046704853) (259831202091) := rfl
  have hInt2 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15046704853 : Int) * (-15046704853 : Int) * (67512253580054082772281 : Int) = (226403326933293751609 : Int) * 259831202091 * 259831202091 := rfl
  have hBridge6 : (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogY) = N3.frac (226403326933293751609) (67512253580054082772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P02LogY ^ 2) = (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogY) := pow_two q11EdgeS003G017082P02LogY
  have hBridge8 : (q11EdgeS003G017082P02LogY ^ 2) = N3.frac (226403326933293751609) (67512253580054082772281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P02LogH0 = N3.frac (180193316340776495448583471077434547326517681672173291512650243641151112823004334334988602745665527135679097805145444) (179991708922071542886366228175255218712763968482930212477421036934885097599419733961114624608821051547405580840559795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P02LogH1 = N3.frac (890479046557266707851306392680760772909146347163024221542617693771728419245751028480155637561) (2666059853988469910270701611609547279082802461999374338132195092051190553627222935152505765195) := rfl
  have hInt19 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2666059853988469910270701611609547279082802461999374338132195092051190553627222935152505765195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (179991708922071542886366228175255218712763968482930212477421036934885097599419733961114624608821051547405580840559795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (226403326933293751609 : Int) * (890479046557266707851306392680760772909146347163024221542617693771728419245751028480155637561 : Int) * (179991708922071542886366228175255218712763968482930212477421036934885097599419733961114624608821051547405580840559795 : Int) = (201607418704952562217242902179328613753713189243079035229206706266015223584600373873978136844475588273516964585649 : Int) * 67512253580054082772281 * 2666059853988469910270701611609547279082802461999374338132195092051190553627222935152505765195 := rfl
  have hBridge23 : ((q11EdgeS003G017082P02LogY ^ 2) * q11EdgeS003G017082P02LogH1) = N3.frac (201607418704952562217242902179328613753713189243079035229206706266015223584600373873978136844475588273516964585649) (179991708922071542886366228175255218712763968482930212477421036934885097599419733961114624608821051547405580840559795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (179991708922071542886366228175255218712763968482930212477421036934885097599419733961114624608821051547405580840559795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (179991708922071542886366228175255218712763968482930212477421036934885097599419733961114624608821051547405580840559795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 179991708922071542886366228175255218712763968482930212477421036934885097599419733961114624608821051547405580840559795 + (201607418704952562217242902179328613753713189243079035229206706266015223584600373873978136844475588273516964585649 : Int) * 1) * (179991708922071542886366228175255218712763968482930212477421036934885097599419733961114624608821051547405580840559795 : Int) = (180193316340776495448583471077434547326517681672173291512650243641151112823004334334988602745665527135679097805145444 : Int) * 1 * 179991708922071542886366228175255218712763968482930212477421036934885097599419733961114624608821051547405580840559795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082P02LogY ^ 2) * q11EdgeS003G017082P02LogH1)) = N3.frac (180193316340776495448583471077434547326517681672173291512650243641151112823004334334988602745665527135679097805145444) (179991708922071542886366228175255218712763968482930212477421036934885097599419733961114624608821051547405580840559795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (179991708922071542886366228175255218712763968482930212477421036934885097599419733961114624608821051547405580840559795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (179991708922071542886366228175255218712763968482930212477421036934885097599419733961114624608821051547405580840559795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (180193316340776495448583471077434547326517681672173291512650243641151112823004334334988602745665527135679097805145444 : Int) * 179991708922071542886366228175255218712763968482930212477421036934885097599419733961114624608821051547405580840559795 = (180193316340776495448583471077434547326517681672173291512650243641151112823004334334988602745665527135679097805145444 : Int) * 179991708922071542886366228175255218712763968482930212477421036934885097599419733961114624608821051547405580840559795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082P02LogY ^ 2) * q11EdgeS003G017082P02LogH1)) = q11EdgeS003G017082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P02LogY ^ 2) 0 5 q11EdgeS003G017082P02LogH1 q11EdgeS003G017082P02LogH0 q11EdgeS003G017082P02LogH1_exact hBridge32
theorem q11EdgeS003G017082P02LogP0_exact : (q11EdgeS003G017082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G017082P02LogP0 := by
  have hBridge1 : q11EdgeS003G017082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G017082P02LogP1_exact : (q11EdgeS003G017082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G017082P02LogP1 := by
  have hBridge1 : q11EdgeS003G017082P02LogP1 = N3.frac (226403326933293751609) (67512253580054082772281) := rfl
  have hBridge2 : q11EdgeS003G017082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082P02LogY = N3.frac (-15046704853) (259831202091) := rfl
  have hInt4 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15046704853 : Int) * (-15046704853 : Int) * (67512253580054082772281 : Int) = (226403326933293751609 : Int) * 259831202091 * 259831202091 := rfl
  have hBridge8 : (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogY) = N3.frac (226403326933293751609) (67512253580054082772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P02LogY ^ 2) = (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogY) := pow_two q11EdgeS003G017082P02LogY
  have hBridge10 : (q11EdgeS003G017082P02LogY ^ 2) = N3.frac (226403326933293751609) (67512253580054082772281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (226403326933293751609 : Int) * (67512253580054082772281 : Int) = (226403326933293751609 : Int) * 1 * 67512253580054082772281 := rfl
  have hBridge15 : (q11EdgeS003G017082P02LogP0 * (q11EdgeS003G017082P02LogY ^ 2)) = N3.frac (226403326933293751609) (67512253580054082772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (226403326933293751609 : Int) * 67512253580054082772281 = (226403326933293751609 : Int) * 67512253580054082772281 := rfl
  have hBridge19 : (q11EdgeS003G017082P02LogP0 * (q11EdgeS003G017082P02LogY ^ 2)) = q11EdgeS003G017082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P02LogY ^ 2) 0 q11EdgeS003G017082P02LogP0 q11EdgeS003G017082P02LogP1 q11EdgeS003G017082P02LogP0_exact hBridge19
theorem q11EdgeS003G017082P02LogP2_exact : (q11EdgeS003G017082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G017082P02LogP2 := by
  have hBridge1 : q11EdgeS003G017082P02LogP2 = N3.frac (51258466446463895869628129860401790088881) (4557904383457525316073091458978217598501942961) := rfl
  have hBridge2 : q11EdgeS003G017082P02LogP1 = N3.frac (226403326933293751609) (67512253580054082772281) := rfl
  have hBridge3 : q11EdgeS003G017082P02LogY = N3.frac (-15046704853) (259831202091) := rfl
  have hInt4 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15046704853 : Int) * (-15046704853 : Int) * (67512253580054082772281 : Int) = (226403326933293751609 : Int) * 259831202091 * 259831202091 := rfl
  have hBridge8 : (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogY) = N3.frac (226403326933293751609) (67512253580054082772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P02LogY ^ 2) = (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogY) := pow_two q11EdgeS003G017082P02LogY
  have hBridge10 : (q11EdgeS003G017082P02LogY ^ 2) = N3.frac (226403326933293751609) (67512253580054082772281) := hBridge9.trans hBridge8
  have hInt11 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4557904383457525316073091458978217598501942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (226403326933293751609 : Int) * (226403326933293751609 : Int) * (4557904383457525316073091458978217598501942961 : Int) = (51258466446463895869628129860401790088881 : Int) * 67512253580054082772281 * 67512253580054082772281 := rfl
  have hBridge15 : (q11EdgeS003G017082P02LogP1 * (q11EdgeS003G017082P02LogY ^ 2)) = N3.frac (51258466446463895869628129860401790088881) (4557904383457525316073091458978217598501942961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4557904383457525316073091458978217598501942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4557904383457525316073091458978217598501942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51258466446463895869628129860401790088881 : Int) * 4557904383457525316073091458978217598501942961 = (51258466446463895869628129860401790088881 : Int) * 4557904383457525316073091458978217598501942961 := rfl
  have hBridge19 : (q11EdgeS003G017082P02LogP1 * (q11EdgeS003G017082P02LogY ^ 2)) = q11EdgeS003G017082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P02LogY ^ 2) 1 q11EdgeS003G017082P02LogP1 q11EdgeS003G017082P02LogP2 q11EdgeS003G017082P02LogP1_exact hBridge19
theorem q11EdgeS003G017082P02LogP3_exact : (q11EdgeS003G017082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G017082P02LogP3 := by
  have hBridge1 : q11EdgeS003G017082P02LogP3 = N3.frac (11605087336978033415345807111690037849609518142357062046759529) (307714396529624510402845305438174567761009406301047097647895813864041) := rfl
  have hBridge2 : q11EdgeS003G017082P02LogP2 = N3.frac (51258466446463895869628129860401790088881) (4557904383457525316073091458978217598501942961) := rfl
  have hBridge3 : q11EdgeS003G017082P02LogY = N3.frac (-15046704853) (259831202091) := rfl
  have hInt4 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15046704853 : Int) * (-15046704853 : Int) * (67512253580054082772281 : Int) = (226403326933293751609 : Int) * 259831202091 * 259831202091 := rfl
  have hBridge8 : (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogY) = N3.frac (226403326933293751609) (67512253580054082772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P02LogY ^ 2) = (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogY) := pow_two q11EdgeS003G017082P02LogY
  have hBridge10 : (q11EdgeS003G017082P02LogY ^ 2) = N3.frac (226403326933293751609) (67512253580054082772281) := hBridge9.trans hBridge8
  have hInt11 : (4557904383457525316073091458978217598501942961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (307714396529624510402845305438174567761009406301047097647895813864041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51258466446463895869628129860401790088881 : Int) * (226403326933293751609 : Int) * (307714396529624510402845305438174567761009406301047097647895813864041 : Int) = (11605087336978033415345807111690037849609518142357062046759529 : Int) * 4557904383457525316073091458978217598501942961 * 67512253580054082772281 := rfl
  have hBridge15 : (q11EdgeS003G017082P02LogP2 * (q11EdgeS003G017082P02LogY ^ 2)) = N3.frac (11605087336978033415345807111690037849609518142357062046759529) (307714396529624510402845305438174567761009406301047097647895813864041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (307714396529624510402845305438174567761009406301047097647895813864041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (307714396529624510402845305438174567761009406301047097647895813864041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11605087336978033415345807111690037849609518142357062046759529 : Int) * 307714396529624510402845305438174567761009406301047097647895813864041 = (11605087336978033415345807111690037849609518142357062046759529 : Int) * 307714396529624510402845305438174567761009406301047097647895813864041 := rfl
  have hBridge19 : (q11EdgeS003G017082P02LogP2 * (q11EdgeS003G017082P02LogY ^ 2)) = q11EdgeS003G017082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P02LogY ^ 2) 2 q11EdgeS003G017082P02LogP2 q11EdgeS003G017082P02LogP3 q11EdgeS003G017082P02LogP2_exact hBridge19
theorem q11EdgeS003G017082P02LogP4_exact : (q11EdgeS003G017082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G017082P02LogP4 := by
  have hBridge1 : q11EdgeS003G017082P02LogP4 = N3.frac (2627430382443265052651758169272129681554750613700254449769895855448843001879832161) (20774492368741323976135337233321147629216642561034085751679442275723562755536802092097447521) := rfl
  have hBridge2 : q11EdgeS003G017082P02LogP3 = N3.frac (11605087336978033415345807111690037849609518142357062046759529) (307714396529624510402845305438174567761009406301047097647895813864041) := rfl
  have hBridge3 : q11EdgeS003G017082P02LogY = N3.frac (-15046704853) (259831202091) := rfl
  have hInt4 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15046704853 : Int) * (-15046704853 : Int) * (67512253580054082772281 : Int) = (226403326933293751609 : Int) * 259831202091 * 259831202091 := rfl
  have hBridge8 : (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogY) = N3.frac (226403326933293751609) (67512253580054082772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P02LogY ^ 2) = (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogY) := pow_two q11EdgeS003G017082P02LogY
  have hBridge10 : (q11EdgeS003G017082P02LogY ^ 2) = N3.frac (226403326933293751609) (67512253580054082772281) := hBridge9.trans hBridge8
  have hInt11 : (307714396529624510402845305438174567761009406301047097647895813864041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20774492368741323976135337233321147629216642561034085751679442275723562755536802092097447521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11605087336978033415345807111690037849609518142357062046759529 : Int) * (226403326933293751609 : Int) * (20774492368741323976135337233321147629216642561034085751679442275723562755536802092097447521 : Int) = (2627430382443265052651758169272129681554750613700254449769895855448843001879832161 : Int) * 307714396529624510402845305438174567761009406301047097647895813864041 * 67512253580054082772281 := rfl
  have hBridge15 : (q11EdgeS003G017082P02LogP3 * (q11EdgeS003G017082P02LogY ^ 2)) = N3.frac (2627430382443265052651758169272129681554750613700254449769895855448843001879832161) (20774492368741323976135337233321147629216642561034085751679442275723562755536802092097447521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20774492368741323976135337233321147629216642561034085751679442275723562755536802092097447521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20774492368741323976135337233321147629216642561034085751679442275723562755536802092097447521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2627430382443265052651758169272129681554750613700254449769895855448843001879832161 : Int) * 20774492368741323976135337233321147629216642561034085751679442275723562755536802092097447521 = (2627430382443265052651758169272129681554750613700254449769895855448843001879832161 : Int) * 20774492368741323976135337233321147629216642561034085751679442275723562755536802092097447521 := rfl
  have hBridge19 : (q11EdgeS003G017082P02LogP3 * (q11EdgeS003G017082P02LogY ^ 2)) = q11EdgeS003G017082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P02LogY ^ 2) 3 q11EdgeS003G017082P02LogP3 q11EdgeS003G017082P02LogP4 q11EdgeS003G017082P02LogP3_exact hBridge19
theorem q11EdgeS003G017082P02LogP5_exact : (q11EdgeS003G017082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G017082P02LogP5 := by
  have hBridge1 : q11EdgeS003G017082P02LogP5 = N3.frac (594858979870771572941867657855401454617115965385674462670909945170875428198489303375041482934943697049) (1402532796795362671841814765001988717242316637529326330992891196895208552722751173722971100847956245823939590965401) := rfl
  have hBridge2 : q11EdgeS003G017082P02LogP4 = N3.frac (2627430382443265052651758169272129681554750613700254449769895855448843001879832161) (20774492368741323976135337233321147629216642561034085751679442275723562755536802092097447521) := rfl
  have hBridge3 : q11EdgeS003G017082P02LogY = N3.frac (-15046704853) (259831202091) := rfl
  have hInt4 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15046704853 : Int) * (-15046704853 : Int) * (67512253580054082772281 : Int) = (226403326933293751609 : Int) * 259831202091 * 259831202091 := rfl
  have hBridge8 : (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogY) = N3.frac (226403326933293751609) (67512253580054082772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P02LogY ^ 2) = (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogY) := pow_two q11EdgeS003G017082P02LogY
  have hBridge10 : (q11EdgeS003G017082P02LogY ^ 2) = N3.frac (226403326933293751609) (67512253580054082772281) := hBridge9.trans hBridge8
  have hInt11 : (20774492368741323976135337233321147629216642561034085751679442275723562755536802092097447521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1402532796795362671841814765001988717242316637529326330992891196895208552722751173722971100847956245823939590965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2627430382443265052651758169272129681554750613700254449769895855448843001879832161 : Int) * (226403326933293751609 : Int) * (1402532796795362671841814765001988717242316637529326330992891196895208552722751173722971100847956245823939590965401 : Int) = (594858979870771572941867657855401454617115965385674462670909945170875428198489303375041482934943697049 : Int) * 20774492368741323976135337233321147629216642561034085751679442275723562755536802092097447521 * 67512253580054082772281 := rfl
  have hBridge15 : (q11EdgeS003G017082P02LogP4 * (q11EdgeS003G017082P02LogY ^ 2)) = N3.frac (594858979870771572941867657855401454617115965385674462670909945170875428198489303375041482934943697049) (1402532796795362671841814765001988717242316637529326330992891196895208552722751173722971100847956245823939590965401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1402532796795362671841814765001988717242316637529326330992891196895208552722751173722971100847956245823939590965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1402532796795362671841814765001988717242316637529326330992891196895208552722751173722971100847956245823939590965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (594858979870771572941867657855401454617115965385674462670909945170875428198489303375041482934943697049 : Int) * 1402532796795362671841814765001988717242316637529326330992891196895208552722751173722971100847956245823939590965401 = (594858979870771572941867657855401454617115965385674462670909945170875428198489303375041482934943697049 : Int) * 1402532796795362671841814765001988717242316637529326330992891196895208552722751173722971100847956245823939590965401 := rfl
  have hBridge19 : (q11EdgeS003G017082P02LogP4 * (q11EdgeS003G017082P02LogY ^ 2)) = q11EdgeS003G017082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P02LogY ^ 2) 4 q11EdgeS003G017082P02LogP4 q11EdgeS003G017082P02LogP5 q11EdgeS003G017082P02LogP4_exact hBridge19
theorem q11EdgeS003G017082P02LogP6_exact : (q11EdgeS003G017082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G017082P02LogP6 := by
  have hBridge1 : q11EdgeS003G017082P02LogP6 = N3.frac (134678052098887903302185457706678575657602753915421485100562758884082604354126987405694807377592905778986340074049552301841) (94688149831590988931316641708140400081551585223839571453567479836557454265634669774004765765715260009836529603504777100502062067232849681) := rfl
  have hBridge2 : q11EdgeS003G017082P02LogP5 = N3.frac (594858979870771572941867657855401454617115965385674462670909945170875428198489303375041482934943697049) (1402532796795362671841814765001988717242316637529326330992891196895208552722751173722971100847956245823939590965401) := rfl
  have hBridge3 : q11EdgeS003G017082P02LogY = N3.frac (-15046704853) (259831202091) := rfl
  have hInt4 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15046704853 : Int) * (-15046704853 : Int) * (67512253580054082772281 : Int) = (226403326933293751609 : Int) * 259831202091 * 259831202091 := rfl
  have hBridge8 : (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogY) = N3.frac (226403326933293751609) (67512253580054082772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P02LogY ^ 2) = (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogY) := pow_two q11EdgeS003G017082P02LogY
  have hBridge10 : (q11EdgeS003G017082P02LogY ^ 2) = N3.frac (226403326933293751609) (67512253580054082772281) := hBridge9.trans hBridge8
  have hInt11 : (1402532796795362671841814765001988717242316637529326330992891196895208552722751173722971100847956245823939590965401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (94688149831590988931316641708140400081551585223839571453567479836557454265634669774004765765715260009836529603504777100502062067232849681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (594858979870771572941867657855401454617115965385674462670909945170875428198489303375041482934943697049 : Int) * (226403326933293751609 : Int) * (94688149831590988931316641708140400081551585223839571453567479836557454265634669774004765765715260009836529603504777100502062067232849681 : Int) = (134678052098887903302185457706678575657602753915421485100562758884082604354126987405694807377592905778986340074049552301841 : Int) * 1402532796795362671841814765001988717242316637529326330992891196895208552722751173722971100847956245823939590965401 * 67512253580054082772281 := rfl
  have hBridge15 : (q11EdgeS003G017082P02LogP5 * (q11EdgeS003G017082P02LogY ^ 2)) = N3.frac (134678052098887903302185457706678575657602753915421485100562758884082604354126987405694807377592905778986340074049552301841) (94688149831590988931316641708140400081551585223839571453567479836557454265634669774004765765715260009836529603504777100502062067232849681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (94688149831590988931316641708140400081551585223839571453567479836557454265634669774004765765715260009836529603504777100502062067232849681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (94688149831590988931316641708140400081551585223839571453567479836557454265634669774004765765715260009836529603504777100502062067232849681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (134678052098887903302185457706678575657602753915421485100562758884082604354126987405694807377592905778986340074049552301841 : Int) * 94688149831590988931316641708140400081551585223839571453567479836557454265634669774004765765715260009836529603504777100502062067232849681 = (134678052098887903302185457706678575657602753915421485100562758884082604354126987405694807377592905778986340074049552301841 : Int) * 94688149831590988931316641708140400081551585223839571453567479836557454265634669774004765765715260009836529603504777100502062067232849681 := rfl
  have hBridge19 : (q11EdgeS003G017082P02LogP5 * (q11EdgeS003G017082P02LogY ^ 2)) = q11EdgeS003G017082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P02LogY ^ 2) 5 q11EdgeS003G017082P02LogP5 q11EdgeS003G017082P02LogP6 q11EdgeS003G017082P02LogP5_exact hBridge19
def q11EdgeS003G017082P02LogPositive : QI := ⟨((698379855687 : Rat) / 549755813888), ((87297481961 : Rat) / 68719476736)⟩
theorem q11EdgeS003G017082P02LogPositive_exact : logPos q11EdgeS003G017082P02LogArgument q11EdgeS003G017082P02LogK = q11EdgeS003G017082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G017082P02LogArgument q11EdgeS003G017082P02LogK q11EdgeS003G017082P02LogDown q11EdgeS003G017082P02LogUp q11EdgeS003G017082P02LogY q11EdgeS003G017082P02LogH0 q11EdgeS003G017082P02LogP6 q11EdgeS003G017082P02LogPositive
    q11EdgeS003G017082P02LogDown_exact q11EdgeS003G017082P02LogUp_exact q11EdgeS003G017082P02LogY_exact q11EdgeS003G017082P02LogH0_exact q11EdgeS003G017082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P02LogDown = N3.frac (122392248619) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G017082P02LogUp = N3.frac (979137988953) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G017082P02LogY = N3.frac (-15046704853) (259831202091) := rfl
  have hBridge7 : q11EdgeS003G017082P02LogH0 = N3.frac (180193316340776495448583471077434547326517681672173291512650243641151112823004334334988602745665527135679097805145444) (179991708922071542886366228175255218712763968482930212477421036934885097599419733961114624608821051547405580840559795) := rfl
  have hBridge8 : q11EdgeS003G017082P02LogP6 = N3.frac (134678052098887903302185457706678575657602753915421485100562758884082604354126987405694807377592905778986340074049552301841) (94688149831590988931316641708140400081551585223839571453567479836557454265634669774004765765715260009836529603504777100502062067232849681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (122392248619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122392248618 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G017082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (259831202091 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259831202090 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-15046704853 : Int) * 1 < (0 : Int) * 259831202091 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15046704852 rfl
  have hBridge16 : q11EdgeS003G017082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G017082P02LogY) = N3.frac (15046704853) (259831202091) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-15046704853) (259831202091))
  have hInt18 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (179991708922071542886366228175255218712763968482930212477421036934885097599419733961114624608821051547405580840559795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46767462095635218830067596881642156898858579576071394722070355222322905002219087859183829962350184465869067742124729744214531345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-15046704853 : Int) * (180193316340776495448583471077434547326517681672173291512650243641151112823004334334988602745665527135679097805145444 : Int) * (46767462095635218830067596881642156898858579576071394722070355222322905002219087859183829962350184465869067742124729744214531345 : Int) = (-2711315647462925895854533326236419542047771776406999020460378131886940839820249847478307536632894611867225870395343600605639732 : Int) * 259831202091 * 179991708922071542886366228175255218712763968482930212477421036934885097599419733961114624608821051547405580840559795 := rfl
  have hBridge22 : (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogH0) = N3.frac (-2711315647462925895854533326236419542047771776406999020460378131886940839820249847478307536632894611867225870395343600605639732) (46767462095635218830067596881642156898858579576071394722070355222322905002219087859183829962350184465869067742124729744214531345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46767462095635218830067596881642156898858579576071394722070355222322905002219087859183829962350184465869067742124729744214531345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46767462095635218830067596881642156898858579576071394722070355222322905002219087859183829962350184465869067742124729744214531345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2711315647462925895854533326236419542047771776406999020460378131886940839820249847478307536632894611867225870395343600605639732 : Int) * (46767462095635218830067596881642156898858579576071394722070355222322905002219087859183829962350184465869067742124729744214531345 : Int) = (-5422631294925851791709066652472839084095543552813998040920756263773881679640499694956615073265789223734451740790687201211279464 : Int) * 1 * 46767462095635218830067596881642156898858579576071394722070355222322905002219087859183829962350184465869067742124729744214531345 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogH0)) = N3.frac (-5422631294925851791709066652472839084095543552813998040920756263773881679640499694956615073265789223734451740790687201211279464) (46767462095635218830067596881642156898858579576071394722070355222322905002219087859183829962350184465869067742124729744214531345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (94688149831590988931316641708140400081551585223839571453567479836557454265634669774004765765715260009836529603504777100502062067232849681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24602935794515005861067478450379267733391222821136869161314726476318127549026611878425481592068680082778445971282353840684460306553403794617735882971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15046704853 : Int) * (134678052098887903302185457706678575657602753915421485100562758884082604354126987405694807377592905778986340074049552301841 : Int) * (24602935794515005861067478450379267733391222821136869161314726476318127549026611878425481592068680082778445971282353840684460306553403794617735882971 : Int) = (2026460900108923450519988651981106774858379023685337211403104857132194587388121471975537938005327378843045508612909777982588295534373 : Int) * 259831202091 * 94688149831590988931316641708140400081551585223839571453567479836557454265634669774004765765715260009836529603504777100502062067232849681 := rfl
  have hBridge32 : ((-q11EdgeS003G017082P02LogY) * q11EdgeS003G017082P02LogP6) = N3.frac (2026460900108923450519988651981106774858379023685337211403104857132194587388121471975537938005327378843045508612909777982588295534373) (24602935794515005861067478450379267733391222821136869161314726476318127549026611878425481592068680082778445971282353840684460306553403794617735882971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (259831202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-15046704853 : Int) * (-15046704853 : Int) * (67512253580054082772281 : Int) = (226403326933293751609 : Int) * 259831202091 * 259831202091 := rfl
  have hBridge37 : (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogY) = N3.frac (226403326933293751609) (67512253580054082772281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G017082P02LogY ^ 2) = (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogY) := pow_two q11EdgeS003G017082P02LogY
  have hBridge39 : (q11EdgeS003G017082P02LogY ^ 2) = N3.frac (226403326933293751609) (67512253580054082772281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 67512253580054082772281 - (226403326933293751609 : Int) * 1) * (67512253580054082772281 : Int) = (67285850253120789020672 : Int) * 1 * 67512253580054082772281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G017082P02LogY ^ 2)) = N3.frac (67285850253120789020672) (67512253580054082772281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (24602935794515005861067478450379267733391222821136869161314726476318127549026611878425481592068680082778445971282353840684460306553403794617735882971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (67512253580054082772281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (24520429490535692688768785739225819837221480175637301171592460677766500285372823814956875329259779842439714267645207203007242765188475500654810365952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (67285850253120789020672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2026460900108923450519988651981106774858379023685337211403104857132194587388121471975537938005327378843045508612909777982588295534373 : Int) * 67512253580054082772281 * (24520429490535692688768785739225819837221480175637301171592460677766500285372823814956875329259779842439714267645207203007242765188475500654810365952 : Int) = (2026460900108923450519988651981106774858379023685337211403104857132194587388121471975537938005327378843045508612909777982588295534373 : Int) * 24602935794515005861067478450379267733391222821136869161314726476318127549026611878425481592068680082778445971282353840684460306553403794617735882971 * (67285850253120789020672 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G017082P02LogY) * q11EdgeS003G017082P02LogP6) / ((1 : Rat) - (q11EdgeS003G017082P02LogY ^ 2))) = N3.frac (2026460900108923450519988651981106774858379023685337211403104857132194587388121471975537938005327378843045508612909777982588295534373) (24520429490535692688768785739225819837221480175637301171592460677766500285372823814956875329259779842439714267645207203007242765188475500654810365952) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24520429490535692688768785739225819837221480175637301171592460677766500285372823814956875329259779842439714267645207203007242765188475500654810365952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12260214745267846344384392869612909918610740087818650585796230338883250142686411907478437664629889921219857133822603601503621382594237750327405182976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2026460900108923450519988651981106774858379023685337211403104857132194587388121471975537938005327378843045508612909777982588295534373 : Int) * (12260214745267846344384392869612909918610740087818650585796230338883250142686411907478437664629889921219857133822603601503621382594237750327405182976 : Int) = (2026460900108923450519988651981106774858379023685337211403104857132194587388121471975537938005327378843045508612909777982588295534373 : Int) * 1 * 24520429490535692688768785739225819837221480175637301171592460677766500285372823814956875329259779842439714267645207203007242765188475500654810365952 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G017082P02LogY) * q11EdgeS003G017082P02LogP6) / ((1 : Rat) - (q11EdgeS003G017082P02LogY ^ 2)))) = N3.frac (2026460900108923450519988651981106774858379023685337211403104857132194587388121471975537938005327378843045508612909777982588295534373) (12260214745267846344384392869612909918610740087818650585796230338883250142686411907478437664629889921219857133822603601503621382594237750327405182976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G017082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G017082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G017082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G017082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((979137988953 : Int) * 137438953472 - (122392248619 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS003G017082P02LogUp - q11EdgeS003G017082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (979137988952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (122392248619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (979137988952 : Int) = (1 : Int) * 1099511627776 * (122392248619 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G017082P02LogUp - q11EdgeS003G017082P02LogDown) / q11EdgeS003G017082P02LogDown) = N3.frac (1) (979137988952) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (46767462095635218830067596881642156898858579576071394722070355222322905002219087859183829962350184465869067742124729744214531345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12260214745267846344384392869612909918610740087818650585796230338883250142686411907478437664629889921219857133822603601503621382594237750327405182976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4720182676928120842587991254800970318665134933810180475531548680470051304934268584379198500882507619669644996521702386578894232298781533876050995445760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5422631294925851791709066652472839084095543552813998040920756263773881679640499694956615073265789223734451740790687201211279464 : Int) * 12260214745267846344384392869612909918610740087818650585796230338883250142686411907478437664629889921219857133822603601503621382594237750327405182976 - (2026460900108923450519988651981106774858379023685337211403104857132194587388121471975537938005327378843045508612909777982588295534373 : Int) * 46767462095635218830067596881642156898858579576071394722070355222322905002219087859183829962350184465869067742124729744214531345) * (4720182676928120842587991254800970318665134933810180475531548680470051304934268584379198500882507619669644996521702386578894232298781533876050995445760 : Int) = (-547299535932401785265927699777717546374101690285102743126304066660231764314004453236734283752827273054534054266530964115554990367079972472418778353317 : Int) * 46767462095635218830067596881642156898858579576071394722070355222322905002219087859183829962350184465869067742124729744214531345 * 12260214745267846344384392869612909918610740087818650585796230338883250142686411907478437664629889921219857133822603601503621382594237750327405182976 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082P02LogY) * q11EdgeS003G017082P02LogP6) / ((1 : Rat) - (q11EdgeS003G017082P02LogY ^ 2))))) = N3.frac (-547299535932401785265927699777717546374101690285102743126304066660231764314004453236734283752827273054534054266530964115554990367079972472418778353317) (4720182676928120842587991254800970318665134933810180475531548680470051304934268584379198500882507619669644996521702386578894232298781533876050995445760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G017082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4720182676928120842587991254800970318665134933810180475531548680470051304934268584379198500882507619669644996521702386578894232298781533876050995445760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (450151698773204883822249532203766853205216878300684020569949024245267038815905435979766702736140024153675555851145018251313613157156136882405376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-547299535932401785265927699777717546374101690285102743126304066660231764314004453236734283752827273054534054266530964115554990367079972472418778353317 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4720182676928120842587991254800970318665134933810180475531548680470051304934268584379198500882507619669644996521702386578894232298781533876050995445760) * (450151698773204883822249532203766853205216878300684020569949024245267038815905435979766702736140024153675555851145018251313613157156136882405376000000000000000000000 : Int) = (571848210577854400948220474722365337119561807705735006573676539742764754818822302045812605094397908937526361554268237857540783130861593321286721998419595513867748459 : Int) * 4720182676928120842587991254800970318665134933810180475531548680470051304934268584379198500882507619669644996521702386578894232298781533876050995445760 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082P02LogY) * q11EdgeS003G017082P02LogP6) / ((1 : Rat) - (q11EdgeS003G017082P02LogY ^ 2))))) + ((q11EdgeS003G017082P02LogK : Rat) * L2.lo)) = N3.frac (571848210577854400948220474722365337119561807705735006573676539742764754818822302045812605094397908937526361554268237857540783130861593321286721998419595513867748459) (450151698773204883822249532203766853205216878300684020569949024245267038815905435979766702736140024153675555851145018251313613157156136882405376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (46767462095635218830067596881642156898858579576071394722070355222322905002219087859183829962350184465869067742124729744214531345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12260214745267846344384392869612909918610740087818650585796230338883250142686411907478437664629889921219857133822603601503621382594237750327405182976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4720182676928120842587991254800970318665134933810180475531548680470051304934268584379198500882507619669644996521702386578894232298781533876050995445760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5422631294925851791709066652472839084095543552813998040920756263773881679640499694956615073265789223734451740790687201211279464 : Int) * 12260214745267846344384392869612909918610740087818650585796230338883250142686411907478437664629889921219857133822603601503621382594237750327405182976 + (2026460900108923450519988651981106774858379023685337211403104857132194587388121471975537938005327378843045508612909777982588295534373 : Int) * 46767462095635218830067596881642156898858579576071394722070355222322905002219087859183829962350184465869067742124729744214531345) * (4720182676928120842587991254800970318665134933810180475531548680470051304934268584379198500882507619669644996521702386578894232298781533876050995445760 : Int) = (-547299535932400224891034615906660645982839664832886102174455828950578983923264461446901994899293851890321790164449254970513358426550925879431216886107 : Int) * 46767462095635218830067596881642156898858579576071394722070355222322905002219087859183829962350184465869067742124729744214531345 * 12260214745267846344384392869612909918610740087818650585796230338883250142686411907478437664629889921219857133822603601503621382594237750327405182976 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082P02LogY) * q11EdgeS003G017082P02LogP6) / ((1 : Rat) - (q11EdgeS003G017082P02LogY ^ 2))))) = N3.frac (-547299535932400224891034615906660645982839664832886102174455828950578983923264461446901994899293851890321790164449254970513358426550925879431216886107) (4720182676928120842587991254800970318665134933810180475531548680470051304934268584379198500882507619669644996521702386578894232298781533876050995445760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4720182676928120842587991254800970318665134933810180475531548680470051304934268584379198500882507619669644996521702386578894232298781533876050995445760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (979137988952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4720182676928120842587991254800970318665134933810180475531548680470051304934268584379198500882507619669644996521702386578894232298781533876050995445760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-547299535932400224891034615906660645982839664832886102174455828950578983923264461446901994899293851890321790164449254970513358426550925879431216886107 : Int) * 979137988952 + (1 : Int) * 4720182676928120842587991254800970318665134933810180475531548680470051304934268584379198500882507619669644996521702386578894232298781533876050995445760) * (4720182676928120842587991254800970318665134933810180475531548680470051304934268584379198500882507619669644996521702386578894232298781533876050995445760 : Int) = (-547299535927579471605810466565357996941016513313154141078258064522761403481080948979632095944522367019754135278517857990422935807249169303397411451227 : Int) * 4720182676928120842587991254800970318665134933810180475531548680470051304934268584379198500882507619669644996521702386578894232298781533876050995445760 * 979137988952 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082P02LogY) * q11EdgeS003G017082P02LogP6) / ((1 : Rat) - (q11EdgeS003G017082P02LogY ^ 2))))) + ((q11EdgeS003G017082P02LogUp - q11EdgeS003G017082P02LogDown) / q11EdgeS003G017082P02LogDown)) = N3.frac (-547299535927579471605810466565357996941016513313154141078258064522761403481080948979632095944522367019754135278517857990422935807249169303397411451227) (4720182676928120842587991254800970318665134933810180475531548680470051304934268584379198500882507619669644996521702386578894232298781533876050995445760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G017082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4720182676928120842587991254800970318665134933810180475531548680470051304934268584379198500882507619669644996521702386578894232298781533876050995445760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (450151698773204883822249532203766853205216878300684020569949024245267038815905435979766702736140024153675555851145018251313613157156136882405376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-547299535927579471605810466565357996941016513313154141078258064522761403481080948979632095944522367019754135278517857990422935807249169303397411451227 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 4720182676928120842587991254800970318665134933810180475531548680470051304934268584379198500882507619669644996521702386578894232298781533876050995445760) * (450151698773204883822249532203766853205216878300684020569949024245267038815905435979766702736140024153675555851145018251313613157156136882405376000000000000000000000 : Int) = (571848210578314292617451660498714957091624982857707829019105032480066650130558084823412158242493368227414582912546333233028238933099505303077184050448972790073965461 : Int) * 4720182676928120842587991254800970318665134933810180475531548680470051304934268584379198500882507619669644996521702386578894232298781533876050995445760 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082P02LogY) * q11EdgeS003G017082P02LogP6) / ((1 : Rat) - (q11EdgeS003G017082P02LogY ^ 2))))) + ((q11EdgeS003G017082P02LogUp - q11EdgeS003G017082P02LogDown) / q11EdgeS003G017082P02LogDown)) + ((q11EdgeS003G017082P02LogK : Rat) * L2.hi)) = N3.frac (571848210578314292617451660498714957091624982857707829019105032480066650130558084823412158242493368227414582912546333233028238933099505303077184050448972790073965461) (450151698773204883822249532203766853205216878300684020569949024245267038815905435979766702736140024153675555851145018251313613157156136882405376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (450151698773204883822249532203766853205216878300684020569949024245267038815905435979766702736140024153675555851145018251313613157156136882405376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1396759711374 : Int) * 450151698773204883822249532203766853205216878300684020569949024245267038815905435979766702736140024153675555851145018251313613157156136882405376000000000000000000000 ≤ (571848210577854400948220474722365337119561807705735006573676539742764754818822302045812605094397908937526361554268237857540783130861593321286721998419595513867748459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 272070551570793532179465450781444596037100930273274602758314567425117806106377734413918778812970471559842967157048746772937439527524694671570538908235289743205597184 rfl
  have hInt115 : (571848210577854400948220474722365337119561807705735006573676539742764754818822302045812605094397908937526361554268237857540783130861593321286721998419595513867748459 : Int) * 1099511627776 < ((1396759711374 : Int)+1) * 450151698773204883822249532203766853205216878300684020569949024245267038815905435979766702736140024153675555851145018251313613157156136882405376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178081147202411351642784081422322257168115948027409417811634456820149232709527701565847923923169552593832588694096271478376173629631442210834837091764710256794402815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082P02LogY) * q11EdgeS003G017082P02LogP6) / ((1 : Rat) - (q11EdgeS003G017082P02LogY ^ 2))))) + ((q11EdgeS003G017082P02LogK : Rat) * L2.lo))) = N3.frac (1396759711374) 1099511627776 := root129_rdn_cert (1396759711374 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (450151698773204883822249532203766853205216878300684020569949024245267038815905435979766702736140024153675555851145018251313613157156136882405376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1396759711376 : Int)-1) * 450151698773204883822249532203766853205216878300684020569949024245267038815905435979766702736140024153675555851145018251313613157156136882405376000000000000000000000 < (571848210578314292617451660498714957091624982857707829019105032480066650130558084823412158242493368227414582912546333233028238933099505303077184050448972790073965461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327575090634591495774044857339859099284518236658701561589366411716404245114503570186815714136169770135925750093094187109086373088213559567142976041358099463312244735 rfl
  have hInt119 : (571848210578314292617451660498714957091624982857707829019105032480066650130558084823412158242493368227414582912546333233028238933099505303077184050448972790073965461 : Int) * 1099511627776 ≤ (1396759711376 : Int) * 450151698773204883822249532203766853205216878300684020569949024245267038815905435979766702736140024153675555851145018251313613157156136882405376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122576608138613388048204674863907753920698641641982458980582612528862793701401865792950988599970254017749805758050831142227240068942577315262399958641900536687755264 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082P02LogY) * q11EdgeS003G017082P02LogP6) / ((1 : Rat) - (q11EdgeS003G017082P02LogY ^ 2))))) + ((q11EdgeS003G017082P02LogUp - q11EdgeS003G017082P02LogDown) / q11EdgeS003G017082P02LogDown)) + ((q11EdgeS003G017082P02LogK : Rat) * L2.hi))) = N3.frac (1396759711376) 1099511627776 := root129_rup_cert (1396759711376 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G017082P02LogPositive.lo = N3.frac (698379855687) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G017082P02LogPositive.hi = N3.frac (87297481961) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1396759711374 : Int) * 549755813888 = (698379855687 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082P02LogY) * q11EdgeS003G017082P02LogP6) / ((1 : Rat) - (q11EdgeS003G017082P02LogY ^ 2))))) + ((q11EdgeS003G017082P02LogK : Rat) * L2.lo))) = q11EdgeS003G017082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1396759711376 : Int) * 68719476736 = (87297481961 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G017082P02LogY * q11EdgeS003G017082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082P02LogY) * q11EdgeS003G017082P02LogP6) / ((1 : Rat) - (q11EdgeS003G017082P02LogY ^ 2))))) + ((q11EdgeS003G017082P02LogUp - q11EdgeS003G017082P02LogDown) / q11EdgeS003G017082P02LogDown)) + ((q11EdgeS003G017082P02LogK : Rat) * L2.hi))) = q11EdgeS003G017082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G017082P02LogValue : QI := ⟨((698379855687 : Rat) / 549755813888), ((87297481961 : Rat) / 68719476736)⟩
theorem q11EdgeS003G017082P02LogValue_exact : logI q11EdgeS003G017082P02LogArgument = q11EdgeS003G017082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G017082P02LogArgument q11EdgeS003G017082P02LogK q11EdgeS003G017082P02LogPositive q11EdgeS003G017082P02LogValue q11EdgeS003G017082P02LogK_exact q11EdgeS003G017082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P02LogArgument = N3.frac (91994641157435786983306425256714991652383881) (25826078343134631049929012346377372025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25826078343134631049929012346377372025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25826078343134631049929012346377372024999999 rfl
  have hInt7 : (0 : Int) * 25826078343134631049929012346377372025000000 < (91994641157435786983306425256714991652383881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91994641157435786983306425256714991652383880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G017082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082P02LogPositive.lo = N3.frac (698379855687) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G017082P02LogPositive.hi = N3.frac (87297481961) (68719476736) := rfl
  have hBridge11 : q11EdgeS003G017082P02LogValue.lo = N3.frac (698379855687) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G017082P02LogValue.hi = N3.frac (87297481961) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (698379855687 : Int) * 549755813888 = (698379855687 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G017082P02LogPositive.lo = q11EdgeS003G017082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (87297481961 : Int) * 68719476736 = (87297481961 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS003G017082P02LogPositive.hi = q11EdgeS003G017082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G017082P02AtanMagnitude : Rat := ((9478724903494454754109 : Rat) / 1465747372950000000000)
def q11EdgeS003G017082P02AtanReduced : Rat := ((1465747372950000000000 : Rat) / 9478724903494454754109)
def q11EdgeS003G017082P02AtanRatio : Rat := ((-3615735411694454754109 : Rat) / 39380646986927819016436)
def q11EdgeS003G017082P02AtanDown : Rat := ((-100951696641 : Rat) / 1099511627776)
def q11EdgeS003G017082P02AtanUp : Rat := ((-394342565 : Rat) / 4294967296)
def q11EdgeS003G017082P02AtanIndex : Nat := 1
theorem q11EdgeS003G017082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G017082P02AtanArgument = q11EdgeS003G017082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G017082P02AtanArgument = N3.frac (9478724903494454754109) (1465747372950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1465747372950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465747372949999999999 rfl
  have hInt5 : (0 : Int) * 1465747372950000000000 ≤ (9478724903494454754109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9478724903494454754109 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G017082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G017082P02AtanMagnitude = N3.frac (9478724903494454754109) (1465747372950000000000) := rfl
  have hInt8 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9478724903494454754109 : Int) * 1465747372950000000000 = (9478724903494454754109 : Int) * 1465747372950000000000 := rfl
  have hBridge11 : q11EdgeS003G017082P02AtanArgument = q11EdgeS003G017082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G017082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G017082P02AtanMagnitude = q11EdgeS003G017082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G017082P02AtanMagnitude = N3.frac (9478724903494454754109) (1465747372950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1465747372950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465747372949999999999 rfl
  have hInt5 : (1 : Int) * 1465747372950000000000 < (9478724903494454754109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8012977530544454754108 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G017082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9478724903494454754109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9478724903494454754109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1465747372950000000000 * (9478724903494454754109 : Int) = (1465747372950000000000 : Int) * 1 * (9478724903494454754109 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G017082P02AtanMagnitude) = N3.frac (1465747372950000000000) (9478724903494454754109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G017082P02AtanReduced = N3.frac (1465747372950000000000) (9478724903494454754109) := rfl
  have hInt14 : (9478724903494454754109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9478724903494454754109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1465747372950000000000 : Int) * 9478724903494454754109 = (1465747372950000000000 : Int) * 9478724903494454754109 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G017082P02AtanMagnitude) = q11EdgeS003G017082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G017082P02AtanIndex_exact : atIdx q11EdgeS003G017082P02AtanReduced = q11EdgeS003G017082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G017082P02AtanReduced = N3.frac (1465747372950000000000) (9478724903494454754109) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (9478724903494454754109 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9478724903494454754108 rfl
  have hInt12 : (1 : Int) * 9478724903494454754109 ≤ (1465747372950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2247254080105545245891 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G017082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (9478724903494454754109 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9478724903494454754108 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1465747372950000000000 : Int) * 8 < (3 : Int) * 9478724903494454754109 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16710195726883364262326 rfl
  have hBridge25 : q11EdgeS003G017082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G017082P02AtanIndex]
theorem q11EdgeS003G017082P02AtanRatio_exact : (q11EdgeS003G017082P02AtanReduced - (q11EdgeS003G017082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G017082P02AtanReduced * ((q11EdgeS003G017082P02AtanIndex : Rat) / 4)) = q11EdgeS003G017082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G017082P02AtanReduced = N3.frac (1465747372950000000000) (9478724903494454754109) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G017082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G017082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G017082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G017082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9478724903494454754109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37914899613977819016436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1465747372950000000000 : Int) * 4 - (1 : Int) * 9478724903494454754109) * (37914899613977819016436 : Int) = (-3615735411694454754109 : Int) * 9478724903494454754109 * 4 := rfl
  have hBridge16 : (q11EdgeS003G017082P02AtanReduced - ((q11EdgeS003G017082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3615735411694454754109) (37914899613977819016436) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9478724903494454754109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9478724903494454754109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1465747372950000000000 : Int) * (1 : Int) * (9478724903494454754109 : Int) = (366436843237500000000 : Int) * 9478724903494454754109 * 4 := rfl
  have hBridge22 : (q11EdgeS003G017082P02AtanReduced * ((q11EdgeS003G017082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (366436843237500000000) (9478724903494454754109) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9478724903494454754109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9478724903494454754109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 9478724903494454754109 + (366436843237500000000 : Int) * 1) * (9478724903494454754109 : Int) = (9845161746731954754109 : Int) * 1 * 9478724903494454754109 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G017082P02AtanReduced * ((q11EdgeS003G017082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9845161746731954754109) (9478724903494454754109) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (37914899613977819016436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9478724903494454754109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39380646986927819016436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9845161746731954754109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3615735411694454754109 : Int) * 9478724903494454754109 * (39380646986927819016436 : Int) = (-3615735411694454754109 : Int) * 37914899613977819016436 * (9845161746731954754109 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G017082P02AtanReduced - ((q11EdgeS003G017082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082P02AtanReduced * ((q11EdgeS003G017082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3615735411694454754109) (39380646986927819016436) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G017082P02AtanRatio = N3.frac (-3615735411694454754109) (39380646986927819016436) := rfl
  have hInt35 : (39380646986927819016436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (39380646986927819016436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3615735411694454754109 : Int) * 39380646986927819016436 = (-3615735411694454754109 : Int) * 39380646986927819016436 := rfl
  have hBridge38 : ((q11EdgeS003G017082P02AtanReduced - ((q11EdgeS003G017082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082P02AtanReduced * ((q11EdgeS003G017082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G017082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G017082P02AtanDown_exact : rdn q11EdgeS003G017082P02AtanRatio = q11EdgeS003G017082P02AtanDown := by
  have hBridge1 : q11EdgeS003G017082P02AtanRatio = N3.frac (-3615735411694454754109) (39380646986927819016436) := rfl
  have hInt2 : 0 < (39380646986927819016436 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-100951696641 : Int) * 39380646986927819016436 ≤ (-3615735411694454754109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31152424867829650459892 rfl
  have hInt4 : (-3615735411694454754109 : Int) * 1099511627776 < ((-100951696641 : Int)+1) * 39380646986927819016436 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8228222119098168556543 rfl
  have hBridge5 : (rdn q11EdgeS003G017082P02AtanRatio) = N3.frac (-100951696641) 1099511627776 := root129_rdn_cert (-100951696641 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082P02AtanDown = N3.frac (-100951696641) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-100951696641 : Int) * 1099511627776 = (-100951696641 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G017082P02AtanRatio) = q11EdgeS003G017082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G017082P02AtanUp_exact : rup q11EdgeS003G017082P02AtanRatio = q11EdgeS003G017082P02AtanUp := by
  have hBridge1 : q11EdgeS003G017082P02AtanRatio = N3.frac (-3615735411694454754109) (39380646986927819016436) := rfl
  have hInt2 : 0 < (39380646986927819016436 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-100951696640 : Int)-1) * 39380646986927819016436 < (-3615735411694454754109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31152424867829650459891 rfl
  have hInt4 : (-3615735411694454754109 : Int) * 1099511627776 ≤ (-100951696640 : Int) * 39380646986927819016436 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8228222119098168556544 rfl
  have hBridge5 : (rup q11EdgeS003G017082P02AtanRatio) = N3.frac (-100951696640) 1099511627776 := root129_rup_cert (-100951696640 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082P02AtanUp = N3.frac (-394342565) (4294967296) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-100951696640 : Int) * 4294967296 = (-394342565 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G017082P02AtanRatio) = q11EdgeS003G017082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G017082P02AtanH0 : Rat := ((991386641460768432451109791110232711876084559464728185335210124631727034423975288528899945890457452909378135028225274767837 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G017082P02AtanH1 : Rat := ((818220419911437525545539162448933667770395831069859616063713668056978482273659191612668047546476649 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G017082P02AtanH2 : Rat := ((135233359480694315430964313279227943504642502111292512668149707031427917277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G017082P02AtanH3 : Rat := ((15971836667124789359693608636425215195167519935495 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G017082P02AtanH4 : Rat := ((13206462810268652505622007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G017082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082P02AtanP1 : Rat := ((10191245054696490682881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G017082P02AtanP2 : Rat := ((103861475764875677370621246712488041706460161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G017082P02AtanP3 : Rat := ((1058477751262268664108750197791888945725096208077972540084111203841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G017082P02AtanP4 : Rat := ((10787206148057857671708490532962500979945677724379779899143665813067725809955161080145921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G017082P02AtanP5 : Rat := ((109935061310386222279074048755526063364610317244751403879294126056998398337002873762687753958225920088416678401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G017082P02AtanP6 : Rat := ((1120375149917229092555993509732515988806777330353154768590667630890610447491593272804640328590972662408016598274955746891582253153281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G017082P02AtanH6_exact : hsum (-q11EdgeS003G017082P02AtanDown ^ 2) 6 0 = q11EdgeS003G017082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G017082P02AtanDown = N3.frac (-100951696641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-100951696641 : Int) * (-100951696641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10191245054696490682881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanDown) = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P02AtanDown ^ 2) = (q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanDown) := pow_two q11EdgeS003G017082P02AtanDown
  have hBridge8 : (q11EdgeS003G017082P02AtanDown ^ 2) = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P02AtanDown ^ 2)) = N3.frac (-10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G017082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G017082P02AtanH5_exact : hsum (-q11EdgeS003G017082P02AtanDown ^ 2) 5 1 = q11EdgeS003G017082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G017082P02AtanDown = N3.frac (-100951696641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-100951696641 : Int) * (-100951696641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10191245054696490682881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanDown) = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P02AtanDown ^ 2) = (q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanDown) := pow_two q11EdgeS003G017082P02AtanDown
  have hBridge8 : (q11EdgeS003G017082P02AtanDown ^ 2) = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P02AtanDown ^ 2)) = N3.frac (-10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10191245054696490682881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P02AtanDown ^ 2)) * q11EdgeS003G017082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082P02AtanDown ^ 2)) * q11EdgeS003G017082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082P02AtanDown ^ 2)) * q11EdgeS003G017082P02AtanH6)) = q11EdgeS003G017082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P02AtanDown ^ 2) 5 0 q11EdgeS003G017082P02AtanH6 q11EdgeS003G017082P02AtanH5 q11EdgeS003G017082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1b1e82821693d18a : q11EdgeS003G017082P02AtanH4 = N3.frac (13206462810268652505622007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G017082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P02AtanH4_exact : hsum (-q11EdgeS003G017082P02AtanDown ^ 2) 4 2 = q11EdgeS003G017082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G017082P02AtanDown = N3.frac (-100951696641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-100951696641 : Int) * (-100951696641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10191245054696490682881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanDown) = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P02AtanDown ^ 2) = (q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanDown) := pow_two q11EdgeS003G017082P02AtanDown
  have hBridge8 : (q11EdgeS003G017082P02AtanDown ^ 2) = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P02AtanDown ^ 2)) = N3.frac (-10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P02AtanH4 = N3.frac (13206462810268652505622007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b1e82821693d18a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10191245054696490682881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10191245054696490682881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P02AtanDown ^ 2)) * q11EdgeS003G017082P02AtanH5) = N3.frac (-10191245054696490682881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10191245054696490682881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13206462810268652505622007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082P02AtanDown ^ 2)) * q11EdgeS003G017082P02AtanH5)) = N3.frac (13206462810268652505622007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13206462810268652505622007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13206462810268652505622007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082P02AtanDown ^ 2)) * q11EdgeS003G017082P02AtanH5)) = q11EdgeS003G017082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P02AtanDown ^ 2) 4 1 q11EdgeS003G017082P02AtanH5 q11EdgeS003G017082P02AtanH4 q11EdgeS003G017082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bd105159acf2ee76 : q11EdgeS003G017082P02AtanH3 = N3.frac (15971836667124789359693608636425215195167519935495) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G017082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P02AtanH3_exact : hsum (-q11EdgeS003G017082P02AtanDown ^ 2) 3 3 = q11EdgeS003G017082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G017082P02AtanDown = N3.frac (-100951696641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-100951696641 : Int) * (-100951696641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10191245054696490682881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanDown) = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P02AtanDown ^ 2) = (q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanDown) := pow_two q11EdgeS003G017082P02AtanDown
  have hBridge8 : (q11EdgeS003G017082P02AtanDown ^ 2) = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P02AtanDown ^ 2)) = N3.frac (-10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P02AtanH3 = N3.frac (15971836667124789359693608636425215195167519935495) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bd105159acf2ee76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P02AtanH4 = N3.frac (13206462810268652505622007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b1e82821693d18a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10191245054696490682881 : Int) * (13206462810268652505622007 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-14954477645020391506703503350556860149676862463 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P02AtanDown ^ 2)) * q11EdgeS003G017082P02AtanH4) = N3.frac (-14954477645020391506703503350556860149676862463) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-14954477645020391506703503350556860149676862463 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15971836667124789359693608636425215195167519935495 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082P02AtanDown ^ 2)) * q11EdgeS003G017082P02AtanH4)) = N3.frac (15971836667124789359693608636425215195167519935495) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15971836667124789359693608636425215195167519935495 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15971836667124789359693608636425215195167519935495 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082P02AtanDown ^ 2)) * q11EdgeS003G017082P02AtanH4)) = q11EdgeS003G017082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P02AtanDown ^ 2) 3 2 q11EdgeS003G017082P02AtanH4 q11EdgeS003G017082P02AtanH3 q11EdgeS003G017082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8ce1b3206a3bfae2 : q11EdgeS003G017082P02AtanH2 = N3.frac (135233359480694315430964313279227943504642502111292512668149707031427917277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G017082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P02AtanH2_exact : hsum (-q11EdgeS003G017082P02AtanDown ^ 2) 2 4 = q11EdgeS003G017082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G017082P02AtanDown = N3.frac (-100951696641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-100951696641 : Int) * (-100951696641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10191245054696490682881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanDown) = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P02AtanDown ^ 2) = (q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanDown) := pow_two q11EdgeS003G017082P02AtanDown
  have hBridge8 : (q11EdgeS003G017082P02AtanDown ^ 2) = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P02AtanDown ^ 2)) = N3.frac (-10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P02AtanH2 = N3.frac (135233359480694315430964313279227943504642502111292512668149707031427917277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8ce1b3206a3bfae2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P02AtanH3 = N3.frac (15971836667124789359693608636425215195167519935495) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bd105159acf2ee76
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-10191245054696490682881 : Int) * (15971836667124789359693608636425215195167519935495 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-162772901448255589389918855595356442814751589626029421442794093620761095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P02AtanDown ^ 2)) * q11EdgeS003G017082P02AtanH3) = N3.frac (-162772901448255589389918855595356442814751589626029421442794093620761095) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-162772901448255589389918855595356442814751589626029421442794093620761095 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135233359480694315430964313279227943504642502111292512668149707031427917277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082P02AtanDown ^ 2)) * q11EdgeS003G017082P02AtanH3)) = N3.frac (135233359480694315430964313279227943504642502111292512668149707031427917277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135233359480694315430964313279227943504642502111292512668149707031427917277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135233359480694315430964313279227943504642502111292512668149707031427917277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082P02AtanDown ^ 2)) * q11EdgeS003G017082P02AtanH3)) = q11EdgeS003G017082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P02AtanDown ^ 2) 2 3 q11EdgeS003G017082P02AtanH3 q11EdgeS003G017082P02AtanH2 q11EdgeS003G017082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_55fc35493ad4c970 : q11EdgeS003G017082P02AtanH1 = N3.frac (818220419911437525545539162448933667770395831069859616063713668056978482273659191612668047546476649) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G017082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P02AtanH1_exact : hsum (-q11EdgeS003G017082P02AtanDown ^ 2) 1 5 = q11EdgeS003G017082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G017082P02AtanDown = N3.frac (-100951696641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-100951696641 : Int) * (-100951696641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10191245054696490682881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanDown) = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P02AtanDown ^ 2) = (q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanDown) := pow_two q11EdgeS003G017082P02AtanDown
  have hBridge8 : (q11EdgeS003G017082P02AtanDown ^ 2) = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P02AtanDown ^ 2)) = N3.frac (-10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P02AtanH1 = N3.frac (818220419911437525545539162448933667770395831069859616063713668056978482273659191612668047546476649) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_55fc35493ad4c970
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P02AtanH2 = N3.frac (135233359480694315430964313279227943504642502111292512668149707031427917277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8ce1b3206a3bfae2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10191245054696490682881 : Int) * (135233359480694315430964313279227943504642502111292512668149707031427917277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1378196306037618725514731475447965450548470012483900121965783651525370717295806715390785308035037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P02AtanDown ^ 2)) * q11EdgeS003G017082P02AtanH2) = N3.frac (-1378196306037618725514731475447965450548470012483900121965783651525370717295806715390785308035037) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1378196306037618725514731475447965450548470012483900121965783651525370717295806715390785308035037 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818220419911437525545539162448933667770395831069859616063713668056978482273659191612668047546476649 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082P02AtanDown ^ 2)) * q11EdgeS003G017082P02AtanH2)) = N3.frac (818220419911437525545539162448933667770395831069859616063713668056978482273659191612668047546476649) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818220419911437525545539162448933667770395831069859616063713668056978482273659191612668047546476649 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818220419911437525545539162448933667770395831069859616063713668056978482273659191612668047546476649 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082P02AtanDown ^ 2)) * q11EdgeS003G017082P02AtanH2)) = q11EdgeS003G017082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P02AtanDown ^ 2) 1 4 q11EdgeS003G017082P02AtanH2 q11EdgeS003G017082P02AtanH1 q11EdgeS003G017082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_272d6eacb2c40d15 : q11EdgeS003G017082P02AtanH0 = N3.frac (991386641460768432451109791110232711876084559464728185335210124631727034423975288528899945890457452909378135028225274767837) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G017082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P02AtanH0_exact : hsum (-q11EdgeS003G017082P02AtanDown ^ 2) 0 6 = q11EdgeS003G017082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G017082P02AtanDown = N3.frac (-100951696641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-100951696641 : Int) * (-100951696641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10191245054696490682881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanDown) = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P02AtanDown ^ 2) = (q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanDown) := pow_two q11EdgeS003G017082P02AtanDown
  have hBridge8 : (q11EdgeS003G017082P02AtanDown ^ 2) = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P02AtanDown ^ 2)) = N3.frac (-10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P02AtanH0 = N3.frac (991386641460768432451109791110232711876084559464728185335210124631727034423975288528899945890457452909378135028225274767837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_272d6eacb2c40d15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P02AtanH1 = N3.frac (818220419911437525545539162448933667770395831069859616063713668056978482273659191612668047546476649) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_55fc35493ad4c970
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10191245054696490682881 : Int) * (818220419911437525545539162448933667770395831069859616063713668056978482273659191612668047546476649 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2779561602691374566419090110926859740852170774522867104593727636422300052508571403513515122395612193444586181282510181923 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P02AtanDown ^ 2)) * q11EdgeS003G017082P02AtanH1) = N3.frac (-2779561602691374566419090110926859740852170774522867104593727636422300052508571403513515122395612193444586181282510181923) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2779561602691374566419090110926859740852170774522867104593727636422300052508571403513515122395612193444586181282510181923 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991386641460768432451109791110232711876084559464728185335210124631727034423975288528899945890457452909378135028225274767837 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082P02AtanDown ^ 2)) * q11EdgeS003G017082P02AtanH1)) = N3.frac (991386641460768432451109791110232711876084559464728185335210124631727034423975288528899945890457452909378135028225274767837) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991386641460768432451109791110232711876084559464728185335210124631727034423975288528899945890457452909378135028225274767837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991386641460768432451109791110232711876084559464728185335210124631727034423975288528899945890457452909378135028225274767837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082P02AtanDown ^ 2)) * q11EdgeS003G017082P02AtanH1)) = q11EdgeS003G017082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P02AtanDown ^ 2) 0 5 q11EdgeS003G017082P02AtanH1 q11EdgeS003G017082P02AtanH0 q11EdgeS003G017082P02AtanH1_exact hBridge33
theorem q11EdgeS003G017082P02AtanP0_exact : (q11EdgeS003G017082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G017082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G017082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c15ba528f9d341ea : q11EdgeS003G017082P02AtanP1 = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G017082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P02AtanP1_exact : (q11EdgeS003G017082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G017082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G017082P02AtanP1 = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c15ba528f9d341ea
  have hBridge2 : q11EdgeS003G017082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082P02AtanDown = N3.frac (-100951696641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-100951696641 : Int) * (-100951696641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10191245054696490682881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanDown) = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P02AtanDown ^ 2) = (q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanDown) := pow_two q11EdgeS003G017082P02AtanDown
  have hBridge10 : (q11EdgeS003G017082P02AtanDown ^ 2) = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10191245054696490682881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10191245054696490682881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P02AtanP0 * (q11EdgeS003G017082P02AtanDown ^ 2)) = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10191245054696490682881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10191245054696490682881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P02AtanP0 * (q11EdgeS003G017082P02AtanDown ^ 2)) = q11EdgeS003G017082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P02AtanDown ^ 2) 0 q11EdgeS003G017082P02AtanP0 q11EdgeS003G017082P02AtanP1 q11EdgeS003G017082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f7b1d6d8e9bc4ea1 : q11EdgeS003G017082P02AtanP2 = N3.frac (103861475764875677370621246712488041706460161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G017082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P02AtanP2_exact : (q11EdgeS003G017082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G017082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G017082P02AtanP2 = N3.frac (103861475764875677370621246712488041706460161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f7b1d6d8e9bc4ea1
  have hBridge2 : q11EdgeS003G017082P02AtanP1 = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c15ba528f9d341ea
  have hBridge3 : q11EdgeS003G017082P02AtanDown = N3.frac (-100951696641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-100951696641 : Int) * (-100951696641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10191245054696490682881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanDown) = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P02AtanDown ^ 2) = (q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanDown) := pow_two q11EdgeS003G017082P02AtanDown
  have hBridge10 : (q11EdgeS003G017082P02AtanDown ^ 2) = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10191245054696490682881 : Int) * (10191245054696490682881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (103861475764875677370621246712488041706460161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P02AtanP1 * (q11EdgeS003G017082P02AtanDown ^ 2)) = N3.frac (103861475764875677370621246712488041706460161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103861475764875677370621246712488041706460161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (103861475764875677370621246712488041706460161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P02AtanP1 * (q11EdgeS003G017082P02AtanDown ^ 2)) = q11EdgeS003G017082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P02AtanDown ^ 2) 1 q11EdgeS003G017082P02AtanP1 q11EdgeS003G017082P02AtanP2 q11EdgeS003G017082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5e22a32eed43c52c : q11EdgeS003G017082P02AtanP3 = N3.frac (1058477751262268664108750197791888945725096208077972540084111203841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G017082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P02AtanP3_exact : (q11EdgeS003G017082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G017082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G017082P02AtanP3 = N3.frac (1058477751262268664108750197791888945725096208077972540084111203841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5e22a32eed43c52c
  have hBridge2 : q11EdgeS003G017082P02AtanP2 = N3.frac (103861475764875677370621246712488041706460161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f7b1d6d8e9bc4ea1
  have hBridge3 : q11EdgeS003G017082P02AtanDown = N3.frac (-100951696641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-100951696641 : Int) * (-100951696641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10191245054696490682881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanDown) = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P02AtanDown ^ 2) = (q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanDown) := pow_two q11EdgeS003G017082P02AtanDown
  have hBridge10 : (q11EdgeS003G017082P02AtanDown ^ 2) = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (103861475764875677370621246712488041706460161 : Int) * (10191245054696490682881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1058477751262268664108750197791888945725096208077972540084111203841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P02AtanP2 * (q11EdgeS003G017082P02AtanDown ^ 2)) = N3.frac (1058477751262268664108750197791888945725096208077972540084111203841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1058477751262268664108750197791888945725096208077972540084111203841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1058477751262268664108750197791888945725096208077972540084111203841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P02AtanP2 * (q11EdgeS003G017082P02AtanDown ^ 2)) = q11EdgeS003G017082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P02AtanDown ^ 2) 2 q11EdgeS003G017082P02AtanP2 q11EdgeS003G017082P02AtanP3 q11EdgeS003G017082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_143d525e8fd904b5 : q11EdgeS003G017082P02AtanP4 = N3.frac (10787206148057857671708490532962500979945677724379779899143665813067725809955161080145921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G017082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P02AtanP4_exact : (q11EdgeS003G017082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G017082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G017082P02AtanP4 = N3.frac (10787206148057857671708490532962500979945677724379779899143665813067725809955161080145921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_143d525e8fd904b5
  have hBridge2 : q11EdgeS003G017082P02AtanP3 = N3.frac (1058477751262268664108750197791888945725096208077972540084111203841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5e22a32eed43c52c
  have hBridge3 : q11EdgeS003G017082P02AtanDown = N3.frac (-100951696641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-100951696641 : Int) * (-100951696641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10191245054696490682881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanDown) = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P02AtanDown ^ 2) = (q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanDown) := pow_two q11EdgeS003G017082P02AtanDown
  have hBridge10 : (q11EdgeS003G017082P02AtanDown ^ 2) = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1058477751262268664108750197791888945725096208077972540084111203841 : Int) * (10191245054696490682881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (10787206148057857671708490532962500979945677724379779899143665813067725809955161080145921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P02AtanP3 * (q11EdgeS003G017082P02AtanDown ^ 2)) = N3.frac (10787206148057857671708490532962500979945677724379779899143665813067725809955161080145921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10787206148057857671708490532962500979945677724379779899143665813067725809955161080145921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (10787206148057857671708490532962500979945677724379779899143665813067725809955161080145921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P02AtanP3 * (q11EdgeS003G017082P02AtanDown ^ 2)) = q11EdgeS003G017082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P02AtanDown ^ 2) 3 q11EdgeS003G017082P02AtanP3 q11EdgeS003G017082P02AtanP4 q11EdgeS003G017082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_44ab421e2c7c7870 : q11EdgeS003G017082P02AtanP5 = N3.frac (109935061310386222279074048755526063364610317244751403879294126056998398337002873762687753958225920088416678401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G017082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P02AtanP5_exact : (q11EdgeS003G017082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G017082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G017082P02AtanP5 = N3.frac (109935061310386222279074048755526063364610317244751403879294126056998398337002873762687753958225920088416678401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_44ab421e2c7c7870
  have hBridge2 : q11EdgeS003G017082P02AtanP4 = N3.frac (10787206148057857671708490532962500979945677724379779899143665813067725809955161080145921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_143d525e8fd904b5
  have hBridge3 : q11EdgeS003G017082P02AtanDown = N3.frac (-100951696641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-100951696641 : Int) * (-100951696641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10191245054696490682881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanDown) = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P02AtanDown ^ 2) = (q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanDown) := pow_two q11EdgeS003G017082P02AtanDown
  have hBridge10 : (q11EdgeS003G017082P02AtanDown ^ 2) = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10787206148057857671708490532962500979945677724379779899143665813067725809955161080145921 : Int) * (10191245054696490682881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (109935061310386222279074048755526063364610317244751403879294126056998398337002873762687753958225920088416678401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P02AtanP4 * (q11EdgeS003G017082P02AtanDown ^ 2)) = N3.frac (109935061310386222279074048755526063364610317244751403879294126056998398337002873762687753958225920088416678401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109935061310386222279074048755526063364610317244751403879294126056998398337002873762687753958225920088416678401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (109935061310386222279074048755526063364610317244751403879294126056998398337002873762687753958225920088416678401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P02AtanP4 * (q11EdgeS003G017082P02AtanDown ^ 2)) = q11EdgeS003G017082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P02AtanDown ^ 2) 4 q11EdgeS003G017082P02AtanP4 q11EdgeS003G017082P02AtanP5 q11EdgeS003G017082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_52c94e4701ed26ae : q11EdgeS003G017082P02AtanP6 = N3.frac (1120375149917229092555993509732515988806777330353154768590667630890610447491593272804640328590972662408016598274955746891582253153281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G017082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P02AtanP6_exact : (q11EdgeS003G017082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G017082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G017082P02AtanP6 = N3.frac (1120375149917229092555993509732515988806777330353154768590667630890610447491593272804640328590972662408016598274955746891582253153281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_52c94e4701ed26ae
  have hBridge2 : q11EdgeS003G017082P02AtanP5 = N3.frac (109935061310386222279074048755526063364610317244751403879294126056998398337002873762687753958225920088416678401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_44ab421e2c7c7870
  have hBridge3 : q11EdgeS003G017082P02AtanDown = N3.frac (-100951696641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-100951696641 : Int) * (-100951696641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10191245054696490682881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanDown) = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P02AtanDown ^ 2) = (q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanDown) := pow_two q11EdgeS003G017082P02AtanDown
  have hBridge10 : (q11EdgeS003G017082P02AtanDown ^ 2) = N3.frac (10191245054696490682881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109935061310386222279074048755526063364610317244751403879294126056998398337002873762687753958225920088416678401 : Int) * (10191245054696490682881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1120375149917229092555993509732515988806777330353154768590667630890610447491593272804640328590972662408016598274955746891582253153281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P02AtanP5 * (q11EdgeS003G017082P02AtanDown ^ 2)) = N3.frac (1120375149917229092555993509732515988806777330353154768590667630890610447491593272804640328590972662408016598274955746891582253153281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1120375149917229092555993509732515988806777330353154768590667630890610447491593272804640328590972662408016598274955746891582253153281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1120375149917229092555993509732515988806777330353154768590667630890610447491593272804640328590972662408016598274955746891582253153281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P02AtanP5 * (q11EdgeS003G017082P02AtanDown ^ 2)) = q11EdgeS003G017082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P02AtanDown ^ 2) 5 q11EdgeS003G017082P02AtanP5 q11EdgeS003G017082P02AtanP6 q11EdgeS003G017082P02AtanP5_exact hBridge19
def q11EdgeS003G017082P02AtanSeries : QI := ⟨((-1572894849722513685588261472827688895265244551876183520763543647163839263236897683130673837100878645207331616659500183260724798806345315286395398042325032100481 : Rat) / (5005 * 2 ^ 520)), ((-1572894849706802244189290841273763521606692075502841895028309107962160195175964155736637043202901586749102885911831615059391588164473316253561201621693961346431 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G017082P02AtanShifted : QI := ⟨((251353440875919263303812155251463899083570723908316690318546322061581433386694083323395803720389437048294741514341324356849884887540882055097926571258679480609371839143333711 : Rat) / (477313995361328125 * 2 ^ 520)), ((251353440877417623120680836571928898786218590145265084978319963922438091524487892928732988390921885530722542813358195642192538036228851332223284387055498457615514742623580337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G017082P02AtanPositive : QI := ⟨((2322132445618193146876315677635337596428162833624948977009211405707852703384923401805556561353510042412241548964181037070055152570408048157454912499457273113882809672059309903 : Rat) / (477313995361328125 * 2 ^ 520)), ((2322132445619691506701376018952062691160518707078208438547407194288932131158399148059554320849545188968264733669243483508667899646125236512280836499760170287004907215831969969 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G017082P02AtanValue : QI := ⟨((389605346529 : Rat) / 274877906944), ((779210693059 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_33ff01023a629666 : q11EdgeS003G017082P02AtanSeries.lo = N3.frac (-1572894849722513685588261472827688895265244551876183520763543647163839263236897683130673837100878645207331616659500183260724798806345315286395398042325032100481) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3016a9e3d6cef9a4 : q11EdgeS003G017082P02AtanSeries.hi = N3.frac (-1572894849706802244189290841273763521606692075502841895028309107962160195175964155736637043202901586749102885911831615059391588164473316253561201621693961346431) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P02AtanSeries_exact : atser q11EdgeS003G017082P02AtanRatio = q11EdgeS003G017082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G017082P02AtanRatio q11EdgeS003G017082P02AtanDown q11EdgeS003G017082P02AtanUp q11EdgeS003G017082P02AtanH0 q11EdgeS003G017082P02AtanP6 q11EdgeS003G017082P02AtanSeries
    q11EdgeS003G017082P02AtanDown_exact q11EdgeS003G017082P02AtanUp_exact q11EdgeS003G017082P02AtanH0_exact q11EdgeS003G017082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P02AtanDown = N3.frac (-100951696641) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G017082P02AtanUp = N3.frac (-394342565) (4294967296) := rfl
  have hBridge6 : q11EdgeS003G017082P02AtanH0 = N3.frac (991386641460768432451109791110232711876084559464728185335210124631727034423975288528899945890457452909378135028225274767837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_272d6eacb2c40d15
  have hBridge7 : q11EdgeS003G017082P02AtanP6 = N3.frac (1120375149917229092555993509732515988806777330353154768590667630890610447491593272804640328590972662408016598274955746891582253153281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_52c94e4701ed26ae
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-100951696641 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100951696640 rfl
  have hBridge11 : q11EdgeS003G017082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-100951696641 : Int) * (991386641460768432451109791110232711876084559464728185335210124631727034423975288528899945890457452909378135028225274767837 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-100082163482687327895553535695945091320229246429947365105482557397813909423087717504849954498974775402825084351327733910971552527735517 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanH0) = N3.frac (-100082163482687327895553535695945091320229246429947365105482557397813909423087717504849954498974775402825084351327733910971552527735517) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G017082P02AtanDown) = N3.frac (100951696641) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-100951696641) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (100951696641 : Int) * (1120375149917229092555993509732515988806777330353154768590667630890610447491593272804640328590972662408016598274955746891582253153281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (113103772258559007611012368100881835155703936618647521596087633777327066550476583473930405709030431186538196195546096467898590336829289185829121 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G017082P02AtanDown) * q11EdgeS003G017082P02AtanP6) = N3.frac (113103772258559007611012368100881835155703936618647521596087633777327066550476583473930405709030431186538196195546096467898590336829289185829121) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (113103772258559007611012368100881835155703936618647521596087633777327066550476583473930405709030431186538196195546096467898590336829289185829121 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (113103772258559007611012368100881835155703936618647521596087633777327066550476583473930405709030431186538196195546096467898590336829289185829121 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G017082P02AtanDown) * q11EdgeS003G017082P02AtanP6) / (13 : Rat)) = N3.frac (113103772258559007611012368100881835155703936618647521596087633777327066550476583473930405709030431186538196195546096467898590336829289185829121) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-100082163482687327895553535695945091320229246429947365105482557397813909423087717504849954498974775402825084351327733910971552527735517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (113103772258559007611012368100881835155703936618647521596087633777327066550476583473930405709030431186538196195546096467898590336829289185829121 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1572894849722513685588261472827688895265244551876183520763543647163839263236897683130673837100878645207331616659500183260724798806345315286395398042325032100481 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanH0) - (((-q11EdgeS003G017082P02AtanDown) * q11EdgeS003G017082P02AtanP6) / (13 : Rat))) = N3.frac (-1572894849722513685588261472827688895265244551876183520763543647163839263236897683130673837100878645207331616659500183260724798806345315286395398042325032100481) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-100082163482687327895553535695945091320229246429947365105482557397813909423087717504849954498974775402825084351327733910971552527735517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (113103772258559007611012368100881835155703936618647521596087633777327066550476583473930405709030431186538196195546096467898590336829289185829121 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1572894849722426595683622382391828415741806872863113628732347288572210275758889141289429970131603718794935663227486548849654228312065033371836039489651943677311 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanH0) + (((-q11EdgeS003G017082P02AtanDown) * q11EdgeS003G017082P02AtanP6) / (13 : Rat))) = N3.frac (-1572894849722426595683622382391828415741806872863113628732347288572210275758889141289429970131603718794935663227486548849654228312065033371836039489651943677311) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-394342565 : Int) * 1099511627776 - (-100951696641 : Int) * 4294967296) * (1099511627776 : Int) = (1 : Int) * 4294967296 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G017082P02AtanUp - q11EdgeS003G017082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1572894849722426595683622382391828415741806872863113628732347288572210275758889141289429970131603718794935663227486548849654228312065033371836039489651943677311 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1572894849706802244189290841273763521606692075502841895028309107962160195175964155736637043202901586749102885911831615059391588164473316253561201621693961346431 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanH0) + (((-q11EdgeS003G017082P02AtanDown) * q11EdgeS003G017082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G017082P02AtanUp - q11EdgeS003G017082P02AtanDown)) = N3.frac (-1572894849706802244189290841273763521606692075502841895028309107962160195175964155736637043202901586749102885911831615059391588164473316253561201621693961346431) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G017082P02AtanSeries.lo = N3.frac (-1572894849722513685588261472827688895265244551876183520763543647163839263236897683130673837100878645207331616659500183260724798806345315286395398042325032100481) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33ff01023a629666
  have hBridge53 : q11EdgeS003G017082P02AtanSeries.hi = N3.frac (-1572894849706802244189290841273763521606692075502841895028309107962160195175964155736637043202901586749102885911831615059391588164473316253561201621693961346431) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3016a9e3d6cef9a4
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1572894849722513685588261472827688895265244551876183520763543647163839263236897683130673837100878645207331616659500183260724798806345315286395398042325032100481 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1572894849722513685588261472827688895265244551876183520763543647163839263236897683130673837100878645207331616659500183260724798806345315286395398042325032100481 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanH0) - (((-q11EdgeS003G017082P02AtanDown) * q11EdgeS003G017082P02AtanP6) / (13 : Rat))) = q11EdgeS003G017082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1572894849706802244189290841273763521606692075502841895028309107962160195175964155736637043202901586749102885911831615059391588164473316253561201621693961346431 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1572894849706802244189290841273763521606692075502841895028309107962160195175964155736637043202901586749102885911831615059391588164473316253561201621693961346431 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G017082P02AtanDown * q11EdgeS003G017082P02AtanH0) + (((-q11EdgeS003G017082P02AtanDown) * q11EdgeS003G017082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G017082P02AtanUp - q11EdgeS003G017082P02AtanDown)) = q11EdgeS003G017082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_594ec316459e6d3d : q11EdgeS003G017082P02AtanShifted.lo = N3.frac (251353440875919263303812155251463899083570723908316690318546322061581433386694083323395803720389437048294741514341324356849884887540882055097926571258679480609371839143333711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5aa0651af27bb4d9 : q11EdgeS003G017082P02AtanShifted.hi = N3.frac (251353440877417623120680836571928898786218590145265084978319963922438091524487892928732988390921885530722542813358195642192538036228851332223284387055498457615514742623580337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P02AtanShifted_exact : atanS q11EdgeS003G017082P02AtanReduced = q11EdgeS003G017082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G017082P02AtanReduced q11EdgeS003G017082P02AtanRatio q11EdgeS003G017082P02AtanIndex q11EdgeS003G017082P02AtanSeries q11EdgeS003G017082P02AtanShifted
    q11EdgeS003G017082P02AtanIndex_exact q11EdgeS003G017082P02AtanRatio_exact q11EdgeS003G017082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G017082P02AtanSeries.lo = N3.frac (-1572894849722513685588261472827688895265244551876183520763543647163839263236897683130673837100878645207331616659500183260724798806345315286395398042325032100481) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33ff01023a629666
  have hBridge9 : q11EdgeS003G017082P02AtanSeries.hi = N3.frac (-1572894849706802244189290841273763521606692075502841895028309107962160195175964155736637043202901586749102885911831615059391588164473316253561201621693961346431) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3016a9e3d6cef9a4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1572894849722513685588261472827688895265244551876183520763543647163839263236897683130673837100878645207331616659500183260724798806345315286395398042325032100481 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (251353440875919263303812155251463899083570723908316690318546322061581433386694083323395803720389437048294741514341324356849884887540882055097926571258679480609371839143333711 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G017082P02AtanSeries.lo) = N3.frac (251353440875919263303812155251463899083570723908316690318546322061581433386694083323395803720389437048294741514341324356849884887540882055097926571258679480609371839143333711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1572894849706802244189290841273763521606692075502841895028309107962160195175964155736637043202901586749102885911831615059391588164473316253561201621693961346431 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (251353440877417623120680836571928898786218590145265084978319963922438091524487892928732988390921885530722542813358195642192538036228851332223284387055498457615514742623580337 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G017082P02AtanSeries.hi) = N3.frac (251353440877417623120680836571928898786218590145265084978319963922438091524487892928732988390921885530722542813358195642192538036228851332223284387055498457615514742623580337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G017082P02AtanShifted.lo = N3.frac (251353440875919263303812155251463899083570723908316690318546322061581433386694083323395803720389437048294741514341324356849884887540882055097926571258679480609371839143333711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_594ec316459e6d3d
  have hBridge21 : q11EdgeS003G017082P02AtanShifted.hi = N3.frac (251353440877417623120680836571928898786218590145265084978319963922438091524487892928732988390921885530722542813358195642192538036228851332223284387055498457615514742623580337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5aa0651af27bb4d9
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (251353440875919263303812155251463899083570723908316690318546322061581433386694083323395803720389437048294741514341324356849884887540882055097926571258679480609371839143333711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (251353440875919263303812155251463899083570723908316690318546322061581433386694083323395803720389437048294741514341324356849884887540882055097926571258679480609371839143333711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G017082P02AtanSeries.lo) = q11EdgeS003G017082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (251353440877417623120680836571928898786218590145265084978319963922438091524487892928732988390921885530722542813358195642192538036228851332223284387055498457615514742623580337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (251353440877417623120680836571928898786218590145265084978319963922438091524487892928732988390921885530722542813358195642192538036228851332223284387055498457615514742623580337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G017082P02AtanSeries.hi) = q11EdgeS003G017082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G017082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ce4fb92352ca07a4 : q11EdgeS003G017082P02AtanPositive.lo = N3.frac (2322132445618193146876315677635337596428162833624948977009211405707852703384923401805556561353510042412241548964181037070055152570408048157454912499457273113882809672059309903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2bf94e854d1dee1f : q11EdgeS003G017082P02AtanPositive.hi = N3.frac (2322132445619691506701376018952062691160518707078208438547407194288932131158399148059554320849545188968264733669243483508667899646125236512280836499760170287004907215831969969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P02AtanPositive_exact : atanP q11EdgeS003G017082P02AtanMagnitude = q11EdgeS003G017082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G017082P02AtanMagnitude q11EdgeS003G017082P02AtanReduced q11EdgeS003G017082P02AtanShifted q11EdgeS003G017082P02AtanPositive
    q11EdgeS003G017082P02AtanReduced_exact q11EdgeS003G017082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P02AtanMagnitude = N3.frac (9478724903494454754109) (1465747372950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1465747372950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465747372949999999999 rfl
  have hInt7 : (1 : Int) * 1465747372950000000000 < (9478724903494454754109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8012977530544454754108 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G017082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G017082P02AtanShifted.lo = N3.frac (251353440875919263303812155251463899083570723908316690318546322061581433386694083323395803720389437048294741514341324356849884887540882055097926571258679480609371839143333711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_594ec316459e6d3d
  have hBridge24 : q11EdgeS003G017082P02AtanShifted.hi = N3.frac (251353440877417623120680836571928898786218590145265084978319963922438091524487892928732988390921885530722542813358195642192538036228851332223284387055498457615514742623580337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5aa0651af27bb4d9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (251353440877417623120680836571928898786218590145265084978319963922438091524487892928732988390921885530722542813358195642192538036228851332223284387055498457615514742623580337 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2322132445618193146876315677635337596428162833624948977009211405707852703384923401805556561353510042412241548964181037070055152570408048157454912499457273113882809672059309903 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082P02AtanShifted.hi) = N3.frac (2322132445618193146876315677635337596428162833624948977009211405707852703384923401805556561353510042412241548964181037070055152570408048157454912499457273113882809672059309903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (251353440875919263303812155251463899083570723908316690318546322061581433386694083323395803720389437048294741514341324356849884887540882055097926571258679480609371839143333711 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2322132445619691506701376018952062691160518707078208438547407194288932131158399148059554320849545188968264733669243483508667899646125236512280836499760170287004907215831969969 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082P02AtanShifted.lo) = N3.frac (2322132445619691506701376018952062691160518707078208438547407194288932131158399148059554320849545188968264733669243483508667899646125236512280836499760170287004907215831969969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G017082P02AtanPositive.lo = N3.frac (2322132445618193146876315677635337596428162833624948977009211405707852703384923401805556561353510042412241548964181037070055152570408048157454912499457273113882809672059309903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce4fb92352ca07a4
  have hBridge46 : q11EdgeS003G017082P02AtanPositive.hi = N3.frac (2322132445619691506701376018952062691160518707078208438547407194288932131158399148059554320849545188968264733669243483508667899646125236512280836499760170287004907215831969969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bf94e854d1dee1f
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2322132445618193146876315677635337596428162833624948977009211405707852703384923401805556561353510042412241548964181037070055152570408048157454912499457273113882809672059309903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2322132445618193146876315677635337596428162833624948977009211405707852703384923401805556561353510042412241548964181037070055152570408048157454912499457273113882809672059309903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082P02AtanShifted.hi) = q11EdgeS003G017082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2322132445619691506701376018952062691160518707078208438547407194288932131158399148059554320849545188968264733669243483508667899646125236512280836499760170287004907215831969969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2322132445619691506701376018952062691160518707078208438547407194288932131158399148059554320849545188968264733669243483508667899646125236512280836499760170287004907215831969969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082P02AtanShifted.lo) = q11EdgeS003G017082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G017082P02AtanValue_exact : atanI q11EdgeS003G017082P02AtanArgument = q11EdgeS003G017082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G017082P02AtanArgument q11EdgeS003G017082P02AtanMagnitude q11EdgeS003G017082P02AtanPositive q11EdgeS003G017082P02AtanValue
    q11EdgeS003G017082P02AtanMagnitude_exact q11EdgeS003G017082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P02AtanArgument = N3.frac (9478724903494454754109) (1465747372950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1465747372950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465747372949999999999 rfl
  have hInt7 : (0 : Int) * 1465747372950000000000 ≤ (9478724903494454754109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9478724903494454754109 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G017082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082P02AtanPositive.lo = N3.frac (2322132445618193146876315677635337596428162833624948977009211405707852703384923401805556561353510042412241548964181037070055152570408048157454912499457273113882809672059309903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce4fb92352ca07a4
  have hBridge10 : q11EdgeS003G017082P02AtanPositive.hi = N3.frac (2322132445619691506701376018952062691160518707078208438547407194288932131158399148059554320849545188968264733669243483508667899646125236512280836499760170287004907215831969969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bf94e854d1dee1f
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1558421386116 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2322132445618193146876315677635337596428162833624948977009211405707852703384923401805556561353510042412241548964181037070055152570408048157454912499457273113882809672059309903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 594411070858739500933821407736852103773935607544023854163720532149322946230714737832943578320717552428428167018646697593426434512064794188887733257928478230328577462766665728 rfl
  have hInt13 : (2322132445618193146876315677635337596428162833624948977009211405707852703384923401805556561353510042412241548964181037070055152570408048157454912499457273113882809672059309903 : Int) * 1099511627776 < ((1558421386116 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1043920928393279505007780035525361271910493736500530072972666797582792018869824876886133102888397478225590618387197117946686802389150845034303194800554209769671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G017082P02AtanPositive.lo) = N3.frac (1558421386116) 1099511627776 := root129_rdn_cert (1558421386116 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1558421386118 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2322132445619691506701376018952062691160518707078208438547407194288932131158399148059554320849545188968264733669243483508667899646125236512280836499760170287004907215831969969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 603543121852978973566776047155048203997083072234386227997928188778149142119586014056432305031374714033126333060718478578102888247492317662000793067672136579257458715938258943 rfl
  have hInt17 : (2322132445619691506701376018952062691160518707078208438547407194288932131158399148059554320849545188968264733669243483508667899646125236512280836499760170287004907215831969969 : Int) * 1099511627776 ≤ (1558421386118 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1034788877399040032374825396107165171687346271810167699138459140953965822980953600662644376177740316620892452345125336962010348653723321561190134990810551420742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G017082P02AtanPositive.hi) = N3.frac (1558421386118) 1099511627776 := root129_rup_cert (1558421386118 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G017082P02AtanValue.lo = N3.frac (389605346529) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G017082P02AtanValue.hi = N3.frac (779210693059) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1558421386116 : Int) * 274877906944 = (389605346529 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G017082P02AtanPositive.lo) = q11EdgeS003G017082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1558421386118 : Int) * 549755813888 = (779210693059 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G017082P02AtanPositive.hi) = q11EdgeS003G017082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G017082P02 : EV := ⟨⟨((-298698276197 : Rat) / 1099511627776), ((-149349138097 : Rat) / 549755813888)⟩, ⟨((698379855687 : Rat) / 1099511627776), ((87297481961 : Rat) / 137438953472)⟩, ⟨((389605346529 : Rat) / 274877906944), ((779210693059 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G017082P02AtU_exact : edge q11EdgeS003G017082P02U q11EdgeS003G017082Y = q11EdgeS003G017082P02 := by
  refine q11Edge082_exact q11EdgeS003G017082P02U q11EdgeS003G017082Y q11EdgeS003G017082P02LogArgument q11EdgeS003G017082P02AtanArgument q11EdgeS003G017082P02LogValue q11EdgeS003G017082P02AtanValue q11EdgeS003G017082P02
    q11EdgeS003G017082P02LogArgument_exact q11EdgeS003G017082P02AtanArgument_exact q11EdgeS003G017082P02LogValue_exact q11EdgeS003G017082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P02U = N3.frac (9478724903494454754109) (5081936475708313205000) := rfl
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
  have hInt18 : (0 : Int) * 5081936475708313205000 ≤ (9478724903494454754109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9478724903494454754109 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G017082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1016387295141662641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016387295141662640 rfl
  have hInt22 : (0 : Int) * 1016387295141662641 ≤ (293149474590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293149474590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G017082P02LogValue.lo = N3.frac (698379855687) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G017082P02LogValue.hi = N3.frac (87297481961) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (698379855687 : Int) * (1099511627776 : Int) = (698379855687 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P02LogValue.lo) = N3.frac (698379855687) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (87297481961 : Int) * (137438953472 : Int) = (87297481961 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P02LogValue.hi) = N3.frac (87297481961) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G017082P02AtanValue.lo = N3.frac (389605346529) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G017082P02AtanValue.hi = N3.frac (779210693059) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((698379855687 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-401131772089 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P02LogValue.lo) - (1 : Rat)) = N3.frac (-401131772089) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9478724903494454754109 : Int) * (-401131772089 : Int) * (5587648246660276134604785582080000 : Int) = (-3802217717682866144100573924263701 : Int) * 5081936475708313205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P02LogValue.lo) - (1 : Rat))) = N3.frac (-3802217717682866144100573924263701) (5587648246660276134604785582080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2182675096351670365079994368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (293149474590000000 : Int) * (389605346529 : Int) * (2182675096351670365079994368 : Int) = (892285958065868985922734375 : Int) * 1016387295141662641 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G017082Y * q11EdgeS003G017082P02AtanValue.lo) = N3.frac (892285958065868985922734375) (2182675096351670365079994368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2182675096351670365079994368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3802217717682866144100573924263701 : Int) * 2182675096351670365079994368 + (892285958065868985922734375 : Int) * 5587648246660276134604785582080000) * (5587648246660276134604785582080000 : Int) = (-1517965665034241540138373924263701 : Int) * 5587648246660276134604785582080000 * 2182675096351670365079994368 := rfl
  have hBridge57 : ((q11EdgeS003G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P02AtanValue.lo)) = N3.frac (-1517965665034241540138373924263701) (5587648246660276134604785582080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((87297481961 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-50141471511 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P02LogValue.hi) - (1 : Rat)) = N3.frac (-50141471511) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (698456030832534516825598197760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9478724903494454754109 : Int) * (-50141471511 : Int) * (698456030832534516825598197760000 : Int) = (-475277214709173427399634933688699 : Int) * 5081936475708313205000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS003G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P02LogValue.hi) - (1 : Rat))) = N3.frac (-475277214709173427399634933688699) (698456030832534516825598197760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4365350192703340730159988736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (293149474590000000 : Int) * (779210693059 : Int) * (4365350192703340730159988736 : Int) = (1784571916134028202115703125 : Int) * 1016387295141662641 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G017082Y * q11EdgeS003G017082P02AtanValue.hi) = N3.frac (1784571916134028202115703125) (4365350192703340730159988736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (698456030832534516825598197760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4365350192703340730159988736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (698456030832534516825598197760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-475277214709173427399634933688699 : Int) * 4365350192703340730159988736 + (1784571916134028202115703125 : Int) * 698456030832534516825598197760000) * (698456030832534516825598197760000 : Int) = (-189745708127728915061122433688699 : Int) * 698456030832534516825598197760000 * 4365350192703340730159988736 := rfl
  have hBridge77 : ((q11EdgeS003G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P02AtanValue.hi)) = N3.frac (-189745708127728915061122433688699) (698456030832534516825598197760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5587648246660276134604785582080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-298698276197 : Int) * 5587648246660276134604785582080000 ≤ (-1517965665034241540138373924263701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2736661107367039485160424969601024 rfl
  have hInt80 : (-1517965665034241540138373924263701 : Int) * 1099511627776 < ((-298698276197 : Int)+1) * 5587648246660276134604785582080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2850987139293236649444360612478975 rfl
  have hBridge81 : (rdn ((q11EdgeS003G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P02AtanValue.lo))) = N3.frac (-298698276197) 1099511627776 := root129_rdn_cert (-298698276197 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (698456030832534516825598197760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-298698276194 : Int)-1) * 698456030832534516825598197760000 < (-189745708127728915061122433688699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 650818177726235521918652777496575 rfl
  have hInt84 : (-189745708127728915061122433688699 : Int) * 1099511627776 ≤ (-298698276194 : Int) * 698456030832534516825598197760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47637853106298994906945420263424 rfl
  have hBridge85 : (rup ((q11EdgeS003G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P02AtanValue.hi))) = N3.frac (-298698276194) 1099511627776 := root129_rup_cert (-298698276194 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G017082P02.g.lo = N3.frac (-298698276197) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-298698276197 : Int) * 1099511627776 = (-298698276197 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P02AtanValue.lo))) = q11EdgeS003G017082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G017082P02.g.hi = N3.frac (-149349138097) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-298698276194 : Int) * 549755813888 = (-149349138097 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P02AtanValue.hi))) = q11EdgeS003G017082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G017082P02.l.lo = N3.frac (698379855687) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (698379855687 : Int) * 1099511627776 = (698379855687 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P02LogValue.lo) = q11EdgeS003G017082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G017082P02.l.hi = N3.frac (87297481961) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (87297481961 : Int) * 137438953472 = (87297481961 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P02LogValue.hi) = q11EdgeS003G017082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G017082P02.a.lo = N3.frac (389605346529) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (389605346529 : Int) * 274877906944 = (389605346529 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G017082P02AtanValue.lo = q11EdgeS003G017082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G017082P02.a.hi = N3.frac (779210693059) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (779210693059 : Int) * 549755813888 = (779210693059 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G017082P02AtanValue.hi = q11EdgeS003G017082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G017082P02_exact : edge (q11EdgeS003G017082X - pinnedEdge 2) q11EdgeS003G017082Y = q11EdgeS003G017082P02 := by
  rw [q11EdgeS003G017082P02U_exact]
  exact q11EdgeS003G017082P02AtU_exact

end Li2Lean.P0.Q11Data
end
