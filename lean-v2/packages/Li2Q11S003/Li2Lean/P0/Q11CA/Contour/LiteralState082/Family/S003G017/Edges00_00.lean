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
def q11EdgeS003G017082P00U : Rat := ((10749209022421533055359 : Rat) / 5081936475708313205000)
def q11EdgeS003G017082P00LogArgument : Rat := ((117693909969018316719352566614556293758618881 : Rat) / 25826078343134631049929012346377372025000000)
def q11EdgeS003G017082P00AtanArgument : Rat := ((3583069674140511018453 : Rat) / 488582457650000000000)
theorem q11EdgeS003G017082P00U_exact : q11EdgeS003G017082X - pinnedEdge 0 = q11EdgeS003G017082P00U := by
  have hBridge1 : q11EdgeS003G017082X = N3.frac (12019693141348611356609) (5081936475708313205000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019693141348611356609 : Int) * 32 - (8 : Int) * 5081936475708313205000) * (5081936475708313205000 : Int) = (10749209022421533055359 : Int) * 5081936475708313205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G017082X - pinnedEdge 0) = N3.frac (10749209022421533055359) (5081936475708313205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G017082P00U = N3.frac (10749209022421533055359) (5081936475708313205000) := rfl
  have hInt9 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10749209022421533055359 : Int) * 5081936475708313205000 = (10749209022421533055359 : Int) * 5081936475708313205000 := rfl
  have hBridge12 : (q11EdgeS003G017082X - pinnedEdge 0) = q11EdgeS003G017082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G017082P00LogArgument_exact : q11EdgeS003G017082P00U ^ 2 + q11EdgeS003G017082Y ^ 2 = q11EdgeS003G017082P00LogArgument := by
  have hBridge1 : q11EdgeS003G017082P00U = N3.frac (10749209022421533055359) (5081936475708313205000) := rfl
  have hInt2 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10749209022421533055359 : Int) * (10749209022421533055359 : Int) * (25826078343134631049929012346377372025000000 : Int) = (115545494607708490327650066614556293758618881 : Int) * 5081936475708313205000 * 5081936475708313205000 := rfl
  have hBridge6 : (q11EdgeS003G017082P00U * q11EdgeS003G017082P00U) = N3.frac (115545494607708490327650066614556293758618881) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P00U ^ 2) = (q11EdgeS003G017082P00U * q11EdgeS003G017082P00U) := pow_two q11EdgeS003G017082P00U
  have hBridge8 : (q11EdgeS003G017082P00U ^ 2) = N3.frac (115545494607708490327650066614556293758618881) (25826078343134631049929012346377372025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((115545494607708490327650066614556293758618881 : Int) * 1033043133725385241997160493855094881 + (85936614452393055668100000000000000 : Int) * 25826078343134631049929012346377372025000000) * (25826078343134631049929012346377372025000000 : Int) = (117693909969018316719352566614556293758618881 : Int) * 25826078343134631049929012346377372025000000 * 1033043133725385241997160493855094881 := rfl
  have hBridge21 : ((q11EdgeS003G017082P00U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = N3.frac (117693909969018316719352566614556293758618881) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G017082P00LogArgument = N3.frac (117693909969018316719352566614556293758618881) (25826078343134631049929012346377372025000000) := rfl
  have hInt23 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117693909969018316719352566614556293758618881 : Int) * 25826078343134631049929012346377372025000000 = (117693909969018316719352566614556293758618881 : Int) * 25826078343134631049929012346377372025000000 := rfl
  have hBridge26 : ((q11EdgeS003G017082P00U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = q11EdgeS003G017082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G017082P00AtanArgument_exact : q11EdgeS003G017082P00U / q11EdgeS003G017082Y = q11EdgeS003G017082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G017082P00U = N3.frac (10749209022421533055359) (5081936475708313205000) := rfl
  have hBridge2 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (488582457650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (293149474590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10749209022421533055359 : Int) * 1016387295141662641 * (488582457650000000000 : Int) = (3583069674140511018453 : Int) * 5081936475708313205000 * (293149474590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G017082P00U / q11EdgeS003G017082Y) = N3.frac (3583069674140511018453) (488582457650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G017082P00AtanArgument = N3.frac (3583069674140511018453) (488582457650000000000) := rfl
  have hInt10 : (488582457650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (488582457650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3583069674140511018453 : Int) * 488582457650000000000 = (3583069674140511018453 : Int) * 488582457650000000000 := rfl
  have hBridge13 : (q11EdgeS003G017082P00U / q11EdgeS003G017082Y) = q11EdgeS003G017082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G017082P00LogK : Int := 2
def q11EdgeS003G017082P00LogDown : Rat := ((313166552065 : Rat) / 274877906944)
def q11EdgeS003G017082P00LogUp : Rat := ((1252666208261 : Rat) / 1099511627776)
def q11EdgeS003G017082P00LogY : Rat := ((38288645121 : Rat) / 588044459009)
theorem q11EdgeS003G017082P00LogK_exact : logRed q11EdgeS003G017082P00LogArgument = q11EdgeS003G017082P00LogK := by
  have hBridge1 : q11EdgeS003G017082P00LogArgument = N3.frac (117693909969018316719352566614556293758618881) (25826078343134631049929012346377372025000000) := rfl
  have hInt2 : (25826078343134631049929012346377372025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10845951254220941595839888472211719356323521 : Int) * 117693909969018316719352566614556293758618881 + (-49426877495009788960607907579953224110420431 : Int) * 25826078343134631049929012346377372025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G017082P00LogArgument.num = (117693909969018316719352566614556293758618881 : Int) ∧ q11EdgeS003G017082P00LogArgument.den = (25826078343134631049929012346377372025000000 : Nat) := N3.canonical hInt2 (10845951254220941595839888472211719356323521) (-49426877495009788960607907579953224110420431) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 117693909969018316719352566614556293758618881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (117693909969018316719352566614556293758618881 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 117693909969018316719352566614556293758618881 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (117693909969018316719352566614556293758618881 : Int) * 1 * (103304313372538524199716049385509488100000000 : Int) = (117693909969018316719352566614556293758618881 : Int) * 25826078343134631049929012346377372025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G017082P00LogArgument / pow2z (2 : Int)) = N3.frac (117693909969018316719352566614556293758618881) (103304313372538524199716049385509488100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (117693909969018316719352566614556293758618881 : Int) * 3 ≤ (4 : Int) * 103304313372538524199716049385509488100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60135523583099146640806497698369071124143357 rfl
  have hBridge42 : (q11EdgeS003G017082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (103304313372538524199716049385509488100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103304313372538524199716049385509488099999999 rfl
  have hInt45 : (2 : Int) * 103304313372538524199716049385509488100000000 ≤ (117693909969018316719352566614556293758618881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146473103161977901758625601072649905075856643 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G017082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G017082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G017082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 117693909969018316719352566614556293758618881 : Int) - (Nat.log2 25826078343134631049929012346377372025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G017082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G017082P00LogDown_exact : rdn (q11EdgeS003G017082P00LogArgument / pow2z q11EdgeS003G017082P00LogK) = q11EdgeS003G017082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G017082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G017082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P00LogArgument = N3.frac (117693909969018316719352566614556293758618881) (25826078343134631049929012346377372025000000) := rfl
  have hInt10 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (103304313372538524199716049385509488100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117693909969018316719352566614556293758618881 : Int) * 1 * (103304313372538524199716049385509488100000000 : Int) = (117693909969018316719352566614556293758618881 : Int) * 25826078343134631049929012346377372025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P00LogArgument / pow2z q11EdgeS003G017082P00LogK) = N3.frac (117693909969018316719352566614556293758618881) (103304313372538524199716049385509488100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103304313372538524199716049385509488100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1252666208260 : Int) * 103304313372538524199716049385509488100000000 ≤ (117693909969018316719352566614556293758618881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76677224820302126801190680044083371917638656 rfl
  have hInt18 : (117693909969018316719352566614556293758618881 : Int) * 1099511627776 < ((1252666208260 : Int)+1) * 103304313372538524199716049385509488100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26627088552236397398525369341426116182361343 rfl
  have hBridge19 : (rdn (q11EdgeS003G017082P00LogArgument / pow2z q11EdgeS003G017082P00LogK)) = N3.frac (1252666208260) 1099511627776 := root129_rdn_cert (1252666208260 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082P00LogDown = N3.frac (313166552065) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1252666208260 : Int) * 274877906944 = (313166552065 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G017082P00LogArgument / pow2z q11EdgeS003G017082P00LogK)) = q11EdgeS003G017082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082P00LogUp_exact : rup (q11EdgeS003G017082P00LogArgument / pow2z q11EdgeS003G017082P00LogK) = q11EdgeS003G017082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G017082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G017082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P00LogArgument = N3.frac (117693909969018316719352566614556293758618881) (25826078343134631049929012346377372025000000) := rfl
  have hInt10 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (103304313372538524199716049385509488100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117693909969018316719352566614556293758618881 : Int) * 1 * (103304313372538524199716049385509488100000000 : Int) = (117693909969018316719352566614556293758618881 : Int) * 25826078343134631049929012346377372025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P00LogArgument / pow2z q11EdgeS003G017082P00LogK) = N3.frac (117693909969018316719352566614556293758618881) (103304313372538524199716049385509488100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103304313372538524199716049385509488100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1252666208261 : Int)-1) * 103304313372538524199716049385509488100000000 < (117693909969018316719352566614556293758618881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76677224820302126801190680044083371917638655 rfl
  have hInt18 : (117693909969018316719352566614556293758618881 : Int) * 1099511627776 ≤ (1252666208261 : Int) * 103304313372538524199716049385509488100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26627088552236397398525369341426116182361344 rfl
  have hBridge19 : (rup (q11EdgeS003G017082P00LogArgument / pow2z q11EdgeS003G017082P00LogK)) = N3.frac (1252666208261) 1099511627776 := root129_rup_cert (1252666208261 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082P00LogUp = N3.frac (1252666208261) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1252666208261 : Int) * 1099511627776 = (1252666208261 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G017082P00LogArgument / pow2z q11EdgeS003G017082P00LogK)) = q11EdgeS003G017082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082P00LogY_exact : logCoordinate q11EdgeS003G017082P00LogDown = q11EdgeS003G017082P00LogY := by
  have hBridge1 : q11EdgeS003G017082P00LogDown = N3.frac (313166552065) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((313166552065 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (38288645121 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G017082P00LogDown - (1 : Rat)) = N3.frac (38288645121) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((313166552065 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (588044459009 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G017082P00LogDown + (1 : Rat)) = N3.frac (588044459009) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38288645121 : Int) * 274877906944 * (588044459009 : Int) = (38288645121 : Int) * 274877906944 * (588044459009 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G017082P00LogDown - (1 : Rat)) / (q11EdgeS003G017082P00LogDown + (1 : Rat))) = N3.frac (38288645121) (588044459009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G017082P00LogDown = ((q11EdgeS003G017082P00LogDown - (1 : Rat)) / (q11EdgeS003G017082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G017082P00LogDown = N3.frac (38288645121) (588044459009) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G017082P00LogY = N3.frac (38288645121) (588044459009) := rfl
  have hInt23 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38288645121 : Int) * 588044459009 = (38288645121 : Int) * 588044459009 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G017082P00LogDown = q11EdgeS003G017082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G017082P00LogH0 : Rat := ((272319774255354989045136092031574571526452470086619705375994554974026465369371783704168640625464355647516369506988370836 : Rat) / 271934500521579728720352726684432620989852406355521061718368397511955149163935745435864601362599168456908535555496192055)
def q11EdgeS003G017082P00LogH1 : Rat := ((788407340395142731251395631880458707376103648291378724440206771210921966985861144171793571545623 : Rat) / 2359202614757274398999052663001363032685916337565426637368069213664915752995579842886974900428965)
def q11EdgeS003G017082P00LogH2 : Rat := ((456216681201264671317117940612048890788173895901838516255499480652128416 : Rat) / 2274173853059016314495742854793881235875735193491350853344666179486259255)
def q11EdgeS003G017082P00LogH3 : Rat := ((188525431312634829340846215354716331806922195793 : Rat) / 1315325783784636334838595309528747868330692956171)
def q11EdgeS003G017082P00LogH4 : Rat := ((3816953326589879187824660 : Rat) / 34233832291347560644946019)
def q11EdgeS003G017082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082P00LogP1 : Rat := ((1466020345201877104641 : Rat) / 345796285771187481262081)
def q11EdgeS003G017082P00LogP2 : Rat := ((2149215652545830910227554207668233263738881 : Rat) / 119575071253148757712599573593522533484608450561)
def q11EdgeS003G017082P00LogP3 : Rat := ((3150793872858516592508532852744285212749890084729356030537246721 : Rat) / 41348615510163932990831688268979658834104276245297288242630294172477441)
def q11EdgeS003G017082P00LogP4 : Rat := ((4619127921148001775510864152157891047772836570636068267512201536811850892743351132161 : Rat) / 14298197665195602418176076745462806258702523257972282650715570991908580321185332381133181214721)
def q11EdgeS003G017082P00LogP5 : Rat := ((6771735509493022529682809566877504442005859667917619729349479130275820136259412659430048579609272017459201 : Rat) / 4944263645846904158551867757898774927088225570100382940333970863853729984798831735197538206592712153761973373736294401)
def q11EdgeS003G017082P00LogP6 : Rat := ((9927502029242770022109463579887206710279868734249933555315096848806788678558508569314743649814504940759878299406789299225251841 : Rat) / 1709708004607369364514634540741917768674760412247715671676576266547867362744961883772241198741233517781036456446732687182956466143775653908481)
theorem q11EdgeS003G017082P00LogH6_exact : hsum (q11EdgeS003G017082P00LogY ^ 2) 6 0 = q11EdgeS003G017082P00LogH6 := by
  have hBridge1 : q11EdgeS003G017082P00LogY = N3.frac (38288645121) (588044459009) := rfl
  have hInt2 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38288645121 : Int) * (38288645121 : Int) * (345796285771187481262081 : Int) = (1466020345201877104641 : Int) * 588044459009 * 588044459009 := rfl
  have hBridge6 : (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogY) = N3.frac (1466020345201877104641) (345796285771187481262081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P00LogY ^ 2) = (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogY) := pow_two q11EdgeS003G017082P00LogY
  have hBridge8 : (q11EdgeS003G017082P00LogY ^ 2) = N3.frac (1466020345201877104641) (345796285771187481262081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G017082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G017082P00LogH5_exact : hsum (q11EdgeS003G017082P00LogY ^ 2) 5 1 = q11EdgeS003G017082P00LogH5 := by
  have hBridge1 : q11EdgeS003G017082P00LogY = N3.frac (38288645121) (588044459009) := rfl
  have hInt2 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38288645121 : Int) * (38288645121 : Int) * (345796285771187481262081 : Int) = (1466020345201877104641 : Int) * 588044459009 * 588044459009 := rfl
  have hBridge6 : (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogY) = N3.frac (1466020345201877104641) (345796285771187481262081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P00LogY ^ 2) = (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogY) := pow_two q11EdgeS003G017082P00LogY
  have hBridge8 : (q11EdgeS003G017082P00LogY ^ 2) = N3.frac (1466020345201877104641) (345796285771187481262081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1466020345201877104641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 345796285771187481262081 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G017082P00LogY ^ 2) * q11EdgeS003G017082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082P00LogY ^ 2) * q11EdgeS003G017082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082P00LogY ^ 2) * q11EdgeS003G017082P00LogH6)) = q11EdgeS003G017082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P00LogY ^ 2) 5 0 q11EdgeS003G017082P00LogH6 q11EdgeS003G017082P00LogH5 q11EdgeS003G017082P00LogH6_exact hBridge32
theorem q11EdgeS003G017082P00LogH4_exact : hsum (q11EdgeS003G017082P00LogY ^ 2) 4 2 = q11EdgeS003G017082P00LogH4 := by
  have hBridge1 : q11EdgeS003G017082P00LogY = N3.frac (38288645121) (588044459009) := rfl
  have hInt2 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38288645121 : Int) * (38288645121 : Int) * (345796285771187481262081 : Int) = (1466020345201877104641 : Int) * 588044459009 * 588044459009 := rfl
  have hBridge6 : (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogY) = N3.frac (1466020345201877104641) (345796285771187481262081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P00LogY ^ 2) = (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogY) := pow_two q11EdgeS003G017082P00LogY
  have hBridge8 : (q11EdgeS003G017082P00LogY ^ 2) = N3.frac (1466020345201877104641) (345796285771187481262081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P00LogH4 = N3.frac (3816953326589879187824660) (34233832291347560644946019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3803759143483062293882891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1466020345201877104641 : Int) * (1 : Int) * (3803759143483062293882891 : Int) = (1466020345201877104641 : Int) * 345796285771187481262081 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G017082P00LogY ^ 2) * q11EdgeS003G017082P00LogH5) = N3.frac (1466020345201877104641) (3803759143483062293882891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3803759143483062293882891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34233832291347560644946019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3803759143483062293882891 + (1466020345201877104641 : Int) * 9) * (34233832291347560644946019 : Int) = (3816953326589879187824660 : Int) * 9 * 3803759143483062293882891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082P00LogY ^ 2) * q11EdgeS003G017082P00LogH5)) = N3.frac (3816953326589879187824660) (34233832291347560644946019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34233832291347560644946019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34233832291347560644946019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3816953326589879187824660 : Int) * 34233832291347560644946019 = (3816953326589879187824660 : Int) * 34233832291347560644946019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082P00LogY ^ 2) * q11EdgeS003G017082P00LogH5)) = q11EdgeS003G017082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P00LogY ^ 2) 4 1 q11EdgeS003G017082P00LogH5 q11EdgeS003G017082P00LogH4 q11EdgeS003G017082P00LogH5_exact hBridge32
theorem q11EdgeS003G017082P00LogH3_exact : hsum (q11EdgeS003G017082P00LogY ^ 2) 3 3 = q11EdgeS003G017082P00LogH3 := by
  have hBridge1 : q11EdgeS003G017082P00LogY = N3.frac (38288645121) (588044459009) := rfl
  have hInt2 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38288645121 : Int) * (38288645121 : Int) * (345796285771187481262081 : Int) = (1466020345201877104641 : Int) * 588044459009 * 588044459009 := rfl
  have hBridge6 : (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogY) = N3.frac (1466020345201877104641) (345796285771187481262081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P00LogY ^ 2) = (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogY) := pow_two q11EdgeS003G017082P00LogY
  have hBridge8 : (q11EdgeS003G017082P00LogY ^ 2) = N3.frac (1466020345201877104641) (345796285771187481262081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P00LogH3 = N3.frac (188525431312634829340846215354716331806922195793) (1315325783784636334838595309528747868330692956171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P00LogH4 = N3.frac (3816953326589879187824660) (34233832291347560644946019) := rfl
  have hInt19 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34233832291347560644946019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1315325783784636334838595309528747868330692956171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1466020345201877104641 : Int) * (3816953326589879187824660 : Int) * (1315325783784636334838595309528747868330692956171 : Int) = (621747914829638649618313993466636331108916340 : Int) * 345796285771187481262081 * 34233832291347560644946019 := rfl
  have hBridge23 : ((q11EdgeS003G017082P00LogY ^ 2) * q11EdgeS003G017082P00LogH4) = N3.frac (621747914829638649618313993466636331108916340) (1315325783784636334838595309528747868330692956171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1315325783784636334838595309528747868330692956171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1315325783784636334838595309528747868330692956171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1315325783784636334838595309528747868330692956171 + (621747914829638649618313993466636331108916340 : Int) * 7) * (1315325783784636334838595309528747868330692956171 : Int) = (188525431312634829340846215354716331806922195793 : Int) * 7 * 1315325783784636334838595309528747868330692956171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082P00LogY ^ 2) * q11EdgeS003G017082P00LogH4)) = N3.frac (188525431312634829340846215354716331806922195793) (1315325783784636334838595309528747868330692956171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1315325783784636334838595309528747868330692956171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1315325783784636334838595309528747868330692956171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (188525431312634829340846215354716331806922195793 : Int) * 1315325783784636334838595309528747868330692956171 = (188525431312634829340846215354716331806922195793 : Int) * 1315325783784636334838595309528747868330692956171 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082P00LogY ^ 2) * q11EdgeS003G017082P00LogH4)) = q11EdgeS003G017082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P00LogY ^ 2) 3 2 q11EdgeS003G017082P00LogH4 q11EdgeS003G017082P00LogH3 q11EdgeS003G017082P00LogH4_exact hBridge32
theorem q11EdgeS003G017082P00LogH2_exact : hsum (q11EdgeS003G017082P00LogY ^ 2) 2 4 = q11EdgeS003G017082P00LogH2 := by
  have hBridge1 : q11EdgeS003G017082P00LogY = N3.frac (38288645121) (588044459009) := rfl
  have hInt2 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38288645121 : Int) * (38288645121 : Int) * (345796285771187481262081 : Int) = (1466020345201877104641 : Int) * 588044459009 * 588044459009 := rfl
  have hBridge6 : (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogY) = N3.frac (1466020345201877104641) (345796285771187481262081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P00LogY ^ 2) = (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogY) := pow_two q11EdgeS003G017082P00LogY
  have hBridge8 : (q11EdgeS003G017082P00LogY ^ 2) = N3.frac (1466020345201877104641) (345796285771187481262081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P00LogH2 = N3.frac (456216681201264671317117940612048890788173895901838516255499480652128416) (2274173853059016314495742854793881235875735193491350853344666179486259255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P00LogH3 = N3.frac (188525431312634829340846215354716331806922195793) (1315325783784636334838595309528747868330692956171) := rfl
  have hInt19 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1315325783784636334838595309528747868330692956171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (454834770611803262899148570958776247175147038698270170668933235897251851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1466020345201877104641 : Int) * (188525431312634829340846215354716331806922195793 : Int) * (454834770611803262899148570958776247175147038698270170668933235897251851 : Int) = (276382117892281683593873930654528722605371440713669117313248950975313 : Int) * 345796285771187481262081 * 1315325783784636334838595309528747868330692956171 := rfl
  have hBridge23 : ((q11EdgeS003G017082P00LogY ^ 2) * q11EdgeS003G017082P00LogH3) = N3.frac (276382117892281683593873930654528722605371440713669117313248950975313) (454834770611803262899148570958776247175147038698270170668933235897251851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (454834770611803262899148570958776247175147038698270170668933235897251851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2274173853059016314495742854793881235875735193491350853344666179486259255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 454834770611803262899148570958776247175147038698270170668933235897251851 + (276382117892281683593873930654528722605371440713669117313248950975313 : Int) * 5) * (2274173853059016314495742854793881235875735193491350853344666179486259255 : Int) = (456216681201264671317117940612048890788173895901838516255499480652128416 : Int) * 5 * 454834770611803262899148570958776247175147038698270170668933235897251851 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082P00LogY ^ 2) * q11EdgeS003G017082P00LogH3)) = N3.frac (456216681201264671317117940612048890788173895901838516255499480652128416) (2274173853059016314495742854793881235875735193491350853344666179486259255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2274173853059016314495742854793881235875735193491350853344666179486259255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2274173853059016314495742854793881235875735193491350853344666179486259255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (456216681201264671317117940612048890788173895901838516255499480652128416 : Int) * 2274173853059016314495742854793881235875735193491350853344666179486259255 = (456216681201264671317117940612048890788173895901838516255499480652128416 : Int) * 2274173853059016314495742854793881235875735193491350853344666179486259255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082P00LogY ^ 2) * q11EdgeS003G017082P00LogH3)) = q11EdgeS003G017082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P00LogY ^ 2) 2 3 q11EdgeS003G017082P00LogH3 q11EdgeS003G017082P00LogH2 q11EdgeS003G017082P00LogH3_exact hBridge32
theorem q11EdgeS003G017082P00LogH1_exact : hsum (q11EdgeS003G017082P00LogY ^ 2) 1 5 = q11EdgeS003G017082P00LogH1 := by
  have hBridge1 : q11EdgeS003G017082P00LogY = N3.frac (38288645121) (588044459009) := rfl
  have hInt2 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38288645121 : Int) * (38288645121 : Int) * (345796285771187481262081 : Int) = (1466020345201877104641 : Int) * 588044459009 * 588044459009 := rfl
  have hBridge6 : (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogY) = N3.frac (1466020345201877104641) (345796285771187481262081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P00LogY ^ 2) = (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogY) := pow_two q11EdgeS003G017082P00LogY
  have hBridge8 : (q11EdgeS003G017082P00LogY ^ 2) = N3.frac (1466020345201877104641) (345796285771187481262081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P00LogH1 = N3.frac (788407340395142731251395631880458707376103648291378724440206771210921966985861144171793571545623) (2359202614757274398999052663001363032685916337565426637368069213664915752995579842886974900428965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P00LogH2 = N3.frac (456216681201264671317117940612048890788173895901838516255499480652128416) (2274173853059016314495742854793881235875735193491350853344666179486259255) := rfl
  have hInt19 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2274173853059016314495742854793881235875735193491350853344666179486259255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (786400871585758132999684221000454344228638779188475545789356404554971917665193280962324966809655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1466020345201877104641 : Int) * (456216681201264671317117940612048890788173895901838516255499480652128416 : Int) * (786400871585758132999684221000454344228638779188475545789356404554971917665193280962324966809655 : Int) = (668822936461532750570470293334787715821623034301059550283455551983349773555954403156201578656 : Int) * 345796285771187481262081 * 2274173853059016314495742854793881235875735193491350853344666179486259255 := rfl
  have hBridge23 : ((q11EdgeS003G017082P00LogY ^ 2) * q11EdgeS003G017082P00LogH2) = N3.frac (668822936461532750570470293334787715821623034301059550283455551983349773555954403156201578656) (786400871585758132999684221000454344228638779188475545789356404554971917665193280962324966809655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (786400871585758132999684221000454344228638779188475545789356404554971917665193280962324966809655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2359202614757274398999052663001363032685916337565426637368069213664915752995579842886974900428965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 786400871585758132999684221000454344228638779188475545789356404554971917665193280962324966809655 + (668822936461532750570470293334787715821623034301059550283455551983349773555954403156201578656 : Int) * 3) * (2359202614757274398999052663001363032685916337565426637368069213664915752995579842886974900428965 : Int) = (788407340395142731251395631880458707376103648291378724440206771210921966985861144171793571545623 : Int) * 3 * 786400871585758132999684221000454344228638779188475545789356404554971917665193280962324966809655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082P00LogY ^ 2) * q11EdgeS003G017082P00LogH2)) = N3.frac (788407340395142731251395631880458707376103648291378724440206771210921966985861144171793571545623) (2359202614757274398999052663001363032685916337565426637368069213664915752995579842886974900428965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2359202614757274398999052663001363032685916337565426637368069213664915752995579842886974900428965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2359202614757274398999052663001363032685916337565426637368069213664915752995579842886974900428965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (788407340395142731251395631880458707376103648291378724440206771210921966985861144171793571545623 : Int) * 2359202614757274398999052663001363032685916337565426637368069213664915752995579842886974900428965 = (788407340395142731251395631880458707376103648291378724440206771210921966985861144171793571545623 : Int) * 2359202614757274398999052663001363032685916337565426637368069213664915752995579842886974900428965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082P00LogY ^ 2) * q11EdgeS003G017082P00LogH2)) = q11EdgeS003G017082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P00LogY ^ 2) 1 4 q11EdgeS003G017082P00LogH2 q11EdgeS003G017082P00LogH1 q11EdgeS003G017082P00LogH2_exact hBridge32
theorem q11EdgeS003G017082P00LogH0_exact : hsum (q11EdgeS003G017082P00LogY ^ 2) 0 6 = q11EdgeS003G017082P00LogH0 := by
  have hBridge1 : q11EdgeS003G017082P00LogY = N3.frac (38288645121) (588044459009) := rfl
  have hInt2 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38288645121 : Int) * (38288645121 : Int) * (345796285771187481262081 : Int) = (1466020345201877104641 : Int) * 588044459009 * 588044459009 := rfl
  have hBridge6 : (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogY) = N3.frac (1466020345201877104641) (345796285771187481262081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P00LogY ^ 2) = (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogY) := pow_two q11EdgeS003G017082P00LogY
  have hBridge8 : (q11EdgeS003G017082P00LogY ^ 2) = N3.frac (1466020345201877104641) (345796285771187481262081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P00LogH0 = N3.frac (272319774255354989045136092031574571526452470086619705375994554974026465369371783704168640625464355647516369506988370836) (271934500521579728720352726684432620989852406355521061718368397511955149163935745435864601362599168456908535555496192055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P00LogH1 = N3.frac (788407340395142731251395631880458707376103648291378724440206771210921966985861144171793571545623) (2359202614757274398999052663001363032685916337565426637368069213664915752995579842886974900428965) := rfl
  have hInt19 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2359202614757274398999052663001363032685916337565426637368069213664915752995579842886974900428965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (271934500521579728720352726684432620989852406355521061718368397511955149163935745435864601362599168456908535555496192055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1466020345201877104641 : Int) * (788407340395142731251395631880458707376103648291378724440206771210921966985861144171793571545623 : Int) * (271934500521579728720352726684432620989852406355521061718368397511955149163935745435864601362599168456908535555496192055 : Int) = (385273733775260324783365347141950536600063731098643657626157462071316205436038268304039262865187190607833951492178781 : Int) * 345796285771187481262081 * 2359202614757274398999052663001363032685916337565426637368069213664915752995579842886974900428965 := rfl
  have hBridge23 : ((q11EdgeS003G017082P00LogY ^ 2) * q11EdgeS003G017082P00LogH1) = N3.frac (385273733775260324783365347141950536600063731098643657626157462071316205436038268304039262865187190607833951492178781) (271934500521579728720352726684432620989852406355521061718368397511955149163935745435864601362599168456908535555496192055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (271934500521579728720352726684432620989852406355521061718368397511955149163935745435864601362599168456908535555496192055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (271934500521579728720352726684432620989852406355521061718368397511955149163935745435864601362599168456908535555496192055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 271934500521579728720352726684432620989852406355521061718368397511955149163935745435864601362599168456908535555496192055 + (385273733775260324783365347141950536600063731098643657626157462071316205436038268304039262865187190607833951492178781 : Int) * 1) * (271934500521579728720352726684432620989852406355521061718368397511955149163935745435864601362599168456908535555496192055 : Int) = (272319774255354989045136092031574571526452470086619705375994554974026465369371783704168640625464355647516369506988370836 : Int) * 1 * 271934500521579728720352726684432620989852406355521061718368397511955149163935745435864601362599168456908535555496192055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082P00LogY ^ 2) * q11EdgeS003G017082P00LogH1)) = N3.frac (272319774255354989045136092031574571526452470086619705375994554974026465369371783704168640625464355647516369506988370836) (271934500521579728720352726684432620989852406355521061718368397511955149163935745435864601362599168456908535555496192055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (271934500521579728720352726684432620989852406355521061718368397511955149163935745435864601362599168456908535555496192055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (271934500521579728720352726684432620989852406355521061718368397511955149163935745435864601362599168456908535555496192055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272319774255354989045136092031574571526452470086619705375994554974026465369371783704168640625464355647516369506988370836 : Int) * 271934500521579728720352726684432620989852406355521061718368397511955149163935745435864601362599168456908535555496192055 = (272319774255354989045136092031574571526452470086619705375994554974026465369371783704168640625464355647516369506988370836 : Int) * 271934500521579728720352726684432620989852406355521061718368397511955149163935745435864601362599168456908535555496192055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082P00LogY ^ 2) * q11EdgeS003G017082P00LogH1)) = q11EdgeS003G017082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P00LogY ^ 2) 0 5 q11EdgeS003G017082P00LogH1 q11EdgeS003G017082P00LogH0 q11EdgeS003G017082P00LogH1_exact hBridge32
theorem q11EdgeS003G017082P00LogP0_exact : (q11EdgeS003G017082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G017082P00LogP0 := by
  have hBridge1 : q11EdgeS003G017082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G017082P00LogP1_exact : (q11EdgeS003G017082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G017082P00LogP1 := by
  have hBridge1 : q11EdgeS003G017082P00LogP1 = N3.frac (1466020345201877104641) (345796285771187481262081) := rfl
  have hBridge2 : q11EdgeS003G017082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082P00LogY = N3.frac (38288645121) (588044459009) := rfl
  have hInt4 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (38288645121 : Int) * (38288645121 : Int) * (345796285771187481262081 : Int) = (1466020345201877104641 : Int) * 588044459009 * 588044459009 := rfl
  have hBridge8 : (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogY) = N3.frac (1466020345201877104641) (345796285771187481262081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P00LogY ^ 2) = (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogY) := pow_two q11EdgeS003G017082P00LogY
  have hBridge10 : (q11EdgeS003G017082P00LogY ^ 2) = N3.frac (1466020345201877104641) (345796285771187481262081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1466020345201877104641 : Int) * (345796285771187481262081 : Int) = (1466020345201877104641 : Int) * 1 * 345796285771187481262081 := rfl
  have hBridge15 : (q11EdgeS003G017082P00LogP0 * (q11EdgeS003G017082P00LogY ^ 2)) = N3.frac (1466020345201877104641) (345796285771187481262081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1466020345201877104641 : Int) * 345796285771187481262081 = (1466020345201877104641 : Int) * 345796285771187481262081 := rfl
  have hBridge19 : (q11EdgeS003G017082P00LogP0 * (q11EdgeS003G017082P00LogY ^ 2)) = q11EdgeS003G017082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P00LogY ^ 2) 0 q11EdgeS003G017082P00LogP0 q11EdgeS003G017082P00LogP1 q11EdgeS003G017082P00LogP0_exact hBridge19
theorem q11EdgeS003G017082P00LogP2_exact : (q11EdgeS003G017082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G017082P00LogP2 := by
  have hBridge1 : q11EdgeS003G017082P00LogP2 = N3.frac (2149215652545830910227554207668233263738881) (119575071253148757712599573593522533484608450561) := rfl
  have hBridge2 : q11EdgeS003G017082P00LogP1 = N3.frac (1466020345201877104641) (345796285771187481262081) := rfl
  have hBridge3 : q11EdgeS003G017082P00LogY = N3.frac (38288645121) (588044459009) := rfl
  have hInt4 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (38288645121 : Int) * (38288645121 : Int) * (345796285771187481262081 : Int) = (1466020345201877104641 : Int) * 588044459009 * 588044459009 := rfl
  have hBridge8 : (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogY) = N3.frac (1466020345201877104641) (345796285771187481262081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P00LogY ^ 2) = (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogY) := pow_two q11EdgeS003G017082P00LogY
  have hBridge10 : (q11EdgeS003G017082P00LogY ^ 2) = N3.frac (1466020345201877104641) (345796285771187481262081) := hBridge9.trans hBridge8
  have hInt11 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (119575071253148757712599573593522533484608450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1466020345201877104641 : Int) * (1466020345201877104641 : Int) * (119575071253148757712599573593522533484608450561 : Int) = (2149215652545830910227554207668233263738881 : Int) * 345796285771187481262081 * 345796285771187481262081 := rfl
  have hBridge15 : (q11EdgeS003G017082P00LogP1 * (q11EdgeS003G017082P00LogY ^ 2)) = N3.frac (2149215652545830910227554207668233263738881) (119575071253148757712599573593522533484608450561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (119575071253148757712599573593522533484608450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (119575071253148757712599573593522533484608450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2149215652545830910227554207668233263738881 : Int) * 119575071253148757712599573593522533484608450561 = (2149215652545830910227554207668233263738881 : Int) * 119575071253148757712599573593522533484608450561 := rfl
  have hBridge19 : (q11EdgeS003G017082P00LogP1 * (q11EdgeS003G017082P00LogY ^ 2)) = q11EdgeS003G017082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P00LogY ^ 2) 1 q11EdgeS003G017082P00LogP1 q11EdgeS003G017082P00LogP2 q11EdgeS003G017082P00LogP1_exact hBridge19
theorem q11EdgeS003G017082P00LogP3_exact : (q11EdgeS003G017082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G017082P00LogP3 := by
  have hBridge1 : q11EdgeS003G017082P00LogP3 = N3.frac (3150793872858516592508532852744285212749890084729356030537246721) (41348615510163932990831688268979658834104276245297288242630294172477441) := rfl
  have hBridge2 : q11EdgeS003G017082P00LogP2 = N3.frac (2149215652545830910227554207668233263738881) (119575071253148757712599573593522533484608450561) := rfl
  have hBridge3 : q11EdgeS003G017082P00LogY = N3.frac (38288645121) (588044459009) := rfl
  have hInt4 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (38288645121 : Int) * (38288645121 : Int) * (345796285771187481262081 : Int) = (1466020345201877104641 : Int) * 588044459009 * 588044459009 := rfl
  have hBridge8 : (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogY) = N3.frac (1466020345201877104641) (345796285771187481262081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P00LogY ^ 2) = (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogY) := pow_two q11EdgeS003G017082P00LogY
  have hBridge10 : (q11EdgeS003G017082P00LogY ^ 2) = N3.frac (1466020345201877104641) (345796285771187481262081) := hBridge9.trans hBridge8
  have hInt11 : (119575071253148757712599573593522533484608450561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41348615510163932990831688268979658834104276245297288242630294172477441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2149215652545830910227554207668233263738881 : Int) * (1466020345201877104641 : Int) * (41348615510163932990831688268979658834104276245297288242630294172477441 : Int) = (3150793872858516592508532852744285212749890084729356030537246721 : Int) * 119575071253148757712599573593522533484608450561 * 345796285771187481262081 := rfl
  have hBridge15 : (q11EdgeS003G017082P00LogP2 * (q11EdgeS003G017082P00LogY ^ 2)) = N3.frac (3150793872858516592508532852744285212749890084729356030537246721) (41348615510163932990831688268979658834104276245297288242630294172477441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41348615510163932990831688268979658834104276245297288242630294172477441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41348615510163932990831688268979658834104276245297288242630294172477441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3150793872858516592508532852744285212749890084729356030537246721 : Int) * 41348615510163932990831688268979658834104276245297288242630294172477441 = (3150793872858516592508532852744285212749890084729356030537246721 : Int) * 41348615510163932990831688268979658834104276245297288242630294172477441 := rfl
  have hBridge19 : (q11EdgeS003G017082P00LogP2 * (q11EdgeS003G017082P00LogY ^ 2)) = q11EdgeS003G017082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P00LogY ^ 2) 2 q11EdgeS003G017082P00LogP2 q11EdgeS003G017082P00LogP3 q11EdgeS003G017082P00LogP2_exact hBridge19
theorem q11EdgeS003G017082P00LogP4_exact : (q11EdgeS003G017082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G017082P00LogP4 := by
  have hBridge1 : q11EdgeS003G017082P00LogP4 = N3.frac (4619127921148001775510864152157891047772836570636068267512201536811850892743351132161) (14298197665195602418176076745462806258702523257972282650715570991908580321185332381133181214721) := rfl
  have hBridge2 : q11EdgeS003G017082P00LogP3 = N3.frac (3150793872858516592508532852744285212749890084729356030537246721) (41348615510163932990831688268979658834104276245297288242630294172477441) := rfl
  have hBridge3 : q11EdgeS003G017082P00LogY = N3.frac (38288645121) (588044459009) := rfl
  have hInt4 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (38288645121 : Int) * (38288645121 : Int) * (345796285771187481262081 : Int) = (1466020345201877104641 : Int) * 588044459009 * 588044459009 := rfl
  have hBridge8 : (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogY) = N3.frac (1466020345201877104641) (345796285771187481262081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P00LogY ^ 2) = (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogY) := pow_two q11EdgeS003G017082P00LogY
  have hBridge10 : (q11EdgeS003G017082P00LogY ^ 2) = N3.frac (1466020345201877104641) (345796285771187481262081) := hBridge9.trans hBridge8
  have hInt11 : (41348615510163932990831688268979658834104276245297288242630294172477441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14298197665195602418176076745462806258702523257972282650715570991908580321185332381133181214721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3150793872858516592508532852744285212749890084729356030537246721 : Int) * (1466020345201877104641 : Int) * (14298197665195602418176076745462806258702523257972282650715570991908580321185332381133181214721 : Int) = (4619127921148001775510864152157891047772836570636068267512201536811850892743351132161 : Int) * 41348615510163932990831688268979658834104276245297288242630294172477441 * 345796285771187481262081 := rfl
  have hBridge15 : (q11EdgeS003G017082P00LogP3 * (q11EdgeS003G017082P00LogY ^ 2)) = N3.frac (4619127921148001775510864152157891047772836570636068267512201536811850892743351132161) (14298197665195602418176076745462806258702523257972282650715570991908580321185332381133181214721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14298197665195602418176076745462806258702523257972282650715570991908580321185332381133181214721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14298197665195602418176076745462806258702523257972282650715570991908580321185332381133181214721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4619127921148001775510864152157891047772836570636068267512201536811850892743351132161 : Int) * 14298197665195602418176076745462806258702523257972282650715570991908580321185332381133181214721 = (4619127921148001775510864152157891047772836570636068267512201536811850892743351132161 : Int) * 14298197665195602418176076745462806258702523257972282650715570991908580321185332381133181214721 := rfl
  have hBridge19 : (q11EdgeS003G017082P00LogP3 * (q11EdgeS003G017082P00LogY ^ 2)) = q11EdgeS003G017082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P00LogY ^ 2) 3 q11EdgeS003G017082P00LogP3 q11EdgeS003G017082P00LogP4 q11EdgeS003G017082P00LogP3_exact hBridge19
theorem q11EdgeS003G017082P00LogP5_exact : (q11EdgeS003G017082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G017082P00LogP5 := by
  have hBridge1 : q11EdgeS003G017082P00LogP5 = N3.frac (6771735509493022529682809566877504442005859667917619729349479130275820136259412659430048579609272017459201) (4944263645846904158551867757898774927088225570100382940333970863853729984798831735197538206592712153761973373736294401) := rfl
  have hBridge2 : q11EdgeS003G017082P00LogP4 = N3.frac (4619127921148001775510864152157891047772836570636068267512201536811850892743351132161) (14298197665195602418176076745462806258702523257972282650715570991908580321185332381133181214721) := rfl
  have hBridge3 : q11EdgeS003G017082P00LogY = N3.frac (38288645121) (588044459009) := rfl
  have hInt4 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (38288645121 : Int) * (38288645121 : Int) * (345796285771187481262081 : Int) = (1466020345201877104641 : Int) * 588044459009 * 588044459009 := rfl
  have hBridge8 : (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogY) = N3.frac (1466020345201877104641) (345796285771187481262081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P00LogY ^ 2) = (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogY) := pow_two q11EdgeS003G017082P00LogY
  have hBridge10 : (q11EdgeS003G017082P00LogY ^ 2) = N3.frac (1466020345201877104641) (345796285771187481262081) := hBridge9.trans hBridge8
  have hInt11 : (14298197665195602418176076745462806258702523257972282650715570991908580321185332381133181214721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4944263645846904158551867757898774927088225570100382940333970863853729984798831735197538206592712153761973373736294401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4619127921148001775510864152157891047772836570636068267512201536811850892743351132161 : Int) * (1466020345201877104641 : Int) * (4944263645846904158551867757898774927088225570100382940333970863853729984798831735197538206592712153761973373736294401 : Int) = (6771735509493022529682809566877504442005859667917619729349479130275820136259412659430048579609272017459201 : Int) * 14298197665195602418176076745462806258702523257972282650715570991908580321185332381133181214721 * 345796285771187481262081 := rfl
  have hBridge15 : (q11EdgeS003G017082P00LogP4 * (q11EdgeS003G017082P00LogY ^ 2)) = N3.frac (6771735509493022529682809566877504442005859667917619729349479130275820136259412659430048579609272017459201) (4944263645846904158551867757898774927088225570100382940333970863853729984798831735197538206592712153761973373736294401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4944263645846904158551867757898774927088225570100382940333970863853729984798831735197538206592712153761973373736294401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4944263645846904158551867757898774927088225570100382940333970863853729984798831735197538206592712153761973373736294401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6771735509493022529682809566877504442005859667917619729349479130275820136259412659430048579609272017459201 : Int) * 4944263645846904158551867757898774927088225570100382940333970863853729984798831735197538206592712153761973373736294401 = (6771735509493022529682809566877504442005859667917619729349479130275820136259412659430048579609272017459201 : Int) * 4944263645846904158551867757898774927088225570100382940333970863853729984798831735197538206592712153761973373736294401 := rfl
  have hBridge19 : (q11EdgeS003G017082P00LogP4 * (q11EdgeS003G017082P00LogY ^ 2)) = q11EdgeS003G017082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P00LogY ^ 2) 4 q11EdgeS003G017082P00LogP4 q11EdgeS003G017082P00LogP5 q11EdgeS003G017082P00LogP4_exact hBridge19
theorem q11EdgeS003G017082P00LogP6_exact : (q11EdgeS003G017082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G017082P00LogP6 := by
  have hBridge1 : q11EdgeS003G017082P00LogP6 = N3.frac (9927502029242770022109463579887206710279868734249933555315096848806788678558508569314743649814504940759878299406789299225251841) (1709708004607369364514634540741917768674760412247715671676576266547867362744961883772241198741233517781036456446732687182956466143775653908481) := rfl
  have hBridge2 : q11EdgeS003G017082P00LogP5 = N3.frac (6771735509493022529682809566877504442005859667917619729349479130275820136259412659430048579609272017459201) (4944263645846904158551867757898774927088225570100382940333970863853729984798831735197538206592712153761973373736294401) := rfl
  have hBridge3 : q11EdgeS003G017082P00LogY = N3.frac (38288645121) (588044459009) := rfl
  have hInt4 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (38288645121 : Int) * (38288645121 : Int) * (345796285771187481262081 : Int) = (1466020345201877104641 : Int) * 588044459009 * 588044459009 := rfl
  have hBridge8 : (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogY) = N3.frac (1466020345201877104641) (345796285771187481262081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P00LogY ^ 2) = (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogY) := pow_two q11EdgeS003G017082P00LogY
  have hBridge10 : (q11EdgeS003G017082P00LogY ^ 2) = N3.frac (1466020345201877104641) (345796285771187481262081) := hBridge9.trans hBridge8
  have hInt11 : (4944263645846904158551867757898774927088225570100382940333970863853729984798831735197538206592712153761973373736294401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1709708004607369364514634540741917768674760412247715671676576266547867362744961883772241198741233517781036456446732687182956466143775653908481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6771735509493022529682809566877504442005859667917619729349479130275820136259412659430048579609272017459201 : Int) * (1466020345201877104641 : Int) * (1709708004607369364514634540741917768674760412247715671676576266547867362744961883772241198741233517781036456446732687182956466143775653908481 : Int) = (9927502029242770022109463579887206710279868734249933555315096848806788678558508569314743649814504940759878299406789299225251841 : Int) * 4944263645846904158551867757898774927088225570100382940333970863853729984798831735197538206592712153761973373736294401 * 345796285771187481262081 := rfl
  have hBridge15 : (q11EdgeS003G017082P00LogP5 * (q11EdgeS003G017082P00LogY ^ 2)) = N3.frac (9927502029242770022109463579887206710279868734249933555315096848806788678558508569314743649814504940759878299406789299225251841) (1709708004607369364514634540741917768674760412247715671676576266547867362744961883772241198741233517781036456446732687182956466143775653908481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1709708004607369364514634540741917768674760412247715671676576266547867362744961883772241198741233517781036456446732687182956466143775653908481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1709708004607369364514634540741917768674760412247715671676576266547867362744961883772241198741233517781036456446732687182956466143775653908481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9927502029242770022109463579887206710279868734249933555315096848806788678558508569314743649814504940759878299406789299225251841 : Int) * 1709708004607369364514634540741917768674760412247715671676576266547867362744961883772241198741233517781036456446732687182956466143775653908481 = (9927502029242770022109463579887206710279868734249933555315096848806788678558508569314743649814504940759878299406789299225251841 : Int) * 1709708004607369364514634540741917768674760412247715671676576266547867362744961883772241198741233517781036456446732687182956466143775653908481 := rfl
  have hBridge19 : (q11EdgeS003G017082P00LogP5 * (q11EdgeS003G017082P00LogY ^ 2)) = q11EdgeS003G017082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P00LogY ^ 2) 5 q11EdgeS003G017082P00LogP5 q11EdgeS003G017082P00LogP6 q11EdgeS003G017082P00LogP5_exact hBridge19
def q11EdgeS003G017082P00LogPositive : QI := ⟨((833816017879 : Rat) / 549755813888), ((104227002235 : Rat) / 68719476736)⟩
theorem q11EdgeS003G017082P00LogPositive_exact : logPos q11EdgeS003G017082P00LogArgument q11EdgeS003G017082P00LogK = q11EdgeS003G017082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G017082P00LogArgument q11EdgeS003G017082P00LogK q11EdgeS003G017082P00LogDown q11EdgeS003G017082P00LogUp q11EdgeS003G017082P00LogY q11EdgeS003G017082P00LogH0 q11EdgeS003G017082P00LogP6 q11EdgeS003G017082P00LogPositive
    q11EdgeS003G017082P00LogDown_exact q11EdgeS003G017082P00LogUp_exact q11EdgeS003G017082P00LogY_exact q11EdgeS003G017082P00LogH0_exact q11EdgeS003G017082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P00LogDown = N3.frac (313166552065) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G017082P00LogUp = N3.frac (1252666208261) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G017082P00LogY = N3.frac (38288645121) (588044459009) := rfl
  have hBridge7 : q11EdgeS003G017082P00LogH0 = N3.frac (272319774255354989045136092031574571526452470086619705375994554974026465369371783704168640625464355647516369506988370836) (271934500521579728720352726684432620989852406355521061718368397511955149163935745435864601362599168456908535555496192055) := rfl
  have hBridge8 : q11EdgeS003G017082P00LogP6 = N3.frac (9927502029242770022109463579887206710279868734249933555315096848806788678558508569314743649814504940759878299406789299225251841) (1709708004607369364514634540741917768674760412247715671676576266547867362744961883772241198741233517781036456446732687182956466143775653908481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (313166552065 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313166552064 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G017082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (588044459009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 588044459008 rfl
  have hInt15 : (0 : Int) * 588044459009 ≤ (38288645121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38288645121 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G017082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (271934500521579728720352726684432620989852406355521061718368397511955149163935745435864601362599168456908535555496192055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (159909576245094979905420799010805218872089696374089216058483244233079927299978494078070140414443072261356037119326199553542038973495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38288645121 : Int) * (272319774255354989045136092031574571526452470086619705375994554974026465369371783704168640625464355647516369506988370836 : Int) * (159909576245094979905420799010805218872089696374089216058483244233079927299978494078070140414443072261356037119326199553542038973495 : Int) = (10426755195894119209426058478945754696023969891220450029627031387828824704989872408959683929245388189222686437091383460413550091156 : Int) * 588044459009 * 271934500521579728720352726684432620989852406355521061718368397511955149163935745435864601362599168456908535555496192055 := rfl
  have hBridge21 : (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogH0) = N3.frac (10426755195894119209426058478945754696023969891220450029627031387828824704989872408959683929245388189222686437091383460413550091156) (159909576245094979905420799010805218872089696374089216058483244233079927299978494078070140414443072261356037119326199553542038973495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (159909576245094979905420799010805218872089696374089216058483244233079927299978494078070140414443072261356037119326199553542038973495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (159909576245094979905420799010805218872089696374089216058483244233079927299978494078070140414443072261356037119326199553542038973495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (10426755195894119209426058478945754696023969891220450029627031387828824704989872408959683929245388189222686437091383460413550091156 : Int) * (159909576245094979905420799010805218872089696374089216058483244233079927299978494078070140414443072261356037119326199553542038973495 : Int) = (20853510391788238418852116957891509392047939782440900059254062775657649409979744817919367858490776378445372874182766920827100182312 : Int) * 1 * 159909576245094979905420799010805218872089696374089216058483244233079927299978494078070140414443072261356037119326199553542038973495 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogH0)) = N3.frac (20853510391788238418852116957891509392047939782440900059254062775657649409979744817919367858490776378445372874182766920827100182312) (159909576245094979905420799010805218872089696374089216058483244233079927299978494078070140414443072261356037119326199553542038973495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1709708004607369364514634540741917768674760412247715671676576266547867362744961883772241198741233517781036456446732687182956466143775653908481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1005384318632697397410648390373926203769513893492897779847103354679469647328048672183173111885250315744887565150525313460138463338714978815277926041955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38288645121 : Int) * (9927502029242770022109463579887206710279868734249933555315096848806788678558508569314743649814504940759878299406789299225251841 : Int) * (1005384318632697397410648390373926203769513893492897779847103354679469647328048672183173111885250315744887565150525313460138463338714978815277926041955329 : Int) = (380110602135683785731566574825975490937875756556159164017289566577708524008967276445529649760835877155056108281135540296055947981900917761 : Int) * 588044459009 * 1709708004607369364514634540741917768674760412247715671676576266547867362744961883772241198741233517781036456446732687182956466143775653908481 := rfl
  have hBridge31 : (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogP6) = N3.frac (380110602135683785731566574825975490937875756556159164017289566577708524008967276445529649760835877155056108281135540296055947981900917761) (1005384318632697397410648390373926203769513893492897779847103354679469647328048672183173111885250315744887565150525313460138463338714978815277926041955329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (588044459009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (38288645121 : Int) * (38288645121 : Int) * (345796285771187481262081 : Int) = (1466020345201877104641 : Int) * 588044459009 * 588044459009 := rfl
  have hBridge36 : (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogY) = N3.frac (1466020345201877104641) (345796285771187481262081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G017082P00LogY ^ 2) = (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogY) := pow_two q11EdgeS003G017082P00LogY
  have hBridge38 : (q11EdgeS003G017082P00LogY ^ 2) = N3.frac (1466020345201877104641) (345796285771187481262081) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 345796285771187481262081 - (1466020345201877104641 : Int) * 1) * (345796285771187481262081 : Int) = (344330265425985604157440 : Int) * 1 * 345796285771187481262081 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G017082P00LogY ^ 2)) = N3.frac (344330265425985604157440) (345796285771187481262081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1005384318632697397410648390373926203769513893492897779847103354679469647328048672183173111885250315744887565150525313460138463338714978815277926041955329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (345796285771187481262081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1001121942411462487787822170841974444630901100729094192915901771536949516875236380789388252335602525920537797970304391670263593496194799916372112399400960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (344330265425985604157440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (380110602135683785731566574825975490937875756556159164017289566577708524008967276445529649760835877155056108281135540296055947981900917761 : Int) * 345796285771187481262081 * (1001121942411462487787822170841974444630901100729094192915901771536949516875236380789388252335602525920537797970304391670263593496194799916372112399400960 : Int) = (380110602135683785731566574825975490937875756556159164017289566577708524008967276445529649760835877155056108281135540296055947981900917761 : Int) * 1005384318632697397410648390373926203769513893492897779847103354679469647328048672183173111885250315744887565150525313460138463338714978815277926041955329 * (344330265425985604157440 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogP6) / ((1 : Rat) - (q11EdgeS003G017082P00LogY ^ 2))) = N3.frac (380110602135683785731566574825975490937875756556159164017289566577708524008967276445529649760835877155056108281135540296055947981900917761) (1001121942411462487787822170841974444630901100729094192915901771536949516875236380789388252335602525920537797970304391670263593496194799916372112399400960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1001121942411462487787822170841974444630901100729094192915901771536949516875236380789388252335602525920537797970304391670263593496194799916372112399400960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (500560971205731243893911085420987222315450550364547096457950885768474758437618190394694126167801262960268898985152195835131796748097399958186056199700480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (380110602135683785731566574825975490937875756556159164017289566577708524008967276445529649760835877155056108281135540296055947981900917761 : Int) * (500560971205731243893911085420987222315450550364547096457950885768474758437618190394694126167801262960268898985152195835131796748097399958186056199700480 : Int) = (380110602135683785731566574825975490937875756556159164017289566577708524008967276445529649760835877155056108281135540296055947981900917761 : Int) * 1 * 1001121942411462487787822170841974444630901100729094192915901771536949516875236380789388252335602525920537797970304391670263593496194799916372112399400960 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogP6) / ((1 : Rat) - (q11EdgeS003G017082P00LogY ^ 2)))) = N3.frac (380110602135683785731566574825975490937875756556159164017289566577708524008967276445529649760835877155056108281135540296055947981900917761) (500560971205731243893911085420987222315450550364547096457950885768474758437618190394694126167801262960268898985152195835131796748097399958186056199700480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G017082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G017082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G017082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G017082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1252666208261 : Int) * 274877906944 - (313166552065 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G017082P00LogUp - q11EdgeS003G017082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1252666208260 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (313166552065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1252666208260 : Int) = (1 : Int) * 1099511627776 * (313166552065 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G017082P00LogUp - q11EdgeS003G017082P00LogDown) / q11EdgeS003G017082P00LogDown) = N3.frac (1) (1252666208260) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (159909576245094979905420799010805218872089696374089216058483244233079927299978494078070140414443072261356037119326199553542038973495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (500560971205731243893911085420987222315450550364547096457950885768474758437618190394694126167801262960268898985152195835131796748097399958186056199700480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5506170683263043682833021939630859445469956054010018061037459743453222342813800094341635387845813892562957888836674154186449764229071399540046618196705280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((20853510391788238418852116957891509392047939782440900059254062775657649409979744817919367858490776378445372874182766920827100182312 : Int) * 500560971205731243893911085420987222315450550364547096457950885768474758437618190394694126167801262960268898985152195835131796748097399958186056199700480 - (380110602135683785731566574825975490937875756556159164017289566577708524008967276445529649760835877155056108281135540296055947981900917761 : Int) * 159909576245094979905420799010805218872089696374089216058483244233079927299978494078070140414443072261356037119326199553542038973495) * (5506170683263043682833021939630859445469956054010018061037459743453222342813800094341635387845813892562957888836674154186449764229071399540046618196705280 : Int) = (718049476826795136952966156173921108354075962938156796177098900575326509503449555437891724408066548681496701748644931394611997851869398127142808005024757 : Int) * 159909576245094979905420799010805218872089696374089216058483244233079927299978494078070140414443072261356037119326199553542038973495 * 500560971205731243893911085420987222315450550364547096457950885768474758437618190394694126167801262960268898985152195835131796748097399958186056199700480 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogP6) / ((1 : Rat) - (q11EdgeS003G017082P00LogY ^ 2))))) = N3.frac (718049476826795136952966156173921108354075962938156796177098900575326509503449555437891724408066548681496701748644931394611997851869398127142808005024757) (5506170683263043682833021939630859445469956054010018061037459743453222342813800094341635387845813892562957888836674154186449764229071399540046618196705280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G017082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5506170683263043682833021939630859445469956054010018061037459743453222342813800094341635387845813892562957888836674154186449764229071399540046618196705280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (525109356237701767237951463664136833712573628808023267844911550851175531655673989710010088715154065376563824542682090204853989050776615098957692928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((718049476826795136952966156173921108354075962938156796177098900575326509503449555437891724408066548681496701748644931394611997851869398127142808005024757 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 5506170683263043682833021939630859445469956054010018061037459743453222342813800094341635387845813892562957888836674154186449764229071399540046618196705280) * (525109356237701767237951463664136833712573628808023267844911550851175531655673989710010088715154065376563824542682090204853989050776615098957692928000000000000000000000 : Int) = (796434673919487751463231266900128307516604019543716753098633665586694063503589554406767907737975362191907242801586015027603425341819532931019229460932152506231117359077 : Int) * 5506170683263043682833021939630859445469956054010018061037459743453222342813800094341635387845813892562957888836674154186449764229071399540046618196705280 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogP6) / ((1 : Rat) - (q11EdgeS003G017082P00LogY ^ 2))))) + ((q11EdgeS003G017082P00LogK : Rat) * L2.lo)) = N3.frac (796434673919487751463231266900128307516604019543716753098633665586694063503589554406767907737975362191907242801586015027603425341819532931019229460932152506231117359077) (525109356237701767237951463664136833712573628808023267844911550851175531655673989710010088715154065376563824542682090204853989050776615098957692928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (159909576245094979905420799010805218872089696374089216058483244233079927299978494078070140414443072261356037119326199553542038973495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (500560971205731243893911085420987222315450550364547096457950885768474758437618190394694126167801262960268898985152195835131796748097399958186056199700480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5506170683263043682833021939630859445469956054010018061037459743453222342813800094341635387845813892562957888836674154186449764229071399540046618196705280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((20853510391788238418852116957891509392047939782440900059254062775657649409979744817919367858490776378445372874182766920827100182312 : Int) * 500560971205731243893911085420987222315450550364547096457950885768474758437618190394694126167801262960268898985152195835131796748097399958186056199700480 + (380110602135683785731566574825975490937875756556159164017289566577708524008967276445529649760835877155056108281135540296055947981900917761 : Int) * 159909576245094979905420799010805218872089696374089216058483244233079927299978494078070140414443072261356037119326199553542038973495) * (5506170683263043682833021939630859445469956054010018061037459743453222342813800094341635387845813892562957888836674154186449764229071399540046618196705280 : Int) = (718049476826803499386213141217207202818722134398957429443743136076934889873914265025419921688148350333791440137942342628994182833755911357998409825215499 : Int) * 159909576245094979905420799010805218872089696374089216058483244233079927299978494078070140414443072261356037119326199553542038973495 * 500560971205731243893911085420987222315450550364547096457950885768474758437618190394694126167801262960268898985152195835131796748097399958186056199700480 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogP6) / ((1 : Rat) - (q11EdgeS003G017082P00LogY ^ 2))))) = N3.frac (718049476826803499386213141217207202818722134398957429443743136076934889873914265025419921688148350333791440137942342628994182833755911357998409825215499) (5506170683263043682833021939630859445469956054010018061037459743453222342813800094341635387845813892562957888836674154186449764229071399540046618196705280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5506170683263043682833021939630859445469956054010018061037459743453222342813800094341635387845813892562957888836674154186449764229071399540046618196705280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1252666208260 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5506170683263043682833021939630859445469956054010018061037459743453222342813800094341635387845813892562957888836674154186449764229071399540046618196705280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((718049476826803499386213141217207202818722134398957429443743136076934889873914265025419921688148350333791440137942342628994182833755911357998409825215499 : Int) * 1252666208260 + (1 : Int) * 5506170683263043682833021939630859445469956054010018061037459743453222342813800094341635387845813892562957888836674154186449764229071399540046618196705280) * (5506170683263043682833021939630859445469956054010018061037459743453222342813800094341635387845813892562957888836674154186449764229071399540046618196705280 : Int) = (718049476831199060348068510299495583649887558819320611863616947051382656640922641915707699054987652246586069779006591870848058524241881651453247814460427 : Int) * 5506170683263043682833021939630859445469956054010018061037459743453222342813800094341635387845813892562957888836674154186449764229071399540046618196705280 * 1252666208260 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogP6) / ((1 : Rat) - (q11EdgeS003G017082P00LogY ^ 2))))) + ((q11EdgeS003G017082P00LogUp - q11EdgeS003G017082P00LogDown) / q11EdgeS003G017082P00LogDown)) = N3.frac (718049476831199060348068510299495583649887558819320611863616947051382656640922641915707699054987652246586069779006591870848058524241881651453247814460427) (5506170683263043682833021939630859445469956054010018061037459743453222342813800094341635387845813892562957888836674154186449764229071399540046618196705280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G017082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5506170683263043682833021939630859445469956054010018061037459743453222342813800094341635387845813892562957888836674154186449764229071399540046618196705280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (525109356237701767237951463664136833712573628808023267844911550851175531655673989710010088715154065376563824542682090204853989050776615098957692928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((718049476831199060348068510299495583649887558819320611863616947051382656640922641915707699054987652246586069779006591870848058524241881651453247814460427 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 5506170683263043682833021939630859445469956054010018061037459743453222342813800094341635387845813892562957888836674154186449764229071399540046618196705280) * (525109356237701767237951463664136833712573628808023267844911550851175531655673989710010088715154065376563824542682090204853989050776615098957692928000000000000000000000 : Int) = (796434673919907742327614458532599445770910587666621104769610109696045811327261658857444102818975566636198609264870821113319861389377919908470872387901090647012528838683 : Int) * 5506170683263043682833021939630859445469956054010018061037459743453222342813800094341635387845813892562957888836674154186449764229071399540046618196705280 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogP6) / ((1 : Rat) - (q11EdgeS003G017082P00LogY ^ 2))))) + ((q11EdgeS003G017082P00LogUp - q11EdgeS003G017082P00LogDown) / q11EdgeS003G017082P00LogDown)) + ((q11EdgeS003G017082P00LogK : Rat) * L2.hi)) = N3.frac (796434673919907742327614458532599445770910587666621104769610109696045811327261658857444102818975566636198609264870821113319861389377919908470872387901090647012528838683) (525109356237701767237951463664136833712573628808023267844911550851175531655673989710010088715154065376563824542682090204853989050776615098957692928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (525109356237701767237951463664136833712573628808023267844911550851175531655673989710010088715154065376563824542682090204853989050776615098957692928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1667632035758 : Int) * 525109356237701767237951463664136833712573628808023267844911550851175531655673989710010088715154065376563824542682090204853989050776615098957692928000000000000000000000 ≤ (796434673919487751463231266900128307516604019543716753098633665586694063503589554406767907737975362191907242801586015027603425341819532931019229460932152506231117359077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212317729132267934278511040865696025547246872518642563344834266998076833101827953248519945678146241844640527750190755883635190241771225911086280997653830342042558922752 rfl
  have hInt114 : (796434673919487751463231266900128307516604019543716753098633665586694063503589554406767907737975362191907242801586015027603425341819532931019229460932152506231117359077 : Int) * 1099511627776 < ((1667632035758 : Int)+1) * 525109356237701767237951463664136833712573628808023267844911550851175531655673989710010088715154065376563824542682090204853989050776615098957692928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312791627105433832959440422798440808165326756289380704500077283853098698553846036461490143037007823531923296792491334321218798809005389187871411930346169657957441077247 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogP6) / ((1 : Rat) - (q11EdgeS003G017082P00LogY ^ 2))))) + ((q11EdgeS003G017082P00LogK : Rat) * L2.lo))) = N3.frac (1667632035758) 1099511627776 := root129_rdn_cert (1667632035758 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (525109356237701767237951463664136833712573628808023267844911550851175531655673989710010088715154065376563824542682090204853989050776615098957692928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1667632035760 : Int)-1) * 525109356237701767237951463664136833712573628808023267844911550851175531655673989710010088715154065376563824542682090204853989050776615098957692928000000000000000000000 < (796434673919907742327614458532599445770910587666621104769610109696045811327261658857444102818975566636198609264870821113319861389377919908470872387901090647012528838683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148993211843578461073043536533716950777469778219874933525549509903282291692631520943168815694582027337689982402098247487107017169771133769262853030474614886488246059007 rfl
  have hInt118 : (796434673919907742327614458532599445770910587666621104769610109696045811327261658857444102818975566636198609264870821113319861389377919908470872387901090647012528838683 : Int) * 1099511627776 ≤ (1667632035760 : Int) * 525109356237701767237951463664136833712573628808023267844911550851175531655673989710010088715154065376563824542682090204853989050776615098957692928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 376116144394123306164907927130419882935103850588148334319362040947893239963042468766841273020572038038873842140583842717746971881005481329694839897525385113511753940992 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogP6) / ((1 : Rat) - (q11EdgeS003G017082P00LogY ^ 2))))) + ((q11EdgeS003G017082P00LogUp - q11EdgeS003G017082P00LogDown) / q11EdgeS003G017082P00LogDown)) + ((q11EdgeS003G017082P00LogK : Rat) * L2.hi))) = N3.frac (1667632035760) 1099511627776 := root129_rup_cert (1667632035760 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G017082P00LogPositive.lo = N3.frac (833816017879) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G017082P00LogPositive.hi = N3.frac (104227002235) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1667632035758 : Int) * 549755813888 = (833816017879 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogP6) / ((1 : Rat) - (q11EdgeS003G017082P00LogY ^ 2))))) + ((q11EdgeS003G017082P00LogK : Rat) * L2.lo))) = q11EdgeS003G017082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1667632035760 : Int) * 68719476736 = (104227002235 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082P00LogY * q11EdgeS003G017082P00LogP6) / ((1 : Rat) - (q11EdgeS003G017082P00LogY ^ 2))))) + ((q11EdgeS003G017082P00LogUp - q11EdgeS003G017082P00LogDown) / q11EdgeS003G017082P00LogDown)) + ((q11EdgeS003G017082P00LogK : Rat) * L2.hi))) = q11EdgeS003G017082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G017082P00LogValue : QI := ⟨((833816017879 : Rat) / 549755813888), ((104227002235 : Rat) / 68719476736)⟩
theorem q11EdgeS003G017082P00LogValue_exact : logI q11EdgeS003G017082P00LogArgument = q11EdgeS003G017082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G017082P00LogArgument q11EdgeS003G017082P00LogK q11EdgeS003G017082P00LogPositive q11EdgeS003G017082P00LogValue q11EdgeS003G017082P00LogK_exact q11EdgeS003G017082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P00LogArgument = N3.frac (117693909969018316719352566614556293758618881) (25826078343134631049929012346377372025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25826078343134631049929012346377372025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25826078343134631049929012346377372024999999 rfl
  have hInt7 : (0 : Int) * 25826078343134631049929012346377372025000000 < (117693909969018316719352566614556293758618881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117693909969018316719352566614556293758618880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G017082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082P00LogPositive.lo = N3.frac (833816017879) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G017082P00LogPositive.hi = N3.frac (104227002235) (68719476736) := rfl
  have hBridge11 : q11EdgeS003G017082P00LogValue.lo = N3.frac (833816017879) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G017082P00LogValue.hi = N3.frac (104227002235) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (833816017879 : Int) * 549755813888 = (833816017879 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G017082P00LogPositive.lo = q11EdgeS003G017082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (104227002235 : Int) * 68719476736 = (104227002235 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS003G017082P00LogPositive.hi = q11EdgeS003G017082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G017082P00AtanMagnitude : Rat := ((3583069674140511018453 : Rat) / 488582457650000000000)
def q11EdgeS003G017082P00AtanReduced : Rat := ((488582457650000000000 : Rat) / 3583069674140511018453)
def q11EdgeS003G017082P00AtanRatio : Rat := ((-1628739843540511018453 : Rat) / 14820861154212044073812)
def q11EdgeS003G017082P00AtanDown : Rat := ((-120830927297 : Rat) / 1099511627776)
def q11EdgeS003G017082P00AtanUp : Rat := ((-1887983239 : Rat) / 17179869184)
def q11EdgeS003G017082P00AtanIndex : Nat := 1
theorem q11EdgeS003G017082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G017082P00AtanArgument = q11EdgeS003G017082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G017082P00AtanArgument = N3.frac (3583069674140511018453) (488582457650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (488582457650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 488582457649999999999 rfl
  have hInt5 : (0 : Int) * 488582457650000000000 ≤ (3583069674140511018453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3583069674140511018453 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G017082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G017082P00AtanMagnitude = N3.frac (3583069674140511018453) (488582457650000000000) := rfl
  have hInt8 : (488582457650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (488582457650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3583069674140511018453 : Int) * 488582457650000000000 = (3583069674140511018453 : Int) * 488582457650000000000 := rfl
  have hBridge11 : q11EdgeS003G017082P00AtanArgument = q11EdgeS003G017082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G017082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G017082P00AtanMagnitude = q11EdgeS003G017082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G017082P00AtanMagnitude = N3.frac (3583069674140511018453) (488582457650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (488582457650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 488582457649999999999 rfl
  have hInt5 : (1 : Int) * 488582457650000000000 < (3583069674140511018453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3094487216490511018452 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G017082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (488582457650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3583069674140511018453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3583069674140511018453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 488582457650000000000 * (3583069674140511018453 : Int) = (488582457650000000000 : Int) * 1 * (3583069674140511018453 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G017082P00AtanMagnitude) = N3.frac (488582457650000000000) (3583069674140511018453) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G017082P00AtanReduced = N3.frac (488582457650000000000) (3583069674140511018453) := rfl
  have hInt14 : (3583069674140511018453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3583069674140511018453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (488582457650000000000 : Int) * 3583069674140511018453 = (488582457650000000000 : Int) * 3583069674140511018453 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G017082P00AtanMagnitude) = q11EdgeS003G017082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G017082P00AtanIndex_exact : atIdx q11EdgeS003G017082P00AtanReduced = q11EdgeS003G017082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G017082P00AtanReduced = N3.frac (488582457650000000000) (3583069674140511018453) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3583069674140511018453 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3583069674140511018452 rfl
  have hInt12 : (1 : Int) * 3583069674140511018453 ≤ (488582457650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 325589987059488981547 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G017082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3583069674140511018453 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3583069674140511018452 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (488582457650000000000 : Int) * 8 < (3 : Int) * 3583069674140511018453 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6840549361221533055358 rfl
  have hBridge25 : q11EdgeS003G017082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G017082P00AtanIndex]
theorem q11EdgeS003G017082P00AtanRatio_exact : (q11EdgeS003G017082P00AtanReduced - (q11EdgeS003G017082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G017082P00AtanReduced * ((q11EdgeS003G017082P00AtanIndex : Rat) / 4)) = q11EdgeS003G017082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G017082P00AtanReduced = N3.frac (488582457650000000000) (3583069674140511018453) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G017082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G017082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G017082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G017082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3583069674140511018453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14332278696562044073812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((488582457650000000000 : Int) * 4 - (1 : Int) * 3583069674140511018453) * (14332278696562044073812 : Int) = (-1628739843540511018453 : Int) * 3583069674140511018453 * 4 := rfl
  have hBridge16 : (q11EdgeS003G017082P00AtanReduced - ((q11EdgeS003G017082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1628739843540511018453) (14332278696562044073812) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3583069674140511018453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3583069674140511018453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (488582457650000000000 : Int) * (1 : Int) * (3583069674140511018453 : Int) = (122145614412500000000 : Int) * 3583069674140511018453 * 4 := rfl
  have hBridge22 : (q11EdgeS003G017082P00AtanReduced * ((q11EdgeS003G017082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (122145614412500000000) (3583069674140511018453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3583069674140511018453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3583069674140511018453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3583069674140511018453 + (122145614412500000000 : Int) * 1) * (3583069674140511018453 : Int) = (3705215288553011018453 : Int) * 1 * 3583069674140511018453 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G017082P00AtanReduced * ((q11EdgeS003G017082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3705215288553011018453) (3583069674140511018453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14332278696562044073812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3583069674140511018453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14820861154212044073812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3705215288553011018453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1628739843540511018453 : Int) * 3583069674140511018453 * (14820861154212044073812 : Int) = (-1628739843540511018453 : Int) * 14332278696562044073812 * (3705215288553011018453 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G017082P00AtanReduced - ((q11EdgeS003G017082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082P00AtanReduced * ((q11EdgeS003G017082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1628739843540511018453) (14820861154212044073812) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G017082P00AtanRatio = N3.frac (-1628739843540511018453) (14820861154212044073812) := rfl
  have hInt35 : (14820861154212044073812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14820861154212044073812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1628739843540511018453 : Int) * 14820861154212044073812 = (-1628739843540511018453 : Int) * 14820861154212044073812 := rfl
  have hBridge38 : ((q11EdgeS003G017082P00AtanReduced - ((q11EdgeS003G017082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082P00AtanReduced * ((q11EdgeS003G017082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G017082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G017082P00AtanDown_exact : rdn q11EdgeS003G017082P00AtanRatio = q11EdgeS003G017082P00AtanDown := by
  have hBridge1 : q11EdgeS003G017082P00AtanRatio = N3.frac (-1628739843540511018453) (14820861154212044073812) := rfl
  have hInt2 : 0 < (14820861154212044073812 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-120830927297 : Int) * 14820861154212044073812 ≤ (-1628739843540511018453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8672173906415870295636 rfl
  have hInt4 : (-1628739843540511018453 : Int) * 1099511627776 < ((-120830927297 : Int)+1) * 14820861154212044073812 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6148687247796173778175 rfl
  have hBridge5 : (rdn q11EdgeS003G017082P00AtanRatio) = N3.frac (-120830927297) 1099511627776 := root129_rdn_cert (-120830927297 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082P00AtanDown = N3.frac (-120830927297) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-120830927297 : Int) * 1099511627776 = (-120830927297 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G017082P00AtanRatio) = q11EdgeS003G017082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G017082P00AtanUp_exact : rup q11EdgeS003G017082P00AtanRatio = q11EdgeS003G017082P00AtanUp := by
  have hBridge1 : q11EdgeS003G017082P00AtanRatio = N3.frac (-1628739843540511018453) (14820861154212044073812) := rfl
  have hInt2 : 0 < (14820861154212044073812 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-120830927296 : Int)-1) * 14820861154212044073812 < (-1628739843540511018453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8672173906415870295635 rfl
  have hInt4 : (-1628739843540511018453 : Int) * 1099511627776 ≤ (-120830927296 : Int) * 14820861154212044073812 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6148687247796173778176 rfl
  have hBridge5 : (rup q11EdgeS003G017082P00AtanRatio) = N3.frac (-120830927296) 1099511627776 := root129_rup_cert (-120830927296 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082P00AtanUp = N3.frac (-1887983239) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-120830927296 : Int) * 17179869184 = (-1887983239 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G017082P00AtanRatio) = q11EdgeS003G017082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G017082P00AtanH0 : Rat := ((8911735171336911510005118290887217831529202051741983040720408633605086476132530342001159095178650068563535696754261823112773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G017082P00AtanH1 : Rat := ((2449341060248062244401491354123047522507691497155208693800156459930042659171959992602593068091407163 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G017082P00AtanH2 : Rat := ((1213960895437230264349449543154978413881610507943155205454749668131186508613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G017082P00AtanH3 : Rat := ((143343006459140573782413221843080557132870051748159 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G017082P00AtanH4 : Rat := ((13166782998837844824232055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G017082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082P00AtanP1 : Rat := ((14600112991452899726209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G017082P00AtanP2 : Rat := ((213163299363191740433693846324238187161511681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G017082P00AtanP3 : Rat := ((3112208256333499356649270143130057692473851704972299010187455347329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G017082P00AtanP4 : Rat := ((45438592195401700252703982396202916809930246576773343830847930227413730279610717099445761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G017082P00AtanP5 : Rat := ((663408580225414700287611230533460234527919127633806388494281079578365234595424506696246960865422290782545650049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G017082P00AtanP6 : Rat := ((9685840230790400438380315892532811550176216528794807244705991158519170052862750525283713558242379726059022394521525195822236027434241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G017082P00AtanH6_exact : hsum (-q11EdgeS003G017082P00AtanDown ^ 2) 6 0 = q11EdgeS003G017082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G017082P00AtanDown = N3.frac (-120830927297) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120830927297 : Int) * (-120830927297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14600112991452899726209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanDown) = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P00AtanDown ^ 2) = (q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanDown) := pow_two q11EdgeS003G017082P00AtanDown
  have hBridge8 : (q11EdgeS003G017082P00AtanDown ^ 2) = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P00AtanDown ^ 2)) = N3.frac (-14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G017082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G017082P00AtanH5_exact : hsum (-q11EdgeS003G017082P00AtanDown ^ 2) 5 1 = q11EdgeS003G017082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G017082P00AtanDown = N3.frac (-120830927297) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120830927297 : Int) * (-120830927297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14600112991452899726209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanDown) = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P00AtanDown ^ 2) = (q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanDown) := pow_two q11EdgeS003G017082P00AtanDown
  have hBridge8 : (q11EdgeS003G017082P00AtanDown ^ 2) = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P00AtanDown ^ 2)) = N3.frac (-14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14600112991452899726209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P00AtanDown ^ 2)) * q11EdgeS003G017082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082P00AtanDown ^ 2)) * q11EdgeS003G017082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082P00AtanDown ^ 2)) * q11EdgeS003G017082P00AtanH6)) = q11EdgeS003G017082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P00AtanDown ^ 2) 5 0 q11EdgeS003G017082P00AtanH6 q11EdgeS003G017082P00AtanH5 q11EdgeS003G017082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3b52178555cf1557 : q11EdgeS003G017082P00AtanH4 = N3.frac (13166782998837844824232055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G017082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P00AtanH4_exact : hsum (-q11EdgeS003G017082P00AtanDown ^ 2) 4 2 = q11EdgeS003G017082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G017082P00AtanDown = N3.frac (-120830927297) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120830927297 : Int) * (-120830927297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14600112991452899726209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanDown) = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P00AtanDown ^ 2) = (q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanDown) := pow_two q11EdgeS003G017082P00AtanDown
  have hBridge8 : (q11EdgeS003G017082P00AtanDown ^ 2) = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P00AtanDown ^ 2)) = N3.frac (-14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P00AtanH4 = N3.frac (13166782998837844824232055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3b52178555cf1557
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14600112991452899726209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14600112991452899726209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P00AtanDown ^ 2)) * q11EdgeS003G017082P00AtanH5) = N3.frac (-14600112991452899726209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14600112991452899726209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13166782998837844824232055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082P00AtanDown ^ 2)) * q11EdgeS003G017082P00AtanH5)) = N3.frac (13166782998837844824232055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13166782998837844824232055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13166782998837844824232055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082P00AtanDown ^ 2)) * q11EdgeS003G017082P00AtanH5)) = q11EdgeS003G017082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P00AtanDown ^ 2) 4 1 q11EdgeS003G017082P00AtanH5 q11EdgeS003G017082P00AtanH4 q11EdgeS003G017082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9ca7a0d1cef09ab4 : q11EdgeS003G017082P00AtanH3 = N3.frac (143343006459140573782413221843080557132870051748159) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G017082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P00AtanH3_exact : hsum (-q11EdgeS003G017082P00AtanDown ^ 2) 3 3 = q11EdgeS003G017082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G017082P00AtanDown = N3.frac (-120830927297) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120830927297 : Int) * (-120830927297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14600112991452899726209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanDown) = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P00AtanDown ^ 2) = (q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanDown) := pow_two q11EdgeS003G017082P00AtanDown
  have hBridge8 : (q11EdgeS003G017082P00AtanDown ^ 2) = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P00AtanDown ^ 2)) = N3.frac (-14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P00AtanH3 = N3.frac (143343006459140573782413221843080557132870051748159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9ca7a0d1cef09ab4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P00AtanH4 = N3.frac (13166782998837844824232055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3b52178555cf1557
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14600112991452899726209 : Int) * (13166782998837844824232055 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-192236519516973588535939513690208830438181429495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P00AtanDown ^ 2)) * q11EdgeS003G017082P00AtanH4) = N3.frac (-192236519516973588535939513690208830438181429495) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-192236519516973588535939513690208830438181429495 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143343006459140573782413221843080557132870051748159 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082P00AtanDown ^ 2)) * q11EdgeS003G017082P00AtanH4)) = N3.frac (143343006459140573782413221843080557132870051748159) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143343006459140573782413221843080557132870051748159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143343006459140573782413221843080557132870051748159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082P00AtanDown ^ 2)) * q11EdgeS003G017082P00AtanH4)) = q11EdgeS003G017082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P00AtanDown ^ 2) 3 2 q11EdgeS003G017082P00AtanH4 q11EdgeS003G017082P00AtanH3 q11EdgeS003G017082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_16444ca8d1aff9e3 : q11EdgeS003G017082P00AtanH2 = N3.frac (1213960895437230264349449543154978413881610507943155205454749668131186508613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G017082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P00AtanH2_exact : hsum (-q11EdgeS003G017082P00AtanDown ^ 2) 2 4 = q11EdgeS003G017082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G017082P00AtanDown = N3.frac (-120830927297) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120830927297 : Int) * (-120830927297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14600112991452899726209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanDown) = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P00AtanDown ^ 2) = (q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanDown) := pow_two q11EdgeS003G017082P00AtanDown
  have hBridge8 : (q11EdgeS003G017082P00AtanDown ^ 2) = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P00AtanDown ^ 2)) = N3.frac (-14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P00AtanH2 = N3.frac (1213960895437230264349449543154978413881610507943155205454749668131186508613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_16444ca8d1aff9e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P00AtanH3 = N3.frac (143343006459140573782413221843080557132870051748159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9ca7a0d1cef09ab4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14600112991452899726209 : Int) * (143343006459140573782413221843080557132870051748159 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2092824090838015210355124971972823517367166518329746504704685872919799231 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P00AtanDown ^ 2)) * q11EdgeS003G017082P00AtanH3) = N3.frac (-2092824090838015210355124971972823517367166518329746504704685872919799231) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2092824090838015210355124971972823517367166518329746504704685872919799231 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213960895437230264349449543154978413881610507943155205454749668131186508613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082P00AtanDown ^ 2)) * q11EdgeS003G017082P00AtanH3)) = N3.frac (1213960895437230264349449543154978413881610507943155205454749668131186508613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213960895437230264349449543154978413881610507943155205454749668131186508613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213960895437230264349449543154978413881610507943155205454749668131186508613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082P00AtanDown ^ 2)) * q11EdgeS003G017082P00AtanH3)) = q11EdgeS003G017082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P00AtanDown ^ 2) 2 3 q11EdgeS003G017082P00AtanH3 q11EdgeS003G017082P00AtanH2 q11EdgeS003G017082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1223d0d4b29cf957 : q11EdgeS003G017082P00AtanH1 = N3.frac (2449341060248062244401491354123047522507691497155208693800156459930042659171959992602593068091407163) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G017082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P00AtanH1_exact : hsum (-q11EdgeS003G017082P00AtanDown ^ 2) 1 5 = q11EdgeS003G017082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G017082P00AtanDown = N3.frac (-120830927297) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120830927297 : Int) * (-120830927297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14600112991452899726209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanDown) = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P00AtanDown ^ 2) = (q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanDown) := pow_two q11EdgeS003G017082P00AtanDown
  have hBridge8 : (q11EdgeS003G017082P00AtanDown ^ 2) = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P00AtanDown ^ 2)) = N3.frac (-14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P00AtanH1 = N3.frac (2449341060248062244401491354123047522507691497155208693800156459930042659171959992602593068091407163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1223d0d4b29cf957
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P00AtanH2 = N3.frac (1213960895437230264349449543154978413881610507943155205454749668131186508613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_16444ca8d1aff9e3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14600112991452899726209 : Int) * (1213960895437230264349449543154978413881610507943155205454749668131186508613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-17723966240588900764758716502785169858432226166725255488676597104621124104679842673928142320338117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P00AtanDown ^ 2)) * q11EdgeS003G017082P00AtanH2) = N3.frac (-17723966240588900764758716502785169858432226166725255488676597104621124104679842673928142320338117) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-17723966240588900764758716502785169858432226166725255488676597104621124104679842673928142320338117 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2449341060248062244401491354123047522507691497155208693800156459930042659171959992602593068091407163 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082P00AtanDown ^ 2)) * q11EdgeS003G017082P00AtanH2)) = N3.frac (2449341060248062244401491354123047522507691497155208693800156459930042659171959992602593068091407163) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2449341060248062244401491354123047522507691497155208693800156459930042659171959992602593068091407163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2449341060248062244401491354123047522507691497155208693800156459930042659171959992602593068091407163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082P00AtanDown ^ 2)) * q11EdgeS003G017082P00AtanH2)) = q11EdgeS003G017082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P00AtanDown ^ 2) 1 4 q11EdgeS003G017082P00AtanH2 q11EdgeS003G017082P00AtanH1 q11EdgeS003G017082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f9af63d61e3c38c2 : q11EdgeS003G017082P00AtanH0 = N3.frac (8911735171336911510005118290887217831529202051741983040720408633605086476132530342001159095178650068563535696754261823112773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G017082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P00AtanH0_exact : hsum (-q11EdgeS003G017082P00AtanDown ^ 2) 0 6 = q11EdgeS003G017082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G017082P00AtanDown = N3.frac (-120830927297) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120830927297 : Int) * (-120830927297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14600112991452899726209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanDown) = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P00AtanDown ^ 2) = (q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanDown) := pow_two q11EdgeS003G017082P00AtanDown
  have hBridge8 : (q11EdgeS003G017082P00AtanDown ^ 2) = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P00AtanDown ^ 2)) = N3.frac (-14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P00AtanH0 = N3.frac (8911735171336911510005118290887217831529202051741983040720408633605086476132530342001159095178650068563535696754261823112773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f9af63d61e3c38c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P00AtanH1 = N3.frac (2449341060248062244401491354123047522507691497155208693800156459930042659171959992602593068091407163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1223d0d4b29cf957
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14600112991452899726209 : Int) * (2449341060248062244401491354123047522507691497155208693800156459930042659171959992602593068091407163 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-35760656234226753152641640103218313023228520411276431237826036808257534155824397390562053937027517361868794131308241435067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P00AtanDown ^ 2)) * q11EdgeS003G017082P00AtanH1) = N3.frac (-35760656234226753152641640103218313023228520411276431237826036808257534155824397390562053937027517361868794131308241435067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-35760656234226753152641640103218313023228520411276431237826036808257534155824397390562053937027517361868794131308241435067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8911735171336911510005118290887217831529202051741983040720408633605086476132530342001159095178650068563535696754261823112773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082P00AtanDown ^ 2)) * q11EdgeS003G017082P00AtanH1)) = N3.frac (8911735171336911510005118290887217831529202051741983040720408633605086476132530342001159095178650068563535696754261823112773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8911735171336911510005118290887217831529202051741983040720408633605086476132530342001159095178650068563535696754261823112773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8911735171336911510005118290887217831529202051741983040720408633605086476132530342001159095178650068563535696754261823112773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082P00AtanDown ^ 2)) * q11EdgeS003G017082P00AtanH1)) = q11EdgeS003G017082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P00AtanDown ^ 2) 0 5 q11EdgeS003G017082P00AtanH1 q11EdgeS003G017082P00AtanH0 q11EdgeS003G017082P00AtanH1_exact hBridge33
theorem q11EdgeS003G017082P00AtanP0_exact : (q11EdgeS003G017082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G017082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G017082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c1c4d1dd08ffb368 : q11EdgeS003G017082P00AtanP1 = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G017082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P00AtanP1_exact : (q11EdgeS003G017082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G017082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G017082P00AtanP1 = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c1c4d1dd08ffb368
  have hBridge2 : q11EdgeS003G017082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082P00AtanDown = N3.frac (-120830927297) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120830927297 : Int) * (-120830927297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14600112991452899726209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanDown) = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P00AtanDown ^ 2) = (q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanDown) := pow_two q11EdgeS003G017082P00AtanDown
  have hBridge10 : (q11EdgeS003G017082P00AtanDown ^ 2) = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14600112991452899726209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14600112991452899726209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P00AtanP0 * (q11EdgeS003G017082P00AtanDown ^ 2)) = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14600112991452899726209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14600112991452899726209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P00AtanP0 * (q11EdgeS003G017082P00AtanDown ^ 2)) = q11EdgeS003G017082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P00AtanDown ^ 2) 0 q11EdgeS003G017082P00AtanP0 q11EdgeS003G017082P00AtanP1 q11EdgeS003G017082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2f3c2b449c0a7323 : q11EdgeS003G017082P00AtanP2 = N3.frac (213163299363191740433693846324238187161511681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G017082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P00AtanP2_exact : (q11EdgeS003G017082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G017082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G017082P00AtanP2 = N3.frac (213163299363191740433693846324238187161511681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2f3c2b449c0a7323
  have hBridge2 : q11EdgeS003G017082P00AtanP1 = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c1c4d1dd08ffb368
  have hBridge3 : q11EdgeS003G017082P00AtanDown = N3.frac (-120830927297) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120830927297 : Int) * (-120830927297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14600112991452899726209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanDown) = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P00AtanDown ^ 2) = (q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanDown) := pow_two q11EdgeS003G017082P00AtanDown
  have hBridge10 : (q11EdgeS003G017082P00AtanDown ^ 2) = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14600112991452899726209 : Int) * (14600112991452899726209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (213163299363191740433693846324238187161511681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P00AtanP1 * (q11EdgeS003G017082P00AtanDown ^ 2)) = N3.frac (213163299363191740433693846324238187161511681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (213163299363191740433693846324238187161511681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (213163299363191740433693846324238187161511681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P00AtanP1 * (q11EdgeS003G017082P00AtanDown ^ 2)) = q11EdgeS003G017082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P00AtanDown ^ 2) 1 q11EdgeS003G017082P00AtanP1 q11EdgeS003G017082P00AtanP2 q11EdgeS003G017082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f4cbc9fe1d708254 : q11EdgeS003G017082P00AtanP3 = N3.frac (3112208256333499356649270143130057692473851704972299010187455347329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G017082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P00AtanP3_exact : (q11EdgeS003G017082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G017082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G017082P00AtanP3 = N3.frac (3112208256333499356649270143130057692473851704972299010187455347329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f4cbc9fe1d708254
  have hBridge2 : q11EdgeS003G017082P00AtanP2 = N3.frac (213163299363191740433693846324238187161511681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2f3c2b449c0a7323
  have hBridge3 : q11EdgeS003G017082P00AtanDown = N3.frac (-120830927297) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120830927297 : Int) * (-120830927297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14600112991452899726209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanDown) = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P00AtanDown ^ 2) = (q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanDown) := pow_two q11EdgeS003G017082P00AtanDown
  have hBridge10 : (q11EdgeS003G017082P00AtanDown ^ 2) = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (213163299363191740433693846324238187161511681 : Int) * (14600112991452899726209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3112208256333499356649270143130057692473851704972299010187455347329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P00AtanP2 * (q11EdgeS003G017082P00AtanDown ^ 2)) = N3.frac (3112208256333499356649270143130057692473851704972299010187455347329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3112208256333499356649270143130057692473851704972299010187455347329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3112208256333499356649270143130057692473851704972299010187455347329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P00AtanP2 * (q11EdgeS003G017082P00AtanDown ^ 2)) = q11EdgeS003G017082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P00AtanDown ^ 2) 2 q11EdgeS003G017082P00AtanP2 q11EdgeS003G017082P00AtanP3 q11EdgeS003G017082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_369bcdb7b42b2c73 : q11EdgeS003G017082P00AtanP4 = N3.frac (45438592195401700252703982396202916809930246576773343830847930227413730279610717099445761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G017082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P00AtanP4_exact : (q11EdgeS003G017082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G017082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G017082P00AtanP4 = N3.frac (45438592195401700252703982396202916809930246576773343830847930227413730279610717099445761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_369bcdb7b42b2c73
  have hBridge2 : q11EdgeS003G017082P00AtanP3 = N3.frac (3112208256333499356649270143130057692473851704972299010187455347329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f4cbc9fe1d708254
  have hBridge3 : q11EdgeS003G017082P00AtanDown = N3.frac (-120830927297) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120830927297 : Int) * (-120830927297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14600112991452899726209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanDown) = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P00AtanDown ^ 2) = (q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanDown) := pow_two q11EdgeS003G017082P00AtanDown
  have hBridge10 : (q11EdgeS003G017082P00AtanDown ^ 2) = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3112208256333499356649270143130057692473851704972299010187455347329 : Int) * (14600112991452899726209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (45438592195401700252703982396202916809930246576773343830847930227413730279610717099445761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P00AtanP3 * (q11EdgeS003G017082P00AtanDown ^ 2)) = N3.frac (45438592195401700252703982396202916809930246576773343830847930227413730279610717099445761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45438592195401700252703982396202916809930246576773343830847930227413730279610717099445761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (45438592195401700252703982396202916809930246576773343830847930227413730279610717099445761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P00AtanP3 * (q11EdgeS003G017082P00AtanDown ^ 2)) = q11EdgeS003G017082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P00AtanDown ^ 2) 3 q11EdgeS003G017082P00AtanP3 q11EdgeS003G017082P00AtanP4 q11EdgeS003G017082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0f74e99a2e6a00e7 : q11EdgeS003G017082P00AtanP5 = N3.frac (663408580225414700287611230533460234527919127633806388494281079578365234595424506696246960865422290782545650049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G017082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P00AtanP5_exact : (q11EdgeS003G017082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G017082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G017082P00AtanP5 = N3.frac (663408580225414700287611230533460234527919127633806388494281079578365234595424506696246960865422290782545650049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0f74e99a2e6a00e7
  have hBridge2 : q11EdgeS003G017082P00AtanP4 = N3.frac (45438592195401700252703982396202916809930246576773343830847930227413730279610717099445761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_369bcdb7b42b2c73
  have hBridge3 : q11EdgeS003G017082P00AtanDown = N3.frac (-120830927297) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120830927297 : Int) * (-120830927297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14600112991452899726209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanDown) = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P00AtanDown ^ 2) = (q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanDown) := pow_two q11EdgeS003G017082P00AtanDown
  have hBridge10 : (q11EdgeS003G017082P00AtanDown ^ 2) = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45438592195401700252703982396202916809930246576773343830847930227413730279610717099445761 : Int) * (14600112991452899726209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (663408580225414700287611230533460234527919127633806388494281079578365234595424506696246960865422290782545650049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P00AtanP4 * (q11EdgeS003G017082P00AtanDown ^ 2)) = N3.frac (663408580225414700287611230533460234527919127633806388494281079578365234595424506696246960865422290782545650049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (663408580225414700287611230533460234527919127633806388494281079578365234595424506696246960865422290782545650049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (663408580225414700287611230533460234527919127633806388494281079578365234595424506696246960865422290782545650049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P00AtanP4 * (q11EdgeS003G017082P00AtanDown ^ 2)) = q11EdgeS003G017082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P00AtanDown ^ 2) 4 q11EdgeS003G017082P00AtanP4 q11EdgeS003G017082P00AtanP5 q11EdgeS003G017082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f17757f5e7855188 : q11EdgeS003G017082P00AtanP6 = N3.frac (9685840230790400438380315892532811550176216528794807244705991158519170052862750525283713558242379726059022394521525195822236027434241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G017082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P00AtanP6_exact : (q11EdgeS003G017082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G017082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G017082P00AtanP6 = N3.frac (9685840230790400438380315892532811550176216528794807244705991158519170052862750525283713558242379726059022394521525195822236027434241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f17757f5e7855188
  have hBridge2 : q11EdgeS003G017082P00AtanP5 = N3.frac (663408580225414700287611230533460234527919127633806388494281079578365234595424506696246960865422290782545650049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0f74e99a2e6a00e7
  have hBridge3 : q11EdgeS003G017082P00AtanDown = N3.frac (-120830927297) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120830927297 : Int) * (-120830927297 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14600112991452899726209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanDown) = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P00AtanDown ^ 2) = (q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanDown) := pow_two q11EdgeS003G017082P00AtanDown
  have hBridge10 : (q11EdgeS003G017082P00AtanDown ^ 2) = N3.frac (14600112991452899726209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (663408580225414700287611230533460234527919127633806388494281079578365234595424506696246960865422290782545650049 : Int) * (14600112991452899726209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9685840230790400438380315892532811550176216528794807244705991158519170052862750525283713558242379726059022394521525195822236027434241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P00AtanP5 * (q11EdgeS003G017082P00AtanDown ^ 2)) = N3.frac (9685840230790400438380315892532811550176216528794807244705991158519170052862750525283713558242379726059022394521525195822236027434241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9685840230790400438380315892532811550176216528794807244705991158519170052862750525283713558242379726059022394521525195822236027434241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9685840230790400438380315892532811550176216528794807244705991158519170052862750525283713558242379726059022394521525195822236027434241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P00AtanP5 * (q11EdgeS003G017082P00AtanDown ^ 2)) = q11EdgeS003G017082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P00AtanDown ^ 2) 5 q11EdgeS003G017082P00AtanP5 q11EdgeS003G017082P00AtanP6 q11EdgeS003G017082P00AtanP5_exact hBridge19
def q11EdgeS003G017082P00AtanSeries : QI := ⟨((-16923235031235721975370411040440321031054161973815696464866439963958217761312772183479663786413476597058885875742255774504774367371236981042050875318915094018633 : Rat) / (45045 * 2 ^ 520)), ((-16923235031086992292958239811824563923113266373657238895621676046493538780421146905857378450172958174320339563854060298129217161976988531470878850066277973362103 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G017082P00AtanShifted : QI := ⟨((1998281986432896973071019584699172008173362920611361750610051669950520399700075066093309191977160253583797673533060364001702219248895356302078286912592210144142793817915003399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1998281986447080940920884166686203985116594057091033126525261023450851722661672402303683845691975950262570314801007627414607866311280696498826465890757298499881185417987223033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G017082P00AtanPositive : QI := ⟨((21163090992013415989052084461179194471812838756840893431362521303221765431523029250304922102007911401224106511196845466995621349148451398908277306087857645643603734314158789127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21163090992027599956975673983132567304023441958267364409183529977204101681205764016353241929152251380565237603119202906787957841554099710804330580726577437764385717676862729721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G017082P00AtanValue : QI := ⟨((789049968573 : Rat) / 549755813888), ((394524984287 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_e6d0986c7bcd8383 : q11EdgeS003G017082P00AtanSeries.lo = N3.frac (-16923235031235721975370411040440321031054161973815696464866439963958217761312772183479663786413476597058885875742255774504774367371236981042050875318915094018633) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b42b6e539293324a : q11EdgeS003G017082P00AtanSeries.hi = N3.frac (-16923235031086992292958239811824563923113266373657238895621676046493538780421146905857378450172958174320339563854060298129217161976988531470878850066277973362103) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P00AtanSeries_exact : atser q11EdgeS003G017082P00AtanRatio = q11EdgeS003G017082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G017082P00AtanRatio q11EdgeS003G017082P00AtanDown q11EdgeS003G017082P00AtanUp q11EdgeS003G017082P00AtanH0 q11EdgeS003G017082P00AtanP6 q11EdgeS003G017082P00AtanSeries
    q11EdgeS003G017082P00AtanDown_exact q11EdgeS003G017082P00AtanUp_exact q11EdgeS003G017082P00AtanH0_exact q11EdgeS003G017082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P00AtanDown = N3.frac (-120830927297) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G017082P00AtanUp = N3.frac (-1887983239) (17179869184) := rfl
  have hBridge6 : q11EdgeS003G017082P00AtanH0 = N3.frac (8911735171336911510005118290887217831529202051741983040720408633605086476132530342001159095178650068563535696754261823112773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f9af63d61e3c38c2
  have hBridge7 : q11EdgeS003G017082P00AtanP6 = N3.frac (9685840230790400438380315892532811550176216528794807244705991158519170052862750525283713558242379726059022394521525195822236027434241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f17757f5e7855188
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-120830927297 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120830927296 rfl
  have hBridge11 : q11EdgeS003G017082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-120830927297 : Int) * (8911735171336911510005118290887217831529202051741983040720408633605086476132530342001159095178650068563535696754261823112773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1076813224577928192957950936304078315428107007446458784995894686111267315006967699490988600119261769661204646999778449223442148595064581 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanH0) = N3.frac (-1076813224577928192957950936304078315428107007446458784995894686111267315006967699490988600119261769661204646999778449223442148595064581) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G017082P00AtanDown) = N3.frac (120830927297) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-120830927297) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (120830927297 : Int) * (9685840230790400438380315892532811550176216528794807244705991158519170052862750525283713558242379726059022394521525195822236027434241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1170349056736992576215448878046525817606344286929335061216198505815354638838238655440004953254158159783704511283325262037950289566880871719376577 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G017082P00AtanDown) * q11EdgeS003G017082P00AtanP6) = N3.frac (1170349056736992576215448878046525817606344286929335061216198505815354638838238655440004953254158159783704511283325262037950289566880871719376577) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1170349056736992576215448878046525817606344286929335061216198505815354638838238655440004953254158159783704511283325262037950289566880871719376577 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1170349056736992576215448878046525817606344286929335061216198505815354638838238655440004953254158159783704511283325262037950289566880871719376577 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G017082P00AtanDown) * q11EdgeS003G017082P00AtanP6) / (13 : Rat)) = N3.frac (1170349056736992576215448878046525817606344286929335061216198505815354638838238655440004953254158159783704511283325262037950289566880871719376577) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1076813224577928192957950936304078315428107007446458784995894686111267315006967699490988600119261769661204646999778449223442148595064581 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1170349056736992576215448878046525817606344286929335061216198505815354638838238655440004953254158159783704511283325262037950289566880871719376577 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-16923235031235721975370411040440321031054161973815696464866439963958217761312772183479663786413476597058885875742255774504774367371236981042050875318915094018633 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanH0) - (((-q11EdgeS003G017082P00AtanDown) * q11EdgeS003G017082P00AtanP6) / (13 : Rat))) = N3.frac (-16923235031235721975370411040440321031054161973815696464866439963958217761312772183479663786413476597058885875742255774504774367371236981042050875318915094018633) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1076813224577928192957950936304078315428107007446458784995894686111267315006967699490988600119261769661204646999778449223442148595064581 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1170349056736992576215448878046525817606344286929335061216198505815354638838238655440004953254158159783704511283325262037950289566880871719376577 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-16923235031227611456407223681887147970329299549899684498958019671983989505667471775832514792531277362732834559694954702241580923305313985535352390877899814340023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanH0) + (((-q11EdgeS003G017082P00AtanDown) * q11EdgeS003G017082P00AtanP6) / (13 : Rat))) = N3.frac (-16923235031227611456407223681887147970329299549899684498958019671983989505667471775832514792531277362732834559694954702241580923305313985535352390877899814340023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-1887983239 : Int) * 1099511627776 - (-120830927297 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G017082P00AtanUp - q11EdgeS003G017082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-16923235031227611456407223681887147970329299549899684498958019671983989505667471775832514792531277362732834559694954702241580923305313985535352390877899814340023 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-16923235031086992292958239811824563923113266373657238895621676046493538780421146905857378450172958174320339563854060298129217161976988531470878850066277973362103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanH0) + (((-q11EdgeS003G017082P00AtanDown) * q11EdgeS003G017082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G017082P00AtanUp - q11EdgeS003G017082P00AtanDown)) = N3.frac (-16923235031086992292958239811824563923113266373657238895621676046493538780421146905857378450172958174320339563854060298129217161976988531470878850066277973362103) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G017082P00AtanSeries.lo = N3.frac (-16923235031235721975370411040440321031054161973815696464866439963958217761312772183479663786413476597058885875742255774504774367371236981042050875318915094018633) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6d0986c7bcd8383
  have hBridge53 : q11EdgeS003G017082P00AtanSeries.hi = N3.frac (-16923235031086992292958239811824563923113266373657238895621676046493538780421146905857378450172958174320339563854060298129217161976988531470878850066277973362103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b42b6e539293324a
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-16923235031235721975370411040440321031054161973815696464866439963958217761312772183479663786413476597058885875742255774504774367371236981042050875318915094018633 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-16923235031235721975370411040440321031054161973815696464866439963958217761312772183479663786413476597058885875742255774504774367371236981042050875318915094018633 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanH0) - (((-q11EdgeS003G017082P00AtanDown) * q11EdgeS003G017082P00AtanP6) / (13 : Rat))) = q11EdgeS003G017082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-16923235031086992292958239811824563923113266373657238895621676046493538780421146905857378450172958174320339563854060298129217161976988531470878850066277973362103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-16923235031086992292958239811824563923113266373657238895621676046493538780421146905857378450172958174320339563854060298129217161976988531470878850066277973362103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G017082P00AtanDown * q11EdgeS003G017082P00AtanH0) + (((-q11EdgeS003G017082P00AtanDown) * q11EdgeS003G017082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G017082P00AtanUp - q11EdgeS003G017082P00AtanDown)) = q11EdgeS003G017082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f4b96f79c6efa325 : q11EdgeS003G017082P00AtanShifted.lo = N3.frac (1998281986432896973071019584699172008173362920611361750610051669950520399700075066093309191977160253583797673533060364001702219248895356302078286912592210144142793817915003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3083049f9891423c : q11EdgeS003G017082P00AtanShifted.hi = N3.frac (1998281986447080940920884166686203985116594057091033126525261023450851722661672402303683845691975950262570314801007627414607866311280696498826465890757298499881185417987223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P00AtanShifted_exact : atanS q11EdgeS003G017082P00AtanReduced = q11EdgeS003G017082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G017082P00AtanReduced q11EdgeS003G017082P00AtanRatio q11EdgeS003G017082P00AtanIndex q11EdgeS003G017082P00AtanSeries q11EdgeS003G017082P00AtanShifted
    q11EdgeS003G017082P00AtanIndex_exact q11EdgeS003G017082P00AtanRatio_exact q11EdgeS003G017082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G017082P00AtanSeries.lo = N3.frac (-16923235031235721975370411040440321031054161973815696464866439963958217761312772183479663786413476597058885875742255774504774367371236981042050875318915094018633) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6d0986c7bcd8383
  have hBridge9 : q11EdgeS003G017082P00AtanSeries.hi = N3.frac (-16923235031086992292958239811824563923113266373657238895621676046493538780421146905857378450172958174320339563854060298129217161976988531470878850066277973362103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b42b6e539293324a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-16923235031235721975370411040440321031054161973815696464866439963958217761312772183479663786413476597058885875742255774504774367371236981042050875318915094018633 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1998281986432896973071019584699172008173362920611361750610051669950520399700075066093309191977160253583797673533060364001702219248895356302078286912592210144142793817915003399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G017082P00AtanSeries.lo) = N3.frac (1998281986432896973071019584699172008173362920611361750610051669950520399700075066093309191977160253583797673533060364001702219248895356302078286912592210144142793817915003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-16923235031086992292958239811824563923113266373657238895621676046493538780421146905857378450172958174320339563854060298129217161976988531470878850066277973362103 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1998281986447080940920884166686203985116594057091033126525261023450851722661672402303683845691975950262570314801007627414607866311280696498826465890757298499881185417987223033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G017082P00AtanSeries.hi) = N3.frac (1998281986447080940920884166686203985116594057091033126525261023450851722661672402303683845691975950262570314801007627414607866311280696498826465890757298499881185417987223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G017082P00AtanShifted.lo = N3.frac (1998281986432896973071019584699172008173362920611361750610051669950520399700075066093309191977160253583797673533060364001702219248895356302078286912592210144142793817915003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4b96f79c6efa325
  have hBridge21 : q11EdgeS003G017082P00AtanShifted.hi = N3.frac (1998281986447080940920884166686203985116594057091033126525261023450851722661672402303683845691975950262570314801007627414607866311280696498826465890757298499881185417987223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3083049f9891423c
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1998281986432896973071019584699172008173362920611361750610051669950520399700075066093309191977160253583797673533060364001702219248895356302078286912592210144142793817915003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1998281986432896973071019584699172008173362920611361750610051669950520399700075066093309191977160253583797673533060364001702219248895356302078286912592210144142793817915003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G017082P00AtanSeries.lo) = q11EdgeS003G017082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1998281986447080940920884166686203985116594057091033126525261023450851722661672402303683845691975950262570314801007627414607866311280696498826465890757298499881185417987223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1998281986447080940920884166686203985116594057091033126525261023450851722661672402303683845691975950262570314801007627414607866311280696498826465890757298499881185417987223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G017082P00AtanSeries.hi) = q11EdgeS003G017082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G017082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6b7f0cf6b4e06d8c : q11EdgeS003G017082P00AtanPositive.lo = N3.frac (21163090992013415989052084461179194471812838756840893431362521303221765431523029250304922102007911401224106511196845466995621349148451398908277306087857645643603734314158789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_74f6c19ea295c3d8 : q11EdgeS003G017082P00AtanPositive.hi = N3.frac (21163090992027599956975673983132567304023441958267364409183529977204101681205764016353241929152251380565237603119202906787957841554099710804330580726577437764385717676862729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G017082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P00AtanPositive_exact : atanP q11EdgeS003G017082P00AtanMagnitude = q11EdgeS003G017082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G017082P00AtanMagnitude q11EdgeS003G017082P00AtanReduced q11EdgeS003G017082P00AtanShifted q11EdgeS003G017082P00AtanPositive
    q11EdgeS003G017082P00AtanReduced_exact q11EdgeS003G017082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P00AtanMagnitude = N3.frac (3583069674140511018453) (488582457650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (488582457650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 488582457649999999999 rfl
  have hInt7 : (1 : Int) * 488582457650000000000 < (3583069674140511018453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3094487216490511018452 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G017082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G017082P00AtanShifted.lo = N3.frac (1998281986432896973071019584699172008173362920611361750610051669950520399700075066093309191977160253583797673533060364001702219248895356302078286912592210144142793817915003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4b96f79c6efa325
  have hBridge24 : q11EdgeS003G017082P00AtanShifted.hi = N3.frac (1998281986447080940920884166686203985116594057091033126525261023450851722661672402303683845691975950262570314801007627414607866311280696498826465890757298499881185417987223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3083049f9891423c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1998281986447080940920884166686203985116594057091033126525261023450851722661672402303683845691975950262570314801007627414607866311280696498826465890757298499881185417987223033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21163090992013415989052084461179194471812838756840893431362521303221765431523029250304922102007911401224106511196845466995621349148451398908277306087857645643603734314158789127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082P00AtanShifted.hi) = N3.frac (21163090992013415989052084461179194471812838756840893431362521303221765431523029250304922102007911401224106511196845466995621349148451398908277306087857645643603734314158789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1998281986432896973071019584699172008173362920611361750610051669950520399700075066093309191977160253583797673533060364001702219248895356302078286912592210144142793817915003399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21163090992027599956975673983132567304023441958267364409183529977204101681205764016353241929152251380565237603119202906787957841554099710804330580726577437764385717676862729721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082P00AtanShifted.lo) = N3.frac (21163090992027599956975673983132567304023441958267364409183529977204101681205764016353241929152251380565237603119202906787957841554099710804330580726577437764385717676862729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G017082P00AtanPositive.lo = N3.frac (21163090992013415989052084461179194471812838756840893431362521303221765431523029250304922102007911401224106511196845466995621349148451398908277306087857645643603734314158789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b7f0cf6b4e06d8c
  have hBridge46 : q11EdgeS003G017082P00AtanPositive.hi = N3.frac (21163090992027599956975673983132567304023441958267364409183529977204101681205764016353241929152251380565237603119202906787957841554099710804330580726577437764385717676862729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74f6c19ea295c3d8
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21163090992013415989052084461179194471812838756840893431362521303221765431523029250304922102007911401224106511196845466995621349148451398908277306087857645643603734314158789127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21163090992013415989052084461179194471812838756840893431362521303221765431523029250304922102007911401224106511196845466995621349148451398908277306087857645643603734314158789127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082P00AtanShifted.hi) = q11EdgeS003G017082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21163090992027599956975673983132567304023441958267364409183529977204101681205764016353241929152251380565237603119202906787957841554099710804330580726577437764385717676862729721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21163090992027599956975673983132567304023441958267364409183529977204101681205764016353241929152251380565237603119202906787957841554099710804330580726577437764385717676862729721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082P00AtanShifted.lo) = q11EdgeS003G017082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G017082P00AtanValue_exact : atanI q11EdgeS003G017082P00AtanArgument = q11EdgeS003G017082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G017082P00AtanArgument q11EdgeS003G017082P00AtanMagnitude q11EdgeS003G017082P00AtanPositive q11EdgeS003G017082P00AtanValue
    q11EdgeS003G017082P00AtanMagnitude_exact q11EdgeS003G017082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P00AtanArgument = N3.frac (3583069674140511018453) (488582457650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (488582457650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 488582457649999999999 rfl
  have hInt7 : (0 : Int) * 488582457650000000000 ≤ (3583069674140511018453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3583069674140511018453 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G017082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082P00AtanPositive.lo = N3.frac (21163090992013415989052084461179194471812838756840893431362521303221765431523029250304922102007911401224106511196845466995621349148451398908277306087857645643603734314158789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b7f0cf6b4e06d8c
  have hBridge10 : q11EdgeS003G017082P00AtanPositive.hi = N3.frac (21163090992027599956975673983132567304023441958267364409183529977204101681205764016353241929152251380565237603119202906787957841554099710804330580726577437764385717676862729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74f6c19ea295c3d8
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1578099937146 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21163090992013415989052084461179194471812838756840893431362521303221765431523029250304922102007911401224106511196845466995621349148451398908277306087857645643603734314158789127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5248219142534637728835673847448998041253935621689148286987551741065007803504141154269800373388212405855442728172859106971956461275947624820114725803581046472957197164899991552 rfl
  have hInt13 : (21163090992013415989052084461179194471812838756840893431362521303221765431523029250304922102007911401224106511196845466995621349148451398908277306087857645643603734314158789127 : Int) * 1099511627776 < ((1578099937146 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9496768850733533324638739141910922339905928474711837057239934226524026882400715378201889757493822870030726340479735232889062670834993128188603626722763145527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G017082P00AtanPositive.lo) = N3.frac (1578099937146) 1099511627776 := root129_rdn_cert (1578099937146 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1578099937148 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21163090992027599956975673983132567304023441958267364409183529977204101681205764016353241929152251380565237603119202906787957841554099710804330580726577437764385717676862729721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6098668809254952747171910775384728107349981524487803643293895933510839298653956835126310633027435998524787292896076942371574838581087779845373324746574579613317128443444330495 rfl
  have hInt17 : (21163090992027599956975673983132567304023441958267364409183529977204101681205764016353241929152251380565237603119202906787957841554099710804330580726577437764385717676862729721 : Int) * 1099511627776 ≤ (1578099937148 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8646319184013218306302502213975192273809882571913181700933590034078195387250899697345379497854599277361381775756517397489444293529852973163345027779769612386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G017082P00AtanPositive.hi) = N3.frac (1578099937148) 1099511627776 := root129_rup_cert (1578099937148 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G017082P00AtanValue.lo = N3.frac (789049968573) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G017082P00AtanValue.hi = N3.frac (394524984287) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1578099937146 : Int) * 549755813888 = (789049968573 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G017082P00AtanPositive.lo) = q11EdgeS003G017082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1578099937148 : Int) * 274877906944 = (394524984287 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G017082P00AtanPositive.hi) = q11EdgeS003G017082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G017082P00 : EV := ⟨⟨((-834637871 : Rat) / 8589934592), ((-26708411871 : Rat) / 274877906944)⟩, ⟨((833816017879 : Rat) / 1099511627776), ((104227002235 : Rat) / 137438953472)⟩, ⟨((789049968573 : Rat) / 549755813888), ((394524984287 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G017082P00AtU_exact : edge q11EdgeS003G017082P00U q11EdgeS003G017082Y = q11EdgeS003G017082P00 := by
  refine q11Edge082_exact q11EdgeS003G017082P00U q11EdgeS003G017082Y q11EdgeS003G017082P00LogArgument q11EdgeS003G017082P00AtanArgument q11EdgeS003G017082P00LogValue q11EdgeS003G017082P00AtanValue q11EdgeS003G017082P00
    q11EdgeS003G017082P00LogArgument_exact q11EdgeS003G017082P00AtanArgument_exact q11EdgeS003G017082P00LogValue_exact q11EdgeS003G017082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P00U = N3.frac (10749209022421533055359) (5081936475708313205000) := rfl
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
  have hInt18 : (0 : Int) * 5081936475708313205000 ≤ (10749209022421533055359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10749209022421533055359 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G017082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1016387295141662641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016387295141662640 rfl
  have hInt22 : (0 : Int) * 1016387295141662641 ≤ (293149474590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293149474590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G017082P00LogValue.lo = N3.frac (833816017879) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G017082P00LogValue.hi = N3.frac (104227002235) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (833816017879 : Int) * (1099511627776 : Int) = (833816017879 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P00LogValue.lo) = N3.frac (833816017879) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (104227002235 : Int) * (137438953472 : Int) = (104227002235 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P00LogValue.hi) = N3.frac (104227002235) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G017082P00AtanValue.lo = N3.frac (789049968573) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G017082P00AtanValue.hi = N3.frac (394524984287) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((833816017879 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-265695609897 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P00LogValue.lo) - (1 : Rat)) = N3.frac (-265695609897) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10749209022421533055359 : Int) * (-265695609897 : Int) * (5587648246660276134604785582080000 : Int) = (-2856017647122624372969355369288023 : Int) * 5081936475708313205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P00LogValue.lo) - (1 : Rat))) = N3.frac (-2856017647122624372969355369288023) (5587648246660276134604785582080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4365350192703340730159988736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (293149474590000000 : Int) * (789049968573 : Int) * (4365350192703340730159988736 : Int) = (1807106122753366891094296875 : Int) * 1016387295141662641 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G017082Y * q11EdgeS003G017082P00AtanValue.lo) = N3.frac (1807106122753366891094296875) (4365350192703340730159988736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4365350192703340730159988736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2856017647122624372969355369288023 : Int) * 4365350192703340730159988736 + (1807106122753366891094296875 : Int) * 5587648246660276134604785582080000) * (5587648246660276134604785582080000 : Int) = (-542921809998314752368655369288023 : Int) * 5587648246660276134604785582080000 * 4365350192703340730159988736 := rfl
  have hBridge57 : ((q11EdgeS003G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P00AtanValue.lo)) = N3.frac (-542921809998314752368655369288023) (5587648246660276134604785582080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((104227002235 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-33211951237 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P00LogValue.hi) - (1 : Rat)) = N3.frac (-33211951237) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (698456030832534516825598197760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10749209022421533055359 : Int) * (-33211951237 : Int) * (698456030832534516825598197760000 : Int) = (-357002205888984395493366729529083 : Int) * 5081936475708313205000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS003G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P00LogValue.hi) - (1 : Rat))) = N3.frac (-357002205888984395493366729529083) (698456030832534516825598197760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2182675096351670365079994368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (293149474590000000 : Int) * (394524984287 : Int) * (2182675096351670365079994368 : Int) = (903553061377828560682265625 : Int) * 1016387295141662641 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G017082Y * q11EdgeS003G017082P00AtanValue.hi) = N3.frac (903553061377828560682265625) (2182675096351670365079994368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (698456030832534516825598197760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2182675096351670365079994368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (698456030832534516825598197760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-357002205888984395493366729529083 : Int) * 2182675096351670365079994368 + (903553061377828560682265625 : Int) * 698456030832534516825598197760000) * (698456030832534516825598197760000 : Int) = (-67865226248079256075041729529083 : Int) * 698456030832534516825598197760000 * 2182675096351670365079994368 := rfl
  have hBridge77 : ((q11EdgeS003G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P00AtanValue.hi)) = N3.frac (-67865226248079256075041729529083) (698456030832534516825598197760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5587648246660276134604785582080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-106833647488 : Int) * 5587648246660276134604785582080000 ≤ (-542921809998314752368655369288023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4305968663452284347523042904113152 rfl
  have hInt80 : (-542921809998314752368655369288023 : Int) * 1099511627776 < ((-106833647488 : Int)+1) * 5587648246660276134604785582080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1281679583207991787081742677966847 rfl
  have hBridge81 : (rdn ((q11EdgeS003G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P00AtanValue.lo))) = N3.frac (-106833647488) 1099511627776 := root129_rdn_cert (-106833647488 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (698456030832534516825598197760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-106833647484 : Int)-1) * 698456030832534516825598197760000 < (-67865226248079256075041729529083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 323139599112490242094781370990591 rfl
  have hInt84 : (-67865226248079256075041729529083 : Int) * 1099511627776 ≤ (-106833647484 : Int) * 698456030832534516825598197760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 375316431720044274730816826769408 rfl
  have hBridge85 : (rup ((q11EdgeS003G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P00AtanValue.hi))) = N3.frac (-106833647484) 1099511627776 := root129_rup_cert (-106833647484 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G017082P00.g.lo = N3.frac (-834637871) (8589934592) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-106833647488 : Int) * 8589934592 = (-834637871 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P00AtanValue.lo))) = q11EdgeS003G017082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G017082P00.g.hi = N3.frac (-26708411871) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-106833647484 : Int) * 274877906944 = (-26708411871 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P00AtanValue.hi))) = q11EdgeS003G017082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G017082P00.l.lo = N3.frac (833816017879) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (833816017879 : Int) * 1099511627776 = (833816017879 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P00LogValue.lo) = q11EdgeS003G017082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G017082P00.l.hi = N3.frac (104227002235) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (104227002235 : Int) * 137438953472 = (104227002235 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P00LogValue.hi) = q11EdgeS003G017082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G017082P00.a.lo = N3.frac (789049968573) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (789049968573 : Int) * 549755813888 = (789049968573 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G017082P00AtanValue.lo = q11EdgeS003G017082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G017082P00.a.hi = N3.frac (394524984287) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (394524984287 : Int) * 274877906944 = (394524984287 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G017082P00AtanValue.hi = q11EdgeS003G017082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G017082P00_exact : edge (q11EdgeS003G017082X - pinnedEdge 0) q11EdgeS003G017082Y = q11EdgeS003G017082P00 := by
  rw [q11EdgeS003G017082P00U_exact]
  exact q11EdgeS003G017082P00AtU_exact

end Li2Lean.P0.Q11Data
end
