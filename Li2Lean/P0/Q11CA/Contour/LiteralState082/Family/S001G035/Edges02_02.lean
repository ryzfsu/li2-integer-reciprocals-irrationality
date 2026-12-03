/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G035.Coordinates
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
def q11EdgeS001G035082P02U : Rat := ((9521073970683995143829 : Rat) / 5016804105376814605000)
def q11EdgeS001G035082P02LogArgument : Rat := ((91091461600269064969903745419041654396781241 : Rat) / 25168323431725661139517896296541306025000000)
def q11EdgeS001G035082P02AtanArgument : Rat := ((9521073970683995143829 : Rat) / 663786144050000000000)
theorem q11EdgeS001G035082P02U_exact : q11EdgeS001G035082X - pinnedEdge 2 = q11EdgeS001G035082P02U := by
  have hBridge1 : q11EdgeS001G035082X = N3.frac (12029476023372402446329) (5016804105376814605000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029476023372402446329 : Int) * 32 - (16 : Int) * 5016804105376814605000) * (5016804105376814605000 : Int) = (9521073970683995143829 : Int) * 5016804105376814605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G035082X - pinnedEdge 2) = N3.frac (9521073970683995143829) (5016804105376814605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G035082P02U = N3.frac (9521073970683995143829) (5016804105376814605000) := rfl
  have hInt9 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9521073970683995143829 : Int) * 5016804105376814605000 = (9521073970683995143829 : Int) * 5016804105376814605000 := rfl
  have hBridge12 : (q11EdgeS001G035082X - pinnedEdge 2) = q11EdgeS001G035082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G035082P02LogArgument_exact : q11EdgeS001G035082P02U ^ 2 + q11EdgeS001G035082Y ^ 2 = q11EdgeS001G035082P02LogArgument := by
  have hBridge1 : q11EdgeS001G035082P02U = N3.frac (9521073970683995143829) (5016804105376814605000) := rfl
  have hInt2 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9521073970683995143829 : Int) * (9521073970683995143829 : Int) * (25168323431725661139517896296541306025000000 : Int) = (90650849555236297619501245419041654396781241 : Int) * 5016804105376814605000 * 5016804105376814605000 := rfl
  have hBridge6 : (q11EdgeS001G035082P02U * q11EdgeS001G035082P02U) = N3.frac (90650849555236297619501245419041654396781241) (25168323431725661139517896296541306025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P02U ^ 2) = (q11EdgeS001G035082P02U * q11EdgeS001G035082P02U) := pow_two q11EdgeS001G035082P02U
  have hBridge8 : (q11EdgeS001G035082P02U ^ 2) = N3.frac (90650849555236297619501245419041654396781241) (25168323431725661139517896296541306025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
  have hInt10 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006732937269026445580715851861652241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132757228810000000 : Int) * (132757228810000000 : Int) * (1006732937269026445580715851861652241 : Int) = (17624481801310694016100000000000000 : Int) * 1003360821075362921 * 1003360821075362921 := rfl
  have hBridge14 : (q11EdgeS001G035082Y * q11EdgeS001G035082Y) = N3.frac (17624481801310694016100000000000000) (1006732937269026445580715851861652241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G035082Y ^ 2) = (q11EdgeS001G035082Y * q11EdgeS001G035082Y) := pow_two q11EdgeS001G035082Y
  have hBridge16 : (q11EdgeS001G035082Y ^ 2) = N3.frac (17624481801310694016100000000000000) (1006732937269026445580715851861652241) := hBridge15.trans hBridge14
  have hInt17 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006732937269026445580715851861652241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((90650849555236297619501245419041654396781241 : Int) * 1006732937269026445580715851861652241 + (17624481801310694016100000000000000 : Int) * 25168323431725661139517896296541306025000000) * (25168323431725661139517896296541306025000000 : Int) = (91091461600269064969903745419041654396781241 : Int) * 25168323431725661139517896296541306025000000 * 1006732937269026445580715851861652241 := rfl
  have hBridge21 : ((q11EdgeS001G035082P02U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = N3.frac (91091461600269064969903745419041654396781241) (25168323431725661139517896296541306025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G035082P02LogArgument = N3.frac (91091461600269064969903745419041654396781241) (25168323431725661139517896296541306025000000) := rfl
  have hInt23 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91091461600269064969903745419041654396781241 : Int) * 25168323431725661139517896296541306025000000 = (91091461600269064969903745419041654396781241 : Int) * 25168323431725661139517896296541306025000000 := rfl
  have hBridge26 : ((q11EdgeS001G035082P02U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = q11EdgeS001G035082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G035082P02AtanArgument_exact : q11EdgeS001G035082P02U / q11EdgeS001G035082Y = q11EdgeS001G035082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G035082P02U = N3.frac (9521073970683995143829) (5016804105376814605000) := rfl
  have hBridge2 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (132757228810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9521073970683995143829 : Int) * 1003360821075362921 * (663786144050000000000 : Int) = (9521073970683995143829 : Int) * 5016804105376814605000 * (132757228810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G035082P02U / q11EdgeS001G035082Y) = N3.frac (9521073970683995143829) (663786144050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G035082P02AtanArgument = N3.frac (9521073970683995143829) (663786144050000000000) := rfl
  have hInt10 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9521073970683995143829 : Int) * 663786144050000000000 = (9521073970683995143829 : Int) * 663786144050000000000 := rfl
  have hBridge13 : (q11EdgeS001G035082P02U / q11EdgeS001G035082Y) = q11EdgeS001G035082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G035082P02LogK : Int := 2
def q11EdgeS001G035082P02LogDown : Rat := ((497431431479 : Rat) / 549755813888)
def q11EdgeS001G035082P02LogUp : Rat := ((994862862959 : Rat) / 1099511627776)
def q11EdgeS001G035082P02LogY : Rat := ((-52324382409 : Rat) / 1047187245367)
theorem q11EdgeS001G035082P02LogK_exact : logRed q11EdgeS001G035082P02LogArgument = q11EdgeS001G035082P02LogK := by
  have hBridge1 : q11EdgeS001G035082P02LogArgument = N3.frac (91091461600269064969903745419041654396781241) (25168323431725661139517896296541306025000000) := rfl
  have hInt2 : (25168323431725661139517896296541306025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1013453522449477326927038506796702220892361 : Int) * 91091461600269064969903745419041654396781241 + (-3667982210825168672973373119042050272458045 : Int) * 25168323431725661139517896296541306025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G035082P02LogArgument.num = (91091461600269064969903745419041654396781241 : Int) ∧ q11EdgeS001G035082P02LogArgument.den = (25168323431725661139517896296541306025000000 : Nat) := N3.canonical hInt2 (1013453522449477326927038506796702220892361) (-3667982210825168672973373119042050272458045) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91091461600269064969903745419041654396781241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91091461600269064969903745419041654396781241 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91091461600269064969903745419041654396781241 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25168323431725661139517896296541306025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25168323431725661139517896296541306025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25168323431725661139517896296541306025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100673293726902644558071585186165224100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91091461600269064969903745419041654396781241 : Int) * 1 * (100673293726902644558071585186165224100000000 : Int) = (91091461600269064969903745419041654396781241 : Int) * 25168323431725661139517896296541306025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G035082P02LogArgument / pow2z (2 : Int)) = N3.frac (91091461600269064969903745419041654396781241) (100673293726902644558071585186165224100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100673293726902644558071585186165224100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100673293726902644558071585186165224099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (91091461600269064969903745419041654396781241 : Int) * 3 ≤ (4 : Int) * 100673293726902644558071585186165224100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129418790106803383322575104487535933209656277 rfl
  have hBridge42 : (q11EdgeS001G035082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100673293726902644558071585186165224100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100673293726902644558071585186165224099999999 rfl
  have hInt45 : (2 : Int) * 100673293726902644558071585186165224100000000 ≤ (91091461600269064969903745419041654396781241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71927797347001905793568065884794514990343723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G035082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G035082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G035082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91091461600269064969903745419041654396781241 : Int) - (Nat.log2 25168323431725661139517896296541306025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G035082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G035082P02LogDown_exact : rdn (q11EdgeS001G035082P02LogArgument / pow2z q11EdgeS001G035082P02LogK) = q11EdgeS001G035082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G035082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G035082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G035082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P02LogArgument = N3.frac (91091461600269064969903745419041654396781241) (25168323431725661139517896296541306025000000) := rfl
  have hInt10 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100673293726902644558071585186165224100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91091461600269064969903745419041654396781241 : Int) * 1 * (100673293726902644558071585186165224100000000 : Int) = (91091461600269064969903745419041654396781241 : Int) * 25168323431725661139517896296541306025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P02LogArgument / pow2z q11EdgeS001G035082P02LogK) = N3.frac (91091461600269064969903745419041654396781241) (100673293726902644558071585186165224100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100673293726902644558071585186165224100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (994862862958 : Int) * 100673293726902644558071585186165224100000000 ≤ (91091461600269064969903745419041654396781241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48810713851811649911876390409310779091350016 rfl
  have hInt18 : (91091461600269064969903745419041654396781241 : Int) * 1099511627776 < ((994862862958 : Int)+1) * 100673293726902644558071585186165224100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51862579875090994646195194776854445008649983 rfl
  have hBridge19 : (rdn (q11EdgeS001G035082P02LogArgument / pow2z q11EdgeS001G035082P02LogK)) = N3.frac (994862862958) 1099511627776 := root129_rdn_cert (994862862958 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G035082P02LogDown = N3.frac (497431431479) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (994862862958 : Int) * 549755813888 = (497431431479 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G035082P02LogArgument / pow2z q11EdgeS001G035082P02LogK)) = q11EdgeS001G035082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G035082P02LogUp_exact : rup (q11EdgeS001G035082P02LogArgument / pow2z q11EdgeS001G035082P02LogK) = q11EdgeS001G035082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G035082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G035082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G035082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P02LogArgument = N3.frac (91091461600269064969903745419041654396781241) (25168323431725661139517896296541306025000000) := rfl
  have hInt10 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100673293726902644558071585186165224100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91091461600269064969903745419041654396781241 : Int) * 1 * (100673293726902644558071585186165224100000000 : Int) = (91091461600269064969903745419041654396781241 : Int) * 25168323431725661139517896296541306025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P02LogArgument / pow2z q11EdgeS001G035082P02LogK) = N3.frac (91091461600269064969903745419041654396781241) (100673293726902644558071585186165224100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100673293726902644558071585186165224100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((994862862959 : Int)-1) * 100673293726902644558071585186165224100000000 < (91091461600269064969903745419041654396781241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48810713851811649911876390409310779091350015 rfl
  have hInt18 : (91091461600269064969903745419041654396781241 : Int) * 1099511627776 ≤ (994862862959 : Int) * 100673293726902644558071585186165224100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51862579875090994646195194776854445008649984 rfl
  have hBridge19 : (rup (q11EdgeS001G035082P02LogArgument / pow2z q11EdgeS001G035082P02LogK)) = N3.frac (994862862959) 1099511627776 := root129_rup_cert (994862862959 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G035082P02LogUp = N3.frac (994862862959) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (994862862959 : Int) * 1099511627776 = (994862862959 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G035082P02LogArgument / pow2z q11EdgeS001G035082P02LogK)) = q11EdgeS001G035082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G035082P02LogY_exact : logCoordinate q11EdgeS001G035082P02LogDown = q11EdgeS001G035082P02LogY := by
  have hBridge1 : q11EdgeS001G035082P02LogDown = N3.frac (497431431479) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((497431431479 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-52324382409 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G035082P02LogDown - (1 : Rat)) = N3.frac (-52324382409) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((497431431479 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1047187245367 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G035082P02LogDown + (1 : Rat)) = N3.frac (1047187245367) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-52324382409 : Int) * 549755813888 * (1047187245367 : Int) = (-52324382409 : Int) * 549755813888 * (1047187245367 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G035082P02LogDown - (1 : Rat)) / (q11EdgeS001G035082P02LogDown + (1 : Rat))) = N3.frac (-52324382409) (1047187245367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G035082P02LogDown = ((q11EdgeS001G035082P02LogDown - (1 : Rat)) / (q11EdgeS001G035082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G035082P02LogDown = N3.frac (-52324382409) (1047187245367) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G035082P02LogY = N3.frac (-52324382409) (1047187245367) := rfl
  have hInt23 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-52324382409 : Int) * 1047187245367 = (-52324382409 : Int) * 1047187245367 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G035082P02LogDown = q11EdgeS001G035082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G035082P02LogH0 : Rat := ((611034861611869582550684361667734371539178635704522725249621279159631334675742584402976065096734329612199946670028038612428 : Rat) / 610526007025038620843527740175850080567723045413197001322751299054058611413052117602923053301281355306659870493013078942865)
def q11EdgeS001G035082P02LogH1 : Rat := ((557579407850529276396873116514810058848127679723910711230552746499710272171772841555678552980198369 : Rat) / 1670231751740735663997167957940149491136752349315125100243811120889645896926446923068483304712076355)
def q11EdgeS001G035082P02LogH2 : Rat := ((101721344823761544921435576639931577248413555634683763059586663738610273888 : Rat) / 507699566971475754771676620207057985284208858121890919590404026607912686065)
def q11EdgeS001G035082P02LogH3 : Rat := ((13253613327580169065384325084368705215606864432535 : Rat) / 92595120420043966133142484718591091633801086737517)
def q11EdgeS001G035082P02LogH4 : Rat := ((12087252964402929510401108 : Rat) / 108563511559073220833504211)
def q11EdgeS001G035082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082P02LogP1 : Rat := ((2737840994483268643281 : Rat) / 1096601126859325462964689)
def q11EdgeS001G035082P02LogP2 : Rat := ((7495773311073133441612517504206658426444961 : Rat) / 1202534031429142417313538762579105086153260866721)
def q11EdgeS001G035082P02LogP3 : Rat := ((20522235456409611066863298259057108450841363938525876634488957041 : Rat) / 1318700173951885077329030182355994766971971060056859531403646822358214769)
def q11EdgeS001G035082P02LogP4 : Rat := ((56186617530996286120566719523387292429764698053106426613217579915415395355980762291521 : Rat) / 1446088096745225683114431132415713845140045324082359394150485818952074369633287379280072125291841)
def q11EdgeS001G035082P02LogP5 : Rat := ((153830024817713928227393816380965840287783887865875151436713037410766973532102346928320623433633518279920401 : Rat) / 1585781836428671742450721403054156053422657260813498704734418958581970419254680824942657281302029494303012650631202802449)
def q11EdgeS001G035082P02LogP6 : Rat := ((421162148128315797455271713700346617754469680680175613376463873370004164641128732824467720111924370161758607038022438975943475681 : Rat) / 1738970148780731962205906159231837463628846947338590736547769441495955535909927559534571617444673171633531824645957848725110868328946056729723361)
theorem q11EdgeS001G035082P02LogH6_exact : hsum (q11EdgeS001G035082P02LogY ^ 2) 6 0 = q11EdgeS001G035082P02LogH6 := by
  have hBridge1 : q11EdgeS001G035082P02LogY = N3.frac (-52324382409) (1047187245367) := rfl
  have hInt2 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52324382409 : Int) * (-52324382409 : Int) * (1096601126859325462964689 : Int) = (2737840994483268643281 : Int) * 1047187245367 * 1047187245367 := rfl
  have hBridge6 : (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogY) = N3.frac (2737840994483268643281) (1096601126859325462964689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P02LogY ^ 2) = (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogY) := pow_two q11EdgeS001G035082P02LogY
  have hBridge8 : (q11EdgeS001G035082P02LogY ^ 2) = N3.frac (2737840994483268643281) (1096601126859325462964689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G035082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G035082P02LogH5_exact : hsum (q11EdgeS001G035082P02LogY ^ 2) 5 1 = q11EdgeS001G035082P02LogH5 := by
  have hBridge1 : q11EdgeS001G035082P02LogY = N3.frac (-52324382409) (1047187245367) := rfl
  have hInt2 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52324382409 : Int) * (-52324382409 : Int) * (1096601126859325462964689 : Int) = (2737840994483268643281 : Int) * 1047187245367 * 1047187245367 := rfl
  have hBridge6 : (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogY) = N3.frac (2737840994483268643281) (1096601126859325462964689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P02LogY ^ 2) = (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogY) := pow_two q11EdgeS001G035082P02LogY
  have hBridge8 : (q11EdgeS001G035082P02LogY ^ 2) = N3.frac (2737840994483268643281) (1096601126859325462964689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2737840994483268643281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1096601126859325462964689 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G035082P02LogY ^ 2) * q11EdgeS001G035082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082P02LogY ^ 2) * q11EdgeS001G035082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082P02LogY ^ 2) * q11EdgeS001G035082P02LogH6)) = q11EdgeS001G035082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P02LogY ^ 2) 5 0 q11EdgeS001G035082P02LogH6 q11EdgeS001G035082P02LogH5 q11EdgeS001G035082P02LogH6_exact hBridge32
theorem q11EdgeS001G035082P02LogH4_exact : hsum (q11EdgeS001G035082P02LogY ^ 2) 4 2 = q11EdgeS001G035082P02LogH4 := by
  have hBridge1 : q11EdgeS001G035082P02LogY = N3.frac (-52324382409) (1047187245367) := rfl
  have hInt2 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52324382409 : Int) * (-52324382409 : Int) * (1096601126859325462964689 : Int) = (2737840994483268643281 : Int) * 1047187245367 * 1047187245367 := rfl
  have hBridge6 : (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogY) = N3.frac (2737840994483268643281) (1096601126859325462964689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P02LogY ^ 2) = (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogY) := pow_two q11EdgeS001G035082P02LogY
  have hBridge8 : (q11EdgeS001G035082P02LogY ^ 2) = N3.frac (2737840994483268643281) (1096601126859325462964689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P02LogH4 = N3.frac (12087252964402929510401108) (108563511559073220833504211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12062612395452580092611579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2737840994483268643281 : Int) * (1 : Int) * (12062612395452580092611579 : Int) = (2737840994483268643281 : Int) * 1096601126859325462964689 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G035082P02LogY ^ 2) * q11EdgeS001G035082P02LogH5) = N3.frac (2737840994483268643281) (12062612395452580092611579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12062612395452580092611579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108563511559073220833504211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12062612395452580092611579 + (2737840994483268643281 : Int) * 9) * (108563511559073220833504211 : Int) = (12087252964402929510401108 : Int) * 9 * 12062612395452580092611579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082P02LogY ^ 2) * q11EdgeS001G035082P02LogH5)) = N3.frac (12087252964402929510401108) (108563511559073220833504211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108563511559073220833504211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108563511559073220833504211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12087252964402929510401108 : Int) * 108563511559073220833504211 = (12087252964402929510401108 : Int) * 108563511559073220833504211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082P02LogY ^ 2) * q11EdgeS001G035082P02LogH5)) = q11EdgeS001G035082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P02LogY ^ 2) 4 1 q11EdgeS001G035082P02LogH5 q11EdgeS001G035082P02LogH4 q11EdgeS001G035082P02LogH5_exact hBridge32
theorem q11EdgeS001G035082P02LogH3_exact : hsum (q11EdgeS001G035082P02LogY ^ 2) 3 3 = q11EdgeS001G035082P02LogH3 := by
  have hBridge1 : q11EdgeS001G035082P02LogY = N3.frac (-52324382409) (1047187245367) := rfl
  have hInt2 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52324382409 : Int) * (-52324382409 : Int) * (1096601126859325462964689 : Int) = (2737840994483268643281 : Int) * 1047187245367 * 1047187245367 := rfl
  have hBridge6 : (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogY) = N3.frac (2737840994483268643281) (1096601126859325462964689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P02LogY ^ 2) = (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogY) := pow_two q11EdgeS001G035082P02LogY
  have hBridge8 : (q11EdgeS001G035082P02LogY ^ 2) = N3.frac (2737840994483268643281) (1096601126859325462964689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P02LogH3 = N3.frac (13253613327580169065384325084368705215606864432535) (92595120420043966133142484718591091633801086737517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P02LogH4 = N3.frac (12087252964402929510401108) (108563511559073220833504211) := rfl
  have hInt19 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108563511559073220833504211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13227874345720566590448926388370155947685869533931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2737840994483268643281 : Int) * (12087252964402929510401108 : Int) * (13227874345720566590448926388370155947685869533931 : Int) = (3676997408514639276485527999792752560142128372 : Int) * 1096601126859325462964689 * 108563511559073220833504211 := rfl
  have hBridge23 : ((q11EdgeS001G035082P02LogY ^ 2) * q11EdgeS001G035082P02LogH4) = N3.frac (3676997408514639276485527999792752560142128372) (13227874345720566590448926388370155947685869533931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13227874345720566590448926388370155947685869533931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (92595120420043966133142484718591091633801086737517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13227874345720566590448926388370155947685869533931 + (3676997408514639276485527999792752560142128372 : Int) * 7) * (92595120420043966133142484718591091633801086737517 : Int) = (13253613327580169065384325084368705215606864432535 : Int) * 7 * 13227874345720566590448926388370155947685869533931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082P02LogY ^ 2) * q11EdgeS001G035082P02LogH4)) = N3.frac (13253613327580169065384325084368705215606864432535) (92595120420043966133142484718591091633801086737517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (92595120420043966133142484718591091633801086737517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92595120420043966133142484718591091633801086737517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13253613327580169065384325084368705215606864432535 : Int) * 92595120420043966133142484718591091633801086737517 = (13253613327580169065384325084368705215606864432535 : Int) * 92595120420043966133142484718591091633801086737517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082P02LogY ^ 2) * q11EdgeS001G035082P02LogH4)) = q11EdgeS001G035082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P02LogY ^ 2) 3 2 q11EdgeS001G035082P02LogH4 q11EdgeS001G035082P02LogH3 q11EdgeS001G035082P02LogH4_exact hBridge32
theorem q11EdgeS001G035082P02LogH2_exact : hsum (q11EdgeS001G035082P02LogY ^ 2) 2 4 = q11EdgeS001G035082P02LogH2 := by
  have hBridge1 : q11EdgeS001G035082P02LogY = N3.frac (-52324382409) (1047187245367) := rfl
  have hInt2 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52324382409 : Int) * (-52324382409 : Int) * (1096601126859325462964689 : Int) = (2737840994483268643281 : Int) * 1047187245367 * 1047187245367 := rfl
  have hBridge6 : (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogY) = N3.frac (2737840994483268643281) (1096601126859325462964689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P02LogY ^ 2) = (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogY) := pow_two q11EdgeS001G035082P02LogY
  have hBridge8 : (q11EdgeS001G035082P02LogY ^ 2) = N3.frac (2737840994483268643281) (1096601126859325462964689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P02LogH2 = N3.frac (101721344823761544921435576639931577248413555634683763059586663738610273888) (507699566971475754771676620207057985284208858121890919590404026607912686065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P02LogH3 = N3.frac (13253613327580169065384325084368705215606864432535) (92595120420043966133142484718591091633801086737517) := rfl
  have hInt19 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92595120420043966133142484718591091633801086737517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101539913394295150954335324041411597056841771624378183918080805321582537213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2737840994483268643281 : Int) * (13253613327580169065384325084368705215606864432535 : Int) * (101539913394295150954335324041411597056841771624378183918080805321582537213 : Int) = (36286285893278793420050519703996038314356802061115828301171683405547335 : Int) * 1096601126859325462964689 * 92595120420043966133142484718591091633801086737517 := rfl
  have hBridge23 : ((q11EdgeS001G035082P02LogY ^ 2) * q11EdgeS001G035082P02LogH3) = N3.frac (36286285893278793420050519703996038314356802061115828301171683405547335) (101539913394295150954335324041411597056841771624378183918080805321582537213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101539913394295150954335324041411597056841771624378183918080805321582537213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (507699566971475754771676620207057985284208858121890919590404026607912686065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 101539913394295150954335324041411597056841771624378183918080805321582537213 + (36286285893278793420050519703996038314356802061115828301171683405547335 : Int) * 5) * (507699566971475754771676620207057985284208858121890919590404026607912686065 : Int) = (101721344823761544921435576639931577248413555634683763059586663738610273888 : Int) * 5 * 101539913394295150954335324041411597056841771624378183918080805321582537213 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082P02LogY ^ 2) * q11EdgeS001G035082P02LogH3)) = N3.frac (101721344823761544921435576639931577248413555634683763059586663738610273888) (507699566971475754771676620207057985284208858121890919590404026607912686065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (507699566971475754771676620207057985284208858121890919590404026607912686065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (507699566971475754771676620207057985284208858121890919590404026607912686065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101721344823761544921435576639931577248413555634683763059586663738610273888 : Int) * 507699566971475754771676620207057985284208858121890919590404026607912686065 = (101721344823761544921435576639931577248413555634683763059586663738610273888 : Int) * 507699566971475754771676620207057985284208858121890919590404026607912686065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082P02LogY ^ 2) * q11EdgeS001G035082P02LogH3)) = q11EdgeS001G035082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P02LogY ^ 2) 2 3 q11EdgeS001G035082P02LogH3 q11EdgeS001G035082P02LogH2 q11EdgeS001G035082P02LogH3_exact hBridge32
theorem q11EdgeS001G035082P02LogH1_exact : hsum (q11EdgeS001G035082P02LogY ^ 2) 1 5 = q11EdgeS001G035082P02LogH1 := by
  have hBridge1 : q11EdgeS001G035082P02LogY = N3.frac (-52324382409) (1047187245367) := rfl
  have hInt2 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52324382409 : Int) * (-52324382409 : Int) * (1096601126859325462964689 : Int) = (2737840994483268643281 : Int) * 1047187245367 * 1047187245367 := rfl
  have hBridge6 : (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogY) = N3.frac (2737840994483268643281) (1096601126859325462964689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P02LogY ^ 2) = (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogY) := pow_two q11EdgeS001G035082P02LogY
  have hBridge8 : (q11EdgeS001G035082P02LogY ^ 2) = N3.frac (2737840994483268643281) (1096601126859325462964689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P02LogH1 = N3.frac (557579407850529276396873116514810058848127679723910711230552746499710272171772841555678552980198369) (1670231751740735663997167957940149491136752349315125100243811120889645896926446923068483304712076355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P02LogH2 = N3.frac (101721344823761544921435576639931577248413555634683763059586663738610273888) (507699566971475754771676620207057985284208858121890919590404026607912686065) := rfl
  have hInt19 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (507699566971475754771676620207057985284208858121890919590404026607912686065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (556743917246911887999055985980049830378917449771708366747937040296548632308815641022827768237358785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2737840994483268643281 : Int) * (101721344823761544921435576639931577248413555634683763059586663738610273888 : Int) * (556743917246911887999055985980049830378917449771708366747937040296548632308815641022827768237358785 : Int) = (278496867872462799272376844920076156403409984067448160871902067720546620985733510950261580946528 : Int) * 1096601126859325462964689 * 507699566971475754771676620207057985284208858121890919590404026607912686065 := rfl
  have hBridge23 : ((q11EdgeS001G035082P02LogY ^ 2) * q11EdgeS001G035082P02LogH2) = N3.frac (278496867872462799272376844920076156403409984067448160871902067720546620985733510950261580946528) (556743917246911887999055985980049830378917449771708366747937040296548632308815641022827768237358785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (556743917246911887999055985980049830378917449771708366747937040296548632308815641022827768237358785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1670231751740735663997167957940149491136752349315125100243811120889645896926446923068483304712076355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 556743917246911887999055985980049830378917449771708366747937040296548632308815641022827768237358785 + (278496867872462799272376844920076156403409984067448160871902067720546620985733510950261580946528 : Int) * 3) * (1670231751740735663997167957940149491136752349315125100243811120889645896926446923068483304712076355 : Int) = (557579407850529276396873116514810058848127679723910711230552746499710272171772841555678552980198369 : Int) * 3 * 556743917246911887999055985980049830378917449771708366747937040296548632308815641022827768237358785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082P02LogY ^ 2) * q11EdgeS001G035082P02LogH2)) = N3.frac (557579407850529276396873116514810058848127679723910711230552746499710272171772841555678552980198369) (1670231751740735663997167957940149491136752349315125100243811120889645896926446923068483304712076355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1670231751740735663997167957940149491136752349315125100243811120889645896926446923068483304712076355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1670231751740735663997167957940149491136752349315125100243811120889645896926446923068483304712076355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (557579407850529276396873116514810058848127679723910711230552746499710272171772841555678552980198369 : Int) * 1670231751740735663997167957940149491136752349315125100243811120889645896926446923068483304712076355 = (557579407850529276396873116514810058848127679723910711230552746499710272171772841555678552980198369 : Int) * 1670231751740735663997167957940149491136752349315125100243811120889645896926446923068483304712076355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082P02LogY ^ 2) * q11EdgeS001G035082P02LogH2)) = q11EdgeS001G035082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P02LogY ^ 2) 1 4 q11EdgeS001G035082P02LogH2 q11EdgeS001G035082P02LogH1 q11EdgeS001G035082P02LogH2_exact hBridge32
theorem q11EdgeS001G035082P02LogH0_exact : hsum (q11EdgeS001G035082P02LogY ^ 2) 0 6 = q11EdgeS001G035082P02LogH0 := by
  have hBridge1 : q11EdgeS001G035082P02LogY = N3.frac (-52324382409) (1047187245367) := rfl
  have hInt2 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52324382409 : Int) * (-52324382409 : Int) * (1096601126859325462964689 : Int) = (2737840994483268643281 : Int) * 1047187245367 * 1047187245367 := rfl
  have hBridge6 : (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogY) = N3.frac (2737840994483268643281) (1096601126859325462964689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P02LogY ^ 2) = (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogY) := pow_two q11EdgeS001G035082P02LogY
  have hBridge8 : (q11EdgeS001G035082P02LogY ^ 2) = N3.frac (2737840994483268643281) (1096601126859325462964689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P02LogH0 = N3.frac (611034861611869582550684361667734371539178635704522725249621279159631334675742584402976065096734329612199946670028038612428) (610526007025038620843527740175850080567723045413197001322751299054058611413052117602923053301281355306659870493013078942865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P02LogH1 = N3.frac (557579407850529276396873116514810058848127679723910711230552746499710272171772841555678552980198369) (1670231751740735663997167957940149491136752349315125100243811120889645896926446923068483304712076355) := rfl
  have hInt19 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1670231751740735663997167957940149491136752349315125100243811120889645896926446923068483304712076355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (610526007025038620843527740175850080567723045413197001322751299054058611413052117602923053301281355306659870493013078942865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2737840994483268643281 : Int) * (557579407850529276396873116514810058848127679723910711230552746499710272171772841555678552980198369 : Int) * (610526007025038620843527740175850080567723045413197001322751299054058611413052117602923053301281355306659870493013078942865 : Int) = (508854586830961707156621491884290971455590291325723926869980105572723262690466800053011795452974305540076177014959669563 : Int) * 1096601126859325462964689 * 1670231751740735663997167957940149491136752349315125100243811120889645896926446923068483304712076355 := rfl
  have hBridge23 : ((q11EdgeS001G035082P02LogY ^ 2) * q11EdgeS001G035082P02LogH1) = N3.frac (508854586830961707156621491884290971455590291325723926869980105572723262690466800053011795452974305540076177014959669563) (610526007025038620843527740175850080567723045413197001322751299054058611413052117602923053301281355306659870493013078942865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (610526007025038620843527740175850080567723045413197001322751299054058611413052117602923053301281355306659870493013078942865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (610526007025038620843527740175850080567723045413197001322751299054058611413052117602923053301281355306659870493013078942865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 610526007025038620843527740175850080567723045413197001322751299054058611413052117602923053301281355306659870493013078942865 + (508854586830961707156621491884290971455590291325723926869980105572723262690466800053011795452974305540076177014959669563 : Int) * 1) * (610526007025038620843527740175850080567723045413197001322751299054058611413052117602923053301281355306659870493013078942865 : Int) = (611034861611869582550684361667734371539178635704522725249621279159631334675742584402976065096734329612199946670028038612428 : Int) * 1 * 610526007025038620843527740175850080567723045413197001322751299054058611413052117602923053301281355306659870493013078942865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082P02LogY ^ 2) * q11EdgeS001G035082P02LogH1)) = N3.frac (611034861611869582550684361667734371539178635704522725249621279159631334675742584402976065096734329612199946670028038612428) (610526007025038620843527740175850080567723045413197001322751299054058611413052117602923053301281355306659870493013078942865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (610526007025038620843527740175850080567723045413197001322751299054058611413052117602923053301281355306659870493013078942865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (610526007025038620843527740175850080567723045413197001322751299054058611413052117602923053301281355306659870493013078942865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (611034861611869582550684361667734371539178635704522725249621279159631334675742584402976065096734329612199946670028038612428 : Int) * 610526007025038620843527740175850080567723045413197001322751299054058611413052117602923053301281355306659870493013078942865 = (611034861611869582550684361667734371539178635704522725249621279159631334675742584402976065096734329612199946670028038612428 : Int) * 610526007025038620843527740175850080567723045413197001322751299054058611413052117602923053301281355306659870493013078942865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082P02LogY ^ 2) * q11EdgeS001G035082P02LogH1)) = q11EdgeS001G035082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P02LogY ^ 2) 0 5 q11EdgeS001G035082P02LogH1 q11EdgeS001G035082P02LogH0 q11EdgeS001G035082P02LogH1_exact hBridge32
theorem q11EdgeS001G035082P02LogP0_exact : (q11EdgeS001G035082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G035082P02LogP0 := by
  have hBridge1 : q11EdgeS001G035082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G035082P02LogP1_exact : (q11EdgeS001G035082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G035082P02LogP1 := by
  have hBridge1 : q11EdgeS001G035082P02LogP1 = N3.frac (2737840994483268643281) (1096601126859325462964689) := rfl
  have hBridge2 : q11EdgeS001G035082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082P02LogY = N3.frac (-52324382409) (1047187245367) := rfl
  have hInt4 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52324382409 : Int) * (-52324382409 : Int) * (1096601126859325462964689 : Int) = (2737840994483268643281 : Int) * 1047187245367 * 1047187245367 := rfl
  have hBridge8 : (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogY) = N3.frac (2737840994483268643281) (1096601126859325462964689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P02LogY ^ 2) = (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogY) := pow_two q11EdgeS001G035082P02LogY
  have hBridge10 : (q11EdgeS001G035082P02LogY ^ 2) = N3.frac (2737840994483268643281) (1096601126859325462964689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2737840994483268643281 : Int) * (1096601126859325462964689 : Int) = (2737840994483268643281 : Int) * 1 * 1096601126859325462964689 := rfl
  have hBridge15 : (q11EdgeS001G035082P02LogP0 * (q11EdgeS001G035082P02LogY ^ 2)) = N3.frac (2737840994483268643281) (1096601126859325462964689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2737840994483268643281 : Int) * 1096601126859325462964689 = (2737840994483268643281 : Int) * 1096601126859325462964689 := rfl
  have hBridge19 : (q11EdgeS001G035082P02LogP0 * (q11EdgeS001G035082P02LogY ^ 2)) = q11EdgeS001G035082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P02LogY ^ 2) 0 q11EdgeS001G035082P02LogP0 q11EdgeS001G035082P02LogP1 q11EdgeS001G035082P02LogP0_exact hBridge19
theorem q11EdgeS001G035082P02LogP2_exact : (q11EdgeS001G035082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G035082P02LogP2 := by
  have hBridge1 : q11EdgeS001G035082P02LogP2 = N3.frac (7495773311073133441612517504206658426444961) (1202534031429142417313538762579105086153260866721) := rfl
  have hBridge2 : q11EdgeS001G035082P02LogP1 = N3.frac (2737840994483268643281) (1096601126859325462964689) := rfl
  have hBridge3 : q11EdgeS001G035082P02LogY = N3.frac (-52324382409) (1047187245367) := rfl
  have hInt4 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52324382409 : Int) * (-52324382409 : Int) * (1096601126859325462964689 : Int) = (2737840994483268643281 : Int) * 1047187245367 * 1047187245367 := rfl
  have hBridge8 : (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogY) = N3.frac (2737840994483268643281) (1096601126859325462964689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P02LogY ^ 2) = (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogY) := pow_two q11EdgeS001G035082P02LogY
  have hBridge10 : (q11EdgeS001G035082P02LogY ^ 2) = N3.frac (2737840994483268643281) (1096601126859325462964689) := hBridge9.trans hBridge8
  have hInt11 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1202534031429142417313538762579105086153260866721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2737840994483268643281 : Int) * (2737840994483268643281 : Int) * (1202534031429142417313538762579105086153260866721 : Int) = (7495773311073133441612517504206658426444961 : Int) * 1096601126859325462964689 * 1096601126859325462964689 := rfl
  have hBridge15 : (q11EdgeS001G035082P02LogP1 * (q11EdgeS001G035082P02LogY ^ 2)) = N3.frac (7495773311073133441612517504206658426444961) (1202534031429142417313538762579105086153260866721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1202534031429142417313538762579105086153260866721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1202534031429142417313538762579105086153260866721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7495773311073133441612517504206658426444961 : Int) * 1202534031429142417313538762579105086153260866721 = (7495773311073133441612517504206658426444961 : Int) * 1202534031429142417313538762579105086153260866721 := rfl
  have hBridge19 : (q11EdgeS001G035082P02LogP1 * (q11EdgeS001G035082P02LogY ^ 2)) = q11EdgeS001G035082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P02LogY ^ 2) 1 q11EdgeS001G035082P02LogP1 q11EdgeS001G035082P02LogP2 q11EdgeS001G035082P02LogP1_exact hBridge19
theorem q11EdgeS001G035082P02LogP3_exact : (q11EdgeS001G035082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G035082P02LogP3 := by
  have hBridge1 : q11EdgeS001G035082P02LogP3 = N3.frac (20522235456409611066863298259057108450841363938525876634488957041) (1318700173951885077329030182355994766971971060056859531403646822358214769) := rfl
  have hBridge2 : q11EdgeS001G035082P02LogP2 = N3.frac (7495773311073133441612517504206658426444961) (1202534031429142417313538762579105086153260866721) := rfl
  have hBridge3 : q11EdgeS001G035082P02LogY = N3.frac (-52324382409) (1047187245367) := rfl
  have hInt4 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52324382409 : Int) * (-52324382409 : Int) * (1096601126859325462964689 : Int) = (2737840994483268643281 : Int) * 1047187245367 * 1047187245367 := rfl
  have hBridge8 : (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogY) = N3.frac (2737840994483268643281) (1096601126859325462964689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P02LogY ^ 2) = (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogY) := pow_two q11EdgeS001G035082P02LogY
  have hBridge10 : (q11EdgeS001G035082P02LogY ^ 2) = N3.frac (2737840994483268643281) (1096601126859325462964689) := hBridge9.trans hBridge8
  have hInt11 : (1202534031429142417313538762579105086153260866721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1318700173951885077329030182355994766971971060056859531403646822358214769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7495773311073133441612517504206658426444961 : Int) * (2737840994483268643281 : Int) * (1318700173951885077329030182355994766971971060056859531403646822358214769 : Int) = (20522235456409611066863298259057108450841363938525876634488957041 : Int) * 1202534031429142417313538762579105086153260866721 * 1096601126859325462964689 := rfl
  have hBridge15 : (q11EdgeS001G035082P02LogP2 * (q11EdgeS001G035082P02LogY ^ 2)) = N3.frac (20522235456409611066863298259057108450841363938525876634488957041) (1318700173951885077329030182355994766971971060056859531403646822358214769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1318700173951885077329030182355994766971971060056859531403646822358214769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1318700173951885077329030182355994766971971060056859531403646822358214769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20522235456409611066863298259057108450841363938525876634488957041 : Int) * 1318700173951885077329030182355994766971971060056859531403646822358214769 = (20522235456409611066863298259057108450841363938525876634488957041 : Int) * 1318700173951885077329030182355994766971971060056859531403646822358214769 := rfl
  have hBridge19 : (q11EdgeS001G035082P02LogP2 * (q11EdgeS001G035082P02LogY ^ 2)) = q11EdgeS001G035082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P02LogY ^ 2) 2 q11EdgeS001G035082P02LogP2 q11EdgeS001G035082P02LogP3 q11EdgeS001G035082P02LogP2_exact hBridge19
theorem q11EdgeS001G035082P02LogP4_exact : (q11EdgeS001G035082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G035082P02LogP4 := by
  have hBridge1 : q11EdgeS001G035082P02LogP4 = N3.frac (56186617530996286120566719523387292429764698053106426613217579915415395355980762291521) (1446088096745225683114431132415713845140045324082359394150485818952074369633287379280072125291841) := rfl
  have hBridge2 : q11EdgeS001G035082P02LogP3 = N3.frac (20522235456409611066863298259057108450841363938525876634488957041) (1318700173951885077329030182355994766971971060056859531403646822358214769) := rfl
  have hBridge3 : q11EdgeS001G035082P02LogY = N3.frac (-52324382409) (1047187245367) := rfl
  have hInt4 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52324382409 : Int) * (-52324382409 : Int) * (1096601126859325462964689 : Int) = (2737840994483268643281 : Int) * 1047187245367 * 1047187245367 := rfl
  have hBridge8 : (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogY) = N3.frac (2737840994483268643281) (1096601126859325462964689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P02LogY ^ 2) = (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogY) := pow_two q11EdgeS001G035082P02LogY
  have hBridge10 : (q11EdgeS001G035082P02LogY ^ 2) = N3.frac (2737840994483268643281) (1096601126859325462964689) := hBridge9.trans hBridge8
  have hInt11 : (1318700173951885077329030182355994766971971060056859531403646822358214769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1446088096745225683114431132415713845140045324082359394150485818952074369633287379280072125291841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20522235456409611066863298259057108450841363938525876634488957041 : Int) * (2737840994483268643281 : Int) * (1446088096745225683114431132415713845140045324082359394150485818952074369633287379280072125291841 : Int) = (56186617530996286120566719523387292429764698053106426613217579915415395355980762291521 : Int) * 1318700173951885077329030182355994766971971060056859531403646822358214769 * 1096601126859325462964689 := rfl
  have hBridge15 : (q11EdgeS001G035082P02LogP3 * (q11EdgeS001G035082P02LogY ^ 2)) = N3.frac (56186617530996286120566719523387292429764698053106426613217579915415395355980762291521) (1446088096745225683114431132415713845140045324082359394150485818952074369633287379280072125291841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1446088096745225683114431132415713845140045324082359394150485818952074369633287379280072125291841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1446088096745225683114431132415713845140045324082359394150485818952074369633287379280072125291841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56186617530996286120566719523387292429764698053106426613217579915415395355980762291521 : Int) * 1446088096745225683114431132415713845140045324082359394150485818952074369633287379280072125291841 = (56186617530996286120566719523387292429764698053106426613217579915415395355980762291521 : Int) * 1446088096745225683114431132415713845140045324082359394150485818952074369633287379280072125291841 := rfl
  have hBridge19 : (q11EdgeS001G035082P02LogP3 * (q11EdgeS001G035082P02LogY ^ 2)) = q11EdgeS001G035082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P02LogY ^ 2) 3 q11EdgeS001G035082P02LogP3 q11EdgeS001G035082P02LogP4 q11EdgeS001G035082P02LogP3_exact hBridge19
theorem q11EdgeS001G035082P02LogP5_exact : (q11EdgeS001G035082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G035082P02LogP5 := by
  have hBridge1 : q11EdgeS001G035082P02LogP5 = N3.frac (153830024817713928227393816380965840287783887865875151436713037410766973532102346928320623433633518279920401) (1585781836428671742450721403054156053422657260813498704734418958581970419254680824942657281302029494303012650631202802449) := rfl
  have hBridge2 : q11EdgeS001G035082P02LogP4 = N3.frac (56186617530996286120566719523387292429764698053106426613217579915415395355980762291521) (1446088096745225683114431132415713845140045324082359394150485818952074369633287379280072125291841) := rfl
  have hBridge3 : q11EdgeS001G035082P02LogY = N3.frac (-52324382409) (1047187245367) := rfl
  have hInt4 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52324382409 : Int) * (-52324382409 : Int) * (1096601126859325462964689 : Int) = (2737840994483268643281 : Int) * 1047187245367 * 1047187245367 := rfl
  have hBridge8 : (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogY) = N3.frac (2737840994483268643281) (1096601126859325462964689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P02LogY ^ 2) = (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogY) := pow_two q11EdgeS001G035082P02LogY
  have hBridge10 : (q11EdgeS001G035082P02LogY ^ 2) = N3.frac (2737840994483268643281) (1096601126859325462964689) := hBridge9.trans hBridge8
  have hInt11 : (1446088096745225683114431132415713845140045324082359394150485818952074369633287379280072125291841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1585781836428671742450721403054156053422657260813498704734418958581970419254680824942657281302029494303012650631202802449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56186617530996286120566719523387292429764698053106426613217579915415395355980762291521 : Int) * (2737840994483268643281 : Int) * (1585781836428671742450721403054156053422657260813498704734418958581970419254680824942657281302029494303012650631202802449 : Int) = (153830024817713928227393816380965840287783887865875151436713037410766973532102346928320623433633518279920401 : Int) * 1446088096745225683114431132415713845140045324082359394150485818952074369633287379280072125291841 * 1096601126859325462964689 := rfl
  have hBridge15 : (q11EdgeS001G035082P02LogP4 * (q11EdgeS001G035082P02LogY ^ 2)) = N3.frac (153830024817713928227393816380965840287783887865875151436713037410766973532102346928320623433633518279920401) (1585781836428671742450721403054156053422657260813498704734418958581970419254680824942657281302029494303012650631202802449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1585781836428671742450721403054156053422657260813498704734418958581970419254680824942657281302029494303012650631202802449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1585781836428671742450721403054156053422657260813498704734418958581970419254680824942657281302029494303012650631202802449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (153830024817713928227393816380965840287783887865875151436713037410766973532102346928320623433633518279920401 : Int) * 1585781836428671742450721403054156053422657260813498704734418958581970419254680824942657281302029494303012650631202802449 = (153830024817713928227393816380965840287783887865875151436713037410766973532102346928320623433633518279920401 : Int) * 1585781836428671742450721403054156053422657260813498704734418958581970419254680824942657281302029494303012650631202802449 := rfl
  have hBridge19 : (q11EdgeS001G035082P02LogP4 * (q11EdgeS001G035082P02LogY ^ 2)) = q11EdgeS001G035082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P02LogY ^ 2) 4 q11EdgeS001G035082P02LogP4 q11EdgeS001G035082P02LogP5 q11EdgeS001G035082P02LogP4_exact hBridge19
theorem q11EdgeS001G035082P02LogP6_exact : (q11EdgeS001G035082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G035082P02LogP6 := by
  have hBridge1 : q11EdgeS001G035082P02LogP6 = N3.frac (421162148128315797455271713700346617754469680680175613376463873370004164641128732824467720111924370161758607038022438975943475681) (1738970148780731962205906159231837463628846947338590736547769441495955535909927559534571617444673171633531824645957848725110868328946056729723361) := rfl
  have hBridge2 : q11EdgeS001G035082P02LogP5 = N3.frac (153830024817713928227393816380965840287783887865875151436713037410766973532102346928320623433633518279920401) (1585781836428671742450721403054156053422657260813498704734418958581970419254680824942657281302029494303012650631202802449) := rfl
  have hBridge3 : q11EdgeS001G035082P02LogY = N3.frac (-52324382409) (1047187245367) := rfl
  have hInt4 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52324382409 : Int) * (-52324382409 : Int) * (1096601126859325462964689 : Int) = (2737840994483268643281 : Int) * 1047187245367 * 1047187245367 := rfl
  have hBridge8 : (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogY) = N3.frac (2737840994483268643281) (1096601126859325462964689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P02LogY ^ 2) = (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogY) := pow_two q11EdgeS001G035082P02LogY
  have hBridge10 : (q11EdgeS001G035082P02LogY ^ 2) = N3.frac (2737840994483268643281) (1096601126859325462964689) := hBridge9.trans hBridge8
  have hInt11 : (1585781836428671742450721403054156053422657260813498704734418958581970419254680824942657281302029494303012650631202802449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1738970148780731962205906159231837463628846947338590736547769441495955535909927559534571617444673171633531824645957848725110868328946056729723361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (153830024817713928227393816380965840287783887865875151436713037410766973532102346928320623433633518279920401 : Int) * (2737840994483268643281 : Int) * (1738970148780731962205906159231837463628846947338590736547769441495955535909927559534571617444673171633531824645957848725110868328946056729723361 : Int) = (421162148128315797455271713700346617754469680680175613376463873370004164641128732824467720111924370161758607038022438975943475681 : Int) * 1585781836428671742450721403054156053422657260813498704734418958581970419254680824942657281302029494303012650631202802449 * 1096601126859325462964689 := rfl
  have hBridge15 : (q11EdgeS001G035082P02LogP5 * (q11EdgeS001G035082P02LogY ^ 2)) = N3.frac (421162148128315797455271713700346617754469680680175613376463873370004164641128732824467720111924370161758607038022438975943475681) (1738970148780731962205906159231837463628846947338590736547769441495955535909927559534571617444673171633531824645957848725110868328946056729723361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1738970148780731962205906159231837463628846947338590736547769441495955535909927559534571617444673171633531824645957848725110868328946056729723361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1738970148780731962205906159231837463628846947338590736547769441495955535909927559534571617444673171633531824645957848725110868328946056729723361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (421162148128315797455271713700346617754469680680175613376463873370004164641128732824467720111924370161758607038022438975943475681 : Int) * 1738970148780731962205906159231837463628846947338590736547769441495955535909927559534571617444673171633531824645957848725110868328946056729723361 = (421162148128315797455271713700346617754469680680175613376463873370004164641128732824467720111924370161758607038022438975943475681 : Int) * 1738970148780731962205906159231837463628846947338590736547769441495955535909927559534571617444673171633531824645957848725110868328946056729723361 := rfl
  have hBridge19 : (q11EdgeS001G035082P02LogP5 * (q11EdgeS001G035082P02LogY ^ 2)) = q11EdgeS001G035082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P02LogY ^ 2) 5 q11EdgeS001G035082P02LogP5 q11EdgeS001G035082P02LogP6 q11EdgeS001G035082P02LogP5_exact hBridge19
def q11EdgeS001G035082P02LogPositive : QI := ⟨((1414277482483 : Rat) / 1099511627776), ((1414277482485 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G035082P02LogPositive_exact : logPos q11EdgeS001G035082P02LogArgument q11EdgeS001G035082P02LogK = q11EdgeS001G035082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G035082P02LogArgument q11EdgeS001G035082P02LogK q11EdgeS001G035082P02LogDown q11EdgeS001G035082P02LogUp q11EdgeS001G035082P02LogY q11EdgeS001G035082P02LogH0 q11EdgeS001G035082P02LogP6 q11EdgeS001G035082P02LogPositive
    q11EdgeS001G035082P02LogDown_exact q11EdgeS001G035082P02LogUp_exact q11EdgeS001G035082P02LogY_exact q11EdgeS001G035082P02LogH0_exact q11EdgeS001G035082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P02LogDown = N3.frac (497431431479) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G035082P02LogUp = N3.frac (994862862959) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G035082P02LogY = N3.frac (-52324382409) (1047187245367) := rfl
  have hBridge7 : q11EdgeS001G035082P02LogH0 = N3.frac (611034861611869582550684361667734371539178635704522725249621279159631334675742584402976065096734329612199946670028038612428) (610526007025038620843527740175850080567723045413197001322751299054058611413052117602923053301281355306659870493013078942865) := rfl
  have hBridge8 : q11EdgeS001G035082P02LogP6 = N3.frac (421162148128315797455271713700346617754469680680175613376463873370004164641128732824467720111924370161758607038022438975943475681) (1738970148780731962205906159231837463628846947338590736547769441495955535909927559534571617444673171633531824645957848725110868328946056729723361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (497431431479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 497431431478 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G035082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1047187245367 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1047187245366 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-52324382409 : Int) * 1 < (0 : Int) * 1047187245367 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52324382408 rfl
  have hBridge16 : q11EdgeS001G035082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G035082P02LogY) = N3.frac (52324382409) (1047187245367) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-52324382409) (1047187245367))
  have hInt18 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (610526007025038620843527740175850080567723045413197001322751299054058611413052117602923053301281355306659870493013078942865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (639335047521463883957922564165398942047278911417610012124076588162040470106999114462611123293829737995017537331179330358082111728956455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-52324382409 : Int) * (611034861611869582550684361667734371539178635704522725249621279159631334675742584402976065096734329612199946670028038612428 : Int) * (639335047521463883957922564165398942047278911417610012124076588162040470106999114462611123293829737995017537331179330358082111728956455 : Int) = (-31972021764209858170817202164558594253049268860366348206792023793172292111032617002347278587795604639707002681331953231108900411979052 : Int) * 1047187245367 * 610526007025038620843527740175850080567723045413197001322751299054058611413052117602923053301281355306659870493013078942865 := rfl
  have hBridge22 : (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogH0) = N3.frac (-31972021764209858170817202164558594253049268860366348206792023793172292111032617002347278587795604639707002681331953231108900411979052) (639335047521463883957922564165398942047278911417610012124076588162040470106999114462611123293829737995017537331179330358082111728956455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (639335047521463883957922564165398942047278911417610012124076588162040470106999114462611123293829737995017537331179330358082111728956455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (639335047521463883957922564165398942047278911417610012124076588162040470106999114462611123293829737995017537331179330358082111728956455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-31972021764209858170817202164558594253049268860366348206792023793172292111032617002347278587795604639707002681331953231108900411979052 : Int) * (639335047521463883957922564165398942047278911417610012124076588162040470106999114462611123293829737995017537331179330358082111728956455 : Int) = (-63944043528419716341634404329117188506098537720732696413584047586344584222065234004694557175591209279414005362663906462217800823958104 : Int) * 1 * 639335047521463883957922564165398942047278911417610012124076588162040470106999114462611123293829737995017537331179330358082111728956455 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogH0)) = N3.frac (-63944043528419716341634404329117188506098537720732696413584047586344584222065234004694557175591209279414005362663906462217800823958104) (639335047521463883957922564165398942047278911417610012124076588162040470106999114462611123293829737995017537331179330358082111728956455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1738970148780731962205906159231837463628846947338590736547769441495955535909927559534571617444673171633531824645957848725110868328946056729723361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1821027359877136857188375623744086750263364286461945745261242292648369741321031290897524948676269022130525395060329879637642143007062463577135918837538918487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52324382409 : Int) * (421162148128315797455271713700346617754469680680175613376463873370004164641128732824467720111924370161758607038022438975943475681 : Int) * (1821027359877136857188375623744086750263364286461945745261242292648369741321031290897524948676269022130525395060329879637642143007062463577135918837538918487 : Int) = (22037049294861899387165426220657700863234620440905628019586231390385449460605016065705039659012711025230326542604644900100132773101235695529 : Int) * 1047187245367 * 1738970148780731962205906159231837463628846947338590736547769441495955535909927559534571617444673171633531824645957848725110868328946056729723361 := rfl
  have hBridge32 : ((-q11EdgeS001G035082P02LogY) * q11EdgeS001G035082P02LogP6) = N3.frac (22037049294861899387165426220657700863234620440905628019586231390385449460605016065705039659012711025230326542604644900100132773101235695529) (1821027359877136857188375623744086750263364286461945745261242292648369741321031290897524948676269022130525395060329879637642143007062463577135918837538918487) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1047187245367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-52324382409 : Int) * (-52324382409 : Int) * (1096601126859325462964689 : Int) = (2737840994483268643281 : Int) * 1047187245367 * 1047187245367 := rfl
  have hBridge37 : (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogY) = N3.frac (2737840994483268643281) (1096601126859325462964689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G035082P02LogY ^ 2) = (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogY) := pow_two q11EdgeS001G035082P02LogY
  have hBridge39 : (q11EdgeS001G035082P02LogY ^ 2) = N3.frac (2737840994483268643281) (1096601126859325462964689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1096601126859325462964689 - (2737840994483268643281 : Int) * 1) * (1096601126859325462964689 : Int) = (1093863285864842194321408 : Int) * 1 * 1096601126859325462964689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G035082P02LogY ^ 2)) = N3.frac (1093863285864842194321408) (1096601126859325462964689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1821027359877136857188375623744086750263364286461945745261242292648369741321031290897524948676269022130525395060329879637642143007062463577135918837538918487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1096601126859325462964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1816480872338658487065237569509860748502385742294054502225458591691391938807935243039679078773456425073658000528242368085892359346617046337166140881149886464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1093863285864842194321408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (22037049294861899387165426220657700863234620440905628019586231390385449460605016065705039659012711025230326542604644900100132773101235695529 : Int) * 1096601126859325462964689 * (1816480872338658487065237569509860748502385742294054502225458591691391938807935243039679078773456425073658000528242368085892359346617046337166140881149886464 : Int) = (22037049294861899387165426220657700863234620440905628019586231390385449460605016065705039659012711025230326542604644900100132773101235695529 : Int) * 1821027359877136857188375623744086750263364286461945745261242292648369741321031290897524948676269022130525395060329879637642143007062463577135918837538918487 * (1093863285864842194321408 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G035082P02LogY) * q11EdgeS001G035082P02LogP6) / ((1 : Rat) - (q11EdgeS001G035082P02LogY ^ 2))) = N3.frac (22037049294861899387165426220657700863234620440905628019586231390385449460605016065705039659012711025230326542604644900100132773101235695529) (1816480872338658487065237569509860748502385742294054502225458591691391938807935243039679078773456425073658000528242368085892359346617046337166140881149886464) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1816480872338658487065237569509860748502385742294054502225458591691391938807935243039679078773456425073658000528242368085892359346617046337166140881149886464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (908240436169329243532618784754930374251192871147027251112729295845695969403967621519839539386728212536829000264121184042946179673308523168583070440574943232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (22037049294861899387165426220657700863234620440905628019586231390385449460605016065705039659012711025230326542604644900100132773101235695529 : Int) * (908240436169329243532618784754930374251192871147027251112729295845695969403967621519839539386728212536829000264121184042946179673308523168583070440574943232 : Int) = (22037049294861899387165426220657700863234620440905628019586231390385449460605016065705039659012711025230326542604644900100132773101235695529 : Int) * 1 * 1816480872338658487065237569509860748502385742294054502225458591691391938807935243039679078773456425073658000528242368085892359346617046337166140881149886464 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G035082P02LogY) * q11EdgeS001G035082P02LogP6) / ((1 : Rat) - (q11EdgeS001G035082P02LogY ^ 2)))) = N3.frac (22037049294861899387165426220657700863234620440905628019586231390385449460605016065705039659012711025230326542604644900100132773101235695529) (908240436169329243532618784754930374251192871147027251112729295845695969403967621519839539386728212536829000264121184042946179673308523168583070440574943232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G035082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G035082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G035082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G035082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((994862862959 : Int) * 549755813888 - (497431431479 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G035082P02LogUp - q11EdgeS001G035082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (994862862958 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (497431431479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (994862862958 : Int) = (1 : Int) * 1099511627776 * (497431431479 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G035082P02LogUp - q11EdgeS001G035082P02LogDown) / q11EdgeS001G035082P02LogDown) = N3.frac (1) (994862862958) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (639335047521463883957922564165398942047278911417610012124076588162040470106999114462611123293829737995017537331179330358082111728956455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (908240436169329243532618784754930374251192871147027251112729295845695969403967621519839539386728212536829000264121184042946179673308523168583070440574943232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (349672567925191758760058232130648194086709255391605491678400778900592948220527534285138222663890361826679165101686655856534279174223781419904482119621353144320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-63944043528419716341634404329117188506098537720732696413584047586344584222065234004694557175591209279414005362663906462217800823958104 : Int) * 908240436169329243532618784754930374251192871147027251112729295845695969403967621519839539386728212536829000264121184042946179673308523168583070440574943232 - (22037049294861899387165426220657700863234620440905628019586231390385449460605016065705039659012711025230326542604644900100132773101235695529 : Int) * 639335047521463883957922564165398942047278911417610012124076588162040470106999114462611123293829737995017537331179330358082111728956455) * (349672567925191758760058232130648194086709255391605491678400778900592948220527534285138222663890361826679165101686655856534279174223781419904482119621353144320 : Int) = (-34973020782740852831829242404133976531216108464332741831243423839666998363688746587362749356481941225480218566906316662648822492672696619784654321309193923881 : Int) * 639335047521463883957922564165398942047278911417610012124076588162040470106999114462611123293829737995017537331179330358082111728956455 * 908240436169329243532618784754930374251192871147027251112729295845695969403967621519839539386728212536829000264121184042946179673308523168583070440574943232 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082P02LogY) * q11EdgeS001G035082P02LogP6) / ((1 : Rat) - (q11EdgeS001G035082P02LogY ^ 2))))) = N3.frac (-34973020782740852831829242404133976531216108464332741831243423839666998363688746587362749356481941225480218566906316662648822492672696619784654321309193923881) (349672567925191758760058232130648194086709255391605491678400778900592948220527534285138222663890361826679165101686655856534279174223781419904482119621353144320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G035082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (349672567925191758760058232130648194086709255391605491678400778900592948220527534285138222663890361826679165101686655856534279174223781419904482119621353144320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (33347374718207527042394469464363879593535352267418431442108228578624052831700089863313505426777874167125622282189050279286792676374796049108932697260032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-34973020782740852831829242404133976531216108464332741831243423839666998363688746587362749356481941225480218566906316662648822492672696619784654321309193923881 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 349672567925191758760058232130648194086709255391605491678400778900592948220527534285138222663890361826679165101686655856534279174223781419904482119621353144320) * (33347374718207527042394469464363879593535352267418431442108228578624052831700089863313505426777874167125622282189050279286792676374796049108932697260032000000000000000000000 : Int) = (42893990361238900445817659016234669893078032651725665102261632428584012222733808266549501420537284757756754573352682275336069434886298481698733335092460151841271135497377063 : Int) * 349672567925191758760058232130648194086709255391605491678400778900592948220527534285138222663890361826679165101686655856534279174223781419904482119621353144320 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082P02LogY) * q11EdgeS001G035082P02LogP6) / ((1 : Rat) - (q11EdgeS001G035082P02LogY ^ 2))))) + ((q11EdgeS001G035082P02LogK : Rat) * L2.lo)) = N3.frac (42893990361238900445817659016234669893078032651725665102261632428584012222733808266549501420537284757756754573352682275336069434886298481698733335092460151841271135497377063) (33347374718207527042394469464363879593535352267418431442108228578624052831700089863313505426777874167125622282189050279286792676374796049108932697260032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (639335047521463883957922564165398942047278911417610012124076588162040470106999114462611123293829737995017537331179330358082111728956455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (908240436169329243532618784754930374251192871147027251112729295845695969403967621519839539386728212536829000264121184042946179673308523168583070440574943232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (349672567925191758760058232130648194086709255391605491678400778900592948220527534285138222663890361826679165101686655856534279174223781419904482119621353144320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-63944043528419716341634404329117188506098537720732696413584047586344584222065234004694557175591209279414005362663906462217800823958104 : Int) * 908240436169329243532618784754930374251192871147027251112729295845695969403967621519839539386728212536829000264121184042946179673308523168583070440574943232 + (22037049294861899387165426220657700863234620440905628019586231390385449460605016065705039659012711025230326542604644900100132773101235695529 : Int) * 639335047521463883957922564165398942047278911417610012124076588162040470106999114462611123293829737995017537331179330358082111728956455) * (349672567925191758760058232130648194086709255391605491678400778900592948220527534285138222663890361826679165101686655856534279174223781419904482119621353144320 : Int) = (-34973020782740835863301285360471448413837918557903077140585684342333423282290575990566664690619570632599681127118827235297384687096123542682419033357708366551 : Int) * 639335047521463883957922564165398942047278911417610012124076588162040470106999114462611123293829737995017537331179330358082111728956455 * 908240436169329243532618784754930374251192871147027251112729295845695969403967621519839539386728212536829000264121184042946179673308523168583070440574943232 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P02LogY) * q11EdgeS001G035082P02LogP6) / ((1 : Rat) - (q11EdgeS001G035082P02LogY ^ 2))))) = N3.frac (-34973020782740835863301285360471448413837918557903077140585684342333423282290575990566664690619570632599681127118827235297384687096123542682419033357708366551) (349672567925191758760058232130648194086709255391605491678400778900592948220527534285138222663890361826679165101686655856534279174223781419904482119621353144320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (349672567925191758760058232130648194086709255391605491678400778900592948220527534285138222663890361826679165101686655856534279174223781419904482119621353144320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (994862862958 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (349672567925191758760058232130648194086709255391605491678400778900592948220527534285138222663890361826679165101686655856534279174223781419904482119621353144320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-34973020782740835863301285360471448413837918557903077140585684342333423282290575990566664690619570632599681127118827235297384687096123542682419033357708366551 : Int) * 994862862958 + (1 : Int) * 349672567925191758760058232130648194086709255391605491678400778900592948220527534285138222663890361826679165101686655856534279174223781419904482119621353144320) * (349672567925191758760058232130648194086709255391605491678400778900592948220527534285138222663890361826679165101686655856534279174223781419904482119621353144320 : Int) = (-34973020782389357703903999825796963107829489759069661177663557494262374009925107245896197258002882582767639844138878571773048770936233284870132826582272119511 : Int) * 349672567925191758760058232130648194086709255391605491678400778900592948220527534285138222663890361826679165101686655856534279174223781419904482119621353144320 * 994862862958 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P02LogY) * q11EdgeS001G035082P02LogP6) / ((1 : Rat) - (q11EdgeS001G035082P02LogY ^ 2))))) + ((q11EdgeS001G035082P02LogUp - q11EdgeS001G035082P02LogDown) / q11EdgeS001G035082P02LogDown)) = N3.frac (-34973020782389357703903999825796963107829489759069661177663557494262374009925107245896197258002882582767639844138878571773048770936233284870132826582272119511) (349672567925191758760058232130648194086709255391605491678400778900592948220527534285138222663890361826679165101686655856534279174223781419904482119621353144320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G035082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (349672567925191758760058232130648194086709255391605491678400778900592948220527534285138222663890361826679165101686655856534279174223781419904482119621353144320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (33347374718207527042394469464363879593535352267418431442108228578624052831700089863313505426777874167125622282189050279286792676374796049108932697260032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-34973020782389357703903999825796963107829489759069661177663557494262374009925107245896197258002882582767639844138878571773048770936233284870132826582272119511 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 349672567925191758760058232130648194086709255391605491678400778900592948220527534285138222663890361826679165101686655856534279174223781419904482119621353144320) * (33347374718207527042394469464363879593535352267418431442108228578624052831700089863313505426777874167125622282189050279286792676374796049108932697260032000000000000000000000 : Int) = (42893990361272421633468777076746010696310867960708931650585576983503048643281335665542777825387301705625374031369575549121577786397284490021219263921211655519574755286428377 : Int) * 349672567925191758760058232130648194086709255391605491678400778900592948220527534285138222663890361826679165101686655856534279174223781419904482119621353144320 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P02LogY) * q11EdgeS001G035082P02LogP6) / ((1 : Rat) - (q11EdgeS001G035082P02LogY ^ 2))))) + ((q11EdgeS001G035082P02LogUp - q11EdgeS001G035082P02LogDown) / q11EdgeS001G035082P02LogDown)) + ((q11EdgeS001G035082P02LogK : Rat) * L2.hi)) = N3.frac (42893990361272421633468777076746010696310867960708931650585576983503048643281335665542777825387301705625374031369575549121577786397284490021219263921211655519574755286428377) (33347374718207527042394469464363879593535352267418431442108228578624052831700089863313505426777874167125622282189050279286792676374796049108932697260032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (33347374718207527042394469464363879593535352267418431442108228578624052831700089863313505426777874167125622282189050279286792676374796049108932697260032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1414277482483 : Int) * 33347374718207527042394469464363879593535352267418431442108228578624052831700089863313505426777874167125622282189050279286792676374796049108932697260032000000000000000000000 ≤ (42893990361238900445817659016234669893078032651725665102261632428584012222733808266549501420537284757756754573352682275336069434886298481698733335092460151841271135497377063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10054797334593269962939589960132229461458726486368298388256482859939011129435162219003908971377581546841043032071934702686177805615464396863276039392693767684909917576101888 rfl
  have hInt115 : (42893990361238900445817659016234669893078032651725665102261632428584012222733808266549501420537284757756754573352682275336069434886298481698733335092460151841271135497377063 : Int) * 1099511627776 < ((1414277482483 : Int)+1) * 33347374718207527042394469464363879593535352267418431442108228578624052831700089863313505426777874167125622282189050279286792676374796049108932697260032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23292577383614257079454879504231650132076625781050133053851745718685041702264927644309596455400292620284579250117115576600614870759331652245656657867338232315090082423898111 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082P02LogY) * q11EdgeS001G035082P02LogP6) / ((1 : Rat) - (q11EdgeS001G035082P02LogY ^ 2))))) + ((q11EdgeS001G035082P02LogK : Rat) * L2.lo))) = N3.frac (1414277482483) 1099511627776 := root129_rdn_cert (1414277482483 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (33347374718207527042394469464363879593535352267418431442108228578624052831700089863313505426777874167125622282189050279286792676374796049108932697260032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1414277482485 : Int)-1) * 33347374718207527042394469464363879593535352267418431442108228578624052831700089863313505426777874167125622282189050279286792676374796049108932697260032000000000000000000000 < (42893990361272421633468777076746010696310867960708931650585576983503048643281335665542777825387301705625374031369575549121577786397284490021219263921211655519574755286428377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13564358215651311619721513966590423579842692312299109082349816926955301936791835931825719036812821453776637116252801472886000286657855097110194301271926216297725916507799551 rfl
  have hInt119 : (42893990361272421633468777076746010696310867960708931650585576983503048643281335665542777825387301705625374031369575549121577786397284490021219263921211655519574755286428377 : Int) * 1099511627776 ≤ (1414277482485 : Int) * 33347374718207527042394469464363879593535352267418431442108228578624052831700089863313505426777874167125622282189050279286792676374796049108932697260032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19783016502556215422672955497773456013692659955119322359758411651668750894908253931487786389965052713348985165936248806400792389716940951998738395988105783702274083492200448 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P02LogY) * q11EdgeS001G035082P02LogP6) / ((1 : Rat) - (q11EdgeS001G035082P02LogY ^ 2))))) + ((q11EdgeS001G035082P02LogUp - q11EdgeS001G035082P02LogDown) / q11EdgeS001G035082P02LogDown)) + ((q11EdgeS001G035082P02LogK : Rat) * L2.hi))) = N3.frac (1414277482485) 1099511627776 := root129_rup_cert (1414277482485 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G035082P02LogPositive.lo = N3.frac (1414277482483) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G035082P02LogPositive.hi = N3.frac (1414277482485) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1414277482483 : Int) * 1099511627776 = (1414277482483 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082P02LogY) * q11EdgeS001G035082P02LogP6) / ((1 : Rat) - (q11EdgeS001G035082P02LogY ^ 2))))) + ((q11EdgeS001G035082P02LogK : Rat) * L2.lo))) = q11EdgeS001G035082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1414277482485 : Int) * 1099511627776 = (1414277482485 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G035082P02LogY * q11EdgeS001G035082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P02LogY) * q11EdgeS001G035082P02LogP6) / ((1 : Rat) - (q11EdgeS001G035082P02LogY ^ 2))))) + ((q11EdgeS001G035082P02LogUp - q11EdgeS001G035082P02LogDown) / q11EdgeS001G035082P02LogDown)) + ((q11EdgeS001G035082P02LogK : Rat) * L2.hi))) = q11EdgeS001G035082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G035082P02LogValue : QI := ⟨((1414277482483 : Rat) / 1099511627776), ((1414277482485 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G035082P02LogValue_exact : logI q11EdgeS001G035082P02LogArgument = q11EdgeS001G035082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G035082P02LogArgument q11EdgeS001G035082P02LogK q11EdgeS001G035082P02LogPositive q11EdgeS001G035082P02LogValue q11EdgeS001G035082P02LogK_exact q11EdgeS001G035082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P02LogArgument = N3.frac (91091461600269064969903745419041654396781241) (25168323431725661139517896296541306025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25168323431725661139517896296541306025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25168323431725661139517896296541306024999999 rfl
  have hInt7 : (0 : Int) * 25168323431725661139517896296541306025000000 < (91091461600269064969903745419041654396781241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91091461600269064969903745419041654396781240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G035082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082P02LogPositive.lo = N3.frac (1414277482483) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G035082P02LogPositive.hi = N3.frac (1414277482485) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G035082P02LogValue.lo = N3.frac (1414277482483) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G035082P02LogValue.hi = N3.frac (1414277482485) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1414277482483 : Int) * 1099511627776 = (1414277482483 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G035082P02LogPositive.lo = q11EdgeS001G035082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1414277482485 : Int) * 1099511627776 = (1414277482485 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G035082P02LogPositive.hi = q11EdgeS001G035082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G035082P02AtanMagnitude : Rat := ((9521073970683995143829 : Rat) / 663786144050000000000)
def q11EdgeS001G035082P02AtanReduced : Rat := ((663786144050000000000 : Rat) / 9521073970683995143829)
def q11EdgeS001G035082P02AtanRatio : Rat := ((663786144050000000000 : Rat) / 9521073970683995143829)
def q11EdgeS001G035082P02AtanDown : Rat := ((9581909903 : Rat) / 137438953472)
def q11EdgeS001G035082P02AtanUp : Rat := ((76655279225 : Rat) / 1099511627776)
def q11EdgeS001G035082P02AtanIndex : Nat := 0
theorem q11EdgeS001G035082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G035082P02AtanArgument = q11EdgeS001G035082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G035082P02AtanArgument = N3.frac (9521073970683995143829) (663786144050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt5 : (0 : Int) * 663786144050000000000 ≤ (9521073970683995143829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9521073970683995143829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G035082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G035082P02AtanMagnitude = N3.frac (9521073970683995143829) (663786144050000000000) := rfl
  have hInt8 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9521073970683995143829 : Int) * 663786144050000000000 = (9521073970683995143829 : Int) * 663786144050000000000 := rfl
  have hBridge11 : q11EdgeS001G035082P02AtanArgument = q11EdgeS001G035082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G035082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G035082P02AtanMagnitude = q11EdgeS001G035082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G035082P02AtanMagnitude = N3.frac (9521073970683995143829) (663786144050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt5 : (1 : Int) * 663786144050000000000 < (9521073970683995143829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8857287826633995143828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G035082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9521073970683995143829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9521073970683995143829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 663786144050000000000 * (9521073970683995143829 : Int) = (663786144050000000000 : Int) * 1 * (9521073970683995143829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G035082P02AtanMagnitude) = N3.frac (663786144050000000000) (9521073970683995143829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G035082P02AtanReduced = N3.frac (663786144050000000000) (9521073970683995143829) := rfl
  have hInt14 : (9521073970683995143829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9521073970683995143829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (663786144050000000000 : Int) * 9521073970683995143829 = (663786144050000000000 : Int) * 9521073970683995143829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G035082P02AtanMagnitude) = q11EdgeS001G035082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G035082P02AtanIndex_exact : atIdx q11EdgeS001G035082P02AtanReduced = q11EdgeS001G035082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G035082P02AtanReduced = N3.frac (663786144050000000000) (9521073970683995143829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9521073970683995143829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9521073970683995143828 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (663786144050000000000 : Int) * 8 < (1 : Int) * 9521073970683995143829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4210784818283995143828 rfl
  have hBridge13 : q11EdgeS001G035082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G035082P02AtanIndex]
theorem q11EdgeS001G035082P02AtanRatio_exact : (q11EdgeS001G035082P02AtanReduced - (q11EdgeS001G035082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G035082P02AtanReduced * ((q11EdgeS001G035082P02AtanIndex : Rat) / 4)) = q11EdgeS001G035082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G035082P02AtanReduced = N3.frac (663786144050000000000) (9521073970683995143829) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G035082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G035082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G035082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G035082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9521073970683995143829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9521073970683995143829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((663786144050000000000 : Int) * 1 - (0 : Int) * 9521073970683995143829) * (9521073970683995143829 : Int) = (663786144050000000000 : Int) * 9521073970683995143829 * 1 := rfl
  have hBridge16 : (q11EdgeS001G035082P02AtanReduced - ((q11EdgeS001G035082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (663786144050000000000) (9521073970683995143829) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9521073970683995143829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (663786144050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9521073970683995143829 * 1 := rfl
  have hBridge22 : (q11EdgeS001G035082P02AtanReduced * ((q11EdgeS001G035082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G035082P02AtanReduced * ((q11EdgeS001G035082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9521073970683995143829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9521073970683995143829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (663786144050000000000 : Int) * 1 * (9521073970683995143829 : Int) = (663786144050000000000 : Int) * 9521073970683995143829 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082P02AtanReduced - ((q11EdgeS001G035082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082P02AtanReduced * ((q11EdgeS001G035082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (663786144050000000000) (9521073970683995143829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G035082P02AtanRatio = N3.frac (663786144050000000000) (9521073970683995143829) := rfl
  have hInt35 : (9521073970683995143829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9521073970683995143829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (663786144050000000000 : Int) * 9521073970683995143829 = (663786144050000000000 : Int) * 9521073970683995143829 := rfl
  have hBridge38 : ((q11EdgeS001G035082P02AtanReduced - ((q11EdgeS001G035082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082P02AtanReduced * ((q11EdgeS001G035082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G035082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G035082P02AtanDown_exact : rdn q11EdgeS001G035082P02AtanRatio = q11EdgeS001G035082P02AtanDown := by
  have hBridge1 : q11EdgeS001G035082P02AtanRatio = N3.frac (663786144050000000000) (9521073970683995143829) := rfl
  have hInt2 : 0 < (9521073970683995143829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (76655279224 : Int) * 9521073970683995143829 ≤ (663786144050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4429879114727964491304 rfl
  have hInt4 : (663786144050000000000 : Int) * 1099511627776 < ((76655279224 : Int)+1) * 9521073970683995143829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5091194855956030652524 rfl
  have hBridge5 : (rdn q11EdgeS001G035082P02AtanRatio) = N3.frac (76655279224) 1099511627776 := root129_rdn_cert (76655279224 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082P02AtanDown = N3.frac (9581909903) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76655279224 : Int) * 137438953472 = (9581909903 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G035082P02AtanRatio) = q11EdgeS001G035082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G035082P02AtanUp_exact : rup q11EdgeS001G035082P02AtanRatio = q11EdgeS001G035082P02AtanUp := by
  have hBridge1 : q11EdgeS001G035082P02AtanRatio = N3.frac (663786144050000000000) (9521073970683995143829) := rfl
  have hInt2 : 0 < (9521073970683995143829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((76655279225 : Int)-1) * 9521073970683995143829 < (663786144050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4429879114727964491303 rfl
  have hInt4 : (663786144050000000000 : Int) * 1099511627776 ≤ (76655279225 : Int) * 9521073970683995143829 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5091194855956030652525 rfl
  have hBridge5 : (rup q11EdgeS001G035082P02AtanRatio) = N3.frac (76655279225) 1099511627776 := root129_rup_cert (76655279225 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082P02AtanUp = N3.frac (76655279225) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76655279225 : Int) * 1099511627776 = (76655279225 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G035082P02AtanRatio) = q11EdgeS001G035082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G035082P02AtanH0 : Rat := ((8319543120785277663206548913339294614978270599553444693683307674335529282027194861050874200493011378807542588620197 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS001G035082P02AtanH1 : Rat := ((146621176656068555210749320286914138668776291268270753057231752731429270656610423019007230907 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS001G035082P02AtanH2 : Rat := ((4654655634054981258720387030801821463001382342888816593748032706170597 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS001G035082P02AtanH3 : Rat := ((35191370477500070167748878975338311103215659135 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G035082P02AtanH4 : Rat := ((206957808269761504177943 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G035082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082P02AtanP1 : Rat := ((91812997389209469409 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G035082P02AtanP2 : Rat := ((8429626489590984845924228623635306809281 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G035082P02AtanP3 : Rat := ((773949274880828076215645138161071191997304145116182766784929 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G035082P02AtanP4 : Rat := ((71058602754014030144950185673488471755935926099985566297342219242044804907736961 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G035082P02AtanP5 : Rat := ((6524103309135162962490927780047233163576811325416300842077599224390159824950447539427338789748126049 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G035082P02AtanP6 : Rat := ((598997480088559576987688544092535848554100164044252093546148578140678366167140002155771644558732465759211201283341535041 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G035082P02AtanH6_exact : hsum (-q11EdgeS001G035082P02AtanDown ^ 2) 6 0 = q11EdgeS001G035082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G035082P02AtanDown = N3.frac (9581909903) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9581909903 : Int) * (9581909903 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (91812997389209469409 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanDown) = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P02AtanDown ^ 2) = (q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanDown) := pow_two q11EdgeS001G035082P02AtanDown
  have hBridge8 : (q11EdgeS001G035082P02AtanDown ^ 2) = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P02AtanDown ^ 2)) = N3.frac (-91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G035082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G035082P02AtanH5_exact : hsum (-q11EdgeS001G035082P02AtanDown ^ 2) 5 1 = q11EdgeS001G035082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G035082P02AtanDown = N3.frac (9581909903) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9581909903 : Int) * (9581909903 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (91812997389209469409 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanDown) = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P02AtanDown ^ 2) = (q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanDown) := pow_two q11EdgeS001G035082P02AtanDown
  have hBridge8 : (q11EdgeS001G035082P02AtanDown ^ 2) = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P02AtanDown ^ 2)) = N3.frac (-91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-91812997389209469409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P02AtanDown ^ 2)) * q11EdgeS001G035082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082P02AtanDown ^ 2)) * q11EdgeS001G035082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082P02AtanDown ^ 2)) * q11EdgeS001G035082P02AtanH6)) = q11EdgeS001G035082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P02AtanDown ^ 2) 5 0 q11EdgeS001G035082P02AtanH6 q11EdgeS001G035082P02AtanH5 q11EdgeS001G035082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3772d40f008582ce : q11EdgeS001G035082P02AtanH4 = N3.frac (206957808269761504177943) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G035082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P02AtanH4_exact : hsum (-q11EdgeS001G035082P02AtanDown ^ 2) 4 2 = q11EdgeS001G035082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G035082P02AtanDown = N3.frac (9581909903) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9581909903 : Int) * (9581909903 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (91812997389209469409 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanDown) = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P02AtanDown ^ 2) = (q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanDown) := pow_two q11EdgeS001G035082P02AtanDown
  have hBridge8 : (q11EdgeS001G035082P02AtanDown ^ 2) = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P02AtanDown ^ 2)) = N3.frac (-91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P02AtanH4 = N3.frac (206957808269761504177943) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3772d40f008582ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-91812997389209469409 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-91812997389209469409 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P02AtanDown ^ 2)) * q11EdgeS001G035082P02AtanH5) = N3.frac (-91812997389209469409) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-91812997389209469409 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206957808269761504177943 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082P02AtanDown ^ 2)) * q11EdgeS001G035082P02AtanH5)) = N3.frac (206957808269761504177943) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206957808269761504177943 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206957808269761504177943 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082P02AtanDown ^ 2)) * q11EdgeS001G035082P02AtanH5)) = q11EdgeS001G035082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P02AtanDown ^ 2) 4 1 q11EdgeS001G035082P02AtanH5 q11EdgeS001G035082P02AtanH4 q11EdgeS001G035082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8044ac04b4d6c828 : q11EdgeS001G035082P02AtanH3 = N3.frac (35191370477500070167748878975338311103215659135) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G035082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P02AtanH3_exact : hsum (-q11EdgeS001G035082P02AtanDown ^ 2) 3 3 = q11EdgeS001G035082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G035082P02AtanDown = N3.frac (9581909903) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9581909903 : Int) * (9581909903 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (91812997389209469409 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanDown) = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P02AtanDown ^ 2) = (q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanDown) := pow_two q11EdgeS001G035082P02AtanDown
  have hBridge8 : (q11EdgeS001G035082P02AtanDown ^ 2) = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P02AtanDown ^ 2)) = N3.frac (-91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P02AtanH3 = N3.frac (35191370477500070167748878975338311103215659135) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_8044ac04b4d6c828
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P02AtanH4 = N3.frac (206957808269761504177943) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3772d40f008582ce
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-91812997389209469409 : Int) * (206957808269761504177943 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-19001416710348126920528395505241931751045687 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P02AtanDown ^ 2)) * q11EdgeS001G035082P02AtanH4) = N3.frac (-19001416710348126920528395505241931751045687) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-19001416710348126920528395505241931751045687 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35191370477500070167748878975338311103215659135 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082P02AtanDown ^ 2)) * q11EdgeS001G035082P02AtanH4)) = N3.frac (35191370477500070167748878975338311103215659135) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35191370477500070167748878975338311103215659135 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35191370477500070167748878975338311103215659135 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082P02AtanDown ^ 2)) * q11EdgeS001G035082P02AtanH4)) = q11EdgeS001G035082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P02AtanDown ^ 2) 3 2 q11EdgeS001G035082P02AtanH4 q11EdgeS001G035082P02AtanH3 q11EdgeS001G035082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ce967590c92111f4 : q11EdgeS001G035082P02AtanH2 = N3.frac (4654655634054981258720387030801821463001382342888816593748032706170597) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G035082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P02AtanH2_exact : hsum (-q11EdgeS001G035082P02AtanDown ^ 2) 2 4 = q11EdgeS001G035082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G035082P02AtanDown = N3.frac (9581909903) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9581909903 : Int) * (9581909903 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (91812997389209469409 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanDown) = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P02AtanDown ^ 2) = (q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanDown) := pow_two q11EdgeS001G035082P02AtanDown
  have hBridge8 : (q11EdgeS001G035082P02AtanDown ^ 2) = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P02AtanDown ^ 2)) = N3.frac (-91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P02AtanH2 = N3.frac (4654655634054981258720387030801821463001382342888816593748032706170597) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_ce967590c92111f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P02AtanH3 = N3.frac (35191370477500070167748878975338311103215659135) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_8044ac04b4d6c828
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-91812997389209469409 : Int) * (35191370477500070167748878975338311103215659135 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-3231025205773417141134666604865910241250585663267517720633553901215 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P02AtanDown ^ 2)) * q11EdgeS001G035082P02AtanH3) = N3.frac (-3231025205773417141134666604865910241250585663267517720633553901215) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-3231025205773417141134666604865910241250585663267517720633553901215 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4654655634054981258720387030801821463001382342888816593748032706170597 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082P02AtanDown ^ 2)) * q11EdgeS001G035082P02AtanH3)) = N3.frac (4654655634054981258720387030801821463001382342888816593748032706170597) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4654655634054981258720387030801821463001382342888816593748032706170597 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4654655634054981258720387030801821463001382342888816593748032706170597 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082P02AtanDown ^ 2)) * q11EdgeS001G035082P02AtanH3)) = q11EdgeS001G035082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P02AtanDown ^ 2) 2 3 q11EdgeS001G035082P02AtanH3 q11EdgeS001G035082P02AtanH2 q11EdgeS001G035082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_681a3b84494c7ce9 : q11EdgeS001G035082P02AtanH1 = N3.frac (146621176656068555210749320286914138668776291268270753057231752731429270656610423019007230907) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G035082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P02AtanH1_exact : hsum (-q11EdgeS001G035082P02AtanDown ^ 2) 1 5 = q11EdgeS001G035082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G035082P02AtanDown = N3.frac (9581909903) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9581909903 : Int) * (9581909903 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (91812997389209469409 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanDown) = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P02AtanDown ^ 2) = (q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanDown) := pow_two q11EdgeS001G035082P02AtanDown
  have hBridge8 : (q11EdgeS001G035082P02AtanDown ^ 2) = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P02AtanDown ^ 2)) = N3.frac (-91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P02AtanH1 = N3.frac (146621176656068555210749320286914138668776291268270753057231752731429270656610423019007230907) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_681a3b84494c7ce9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P02AtanH2 = N3.frac (4654655634054981258720387030801821463001382342888816593748032706170597) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_ce967590c92111f4
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-91812997389209469409 : Int) * (4654655634054981258720387030801821463001382342888816593748032706170597 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-427357885577159141754102845137847332126583399489020035564635956340129420055445458606767173 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P02AtanDown ^ 2)) * q11EdgeS001G035082P02AtanH2) = N3.frac (-427357885577159141754102845137847332126583399489020035564635956340129420055445458606767173) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-427357885577159141754102845137847332126583399489020035564635956340129420055445458606767173 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146621176656068555210749320286914138668776291268270753057231752731429270656610423019007230907 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082P02AtanDown ^ 2)) * q11EdgeS001G035082P02AtanH2)) = N3.frac (146621176656068555210749320286914138668776291268270753057231752731429270656610423019007230907) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146621176656068555210749320286914138668776291268270753057231752731429270656610423019007230907 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146621176656068555210749320286914138668776291268270753057231752731429270656610423019007230907 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082P02AtanDown ^ 2)) * q11EdgeS001G035082P02AtanH2)) = q11EdgeS001G035082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P02AtanDown ^ 2) 1 4 q11EdgeS001G035082P02AtanH2 q11EdgeS001G035082P02AtanH1 q11EdgeS001G035082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_76a7c4713f257dfe : q11EdgeS001G035082P02AtanH0 = N3.frac (8319543120785277663206548913339294614978270599553444693683307674335529282027194861050874200493011378807542588620197) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G035082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P02AtanH0_exact : hsum (-q11EdgeS001G035082P02AtanDown ^ 2) 0 6 = q11EdgeS001G035082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G035082P02AtanDown = N3.frac (9581909903) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9581909903 : Int) * (9581909903 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (91812997389209469409 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanDown) = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P02AtanDown ^ 2) = (q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanDown) := pow_two q11EdgeS001G035082P02AtanDown
  have hBridge8 : (q11EdgeS001G035082P02AtanDown ^ 2) = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P02AtanDown ^ 2)) = N3.frac (-91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P02AtanH0 = N3.frac (8319543120785277663206548913339294614978270599553444693683307674335529282027194861050874200493011378807542588620197) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_76a7c4713f257dfe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P02AtanH1 = N3.frac (146621176656068555210749320286914138668776291268270753057231752731429270656610423019007230907) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_681a3b84494c7ce9
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-91812997389209469409 : Int) * (146621176656068555210749320286914138668776291268270753057231752731429270656610423019007230907 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-13461729709526442661790560964759452075031193181099538765473859216193492523454233709284037615889542542247815823963 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P02AtanDown ^ 2)) * q11EdgeS001G035082P02AtanH1) = N3.frac (-13461729709526442661790560964759452075031193181099538765473859216193492523454233709284037615889542542247815823963) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-13461729709526442661790560964759452075031193181099538765473859216193492523454233709284037615889542542247815823963 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8319543120785277663206548913339294614978270599553444693683307674335529282027194861050874200493011378807542588620197 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082P02AtanDown ^ 2)) * q11EdgeS001G035082P02AtanH1)) = N3.frac (8319543120785277663206548913339294614978270599553444693683307674335529282027194861050874200493011378807542588620197) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8319543120785277663206548913339294614978270599553444693683307674335529282027194861050874200493011378807542588620197 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8319543120785277663206548913339294614978270599553444693683307674335529282027194861050874200493011378807542588620197 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082P02AtanDown ^ 2)) * q11EdgeS001G035082P02AtanH1)) = q11EdgeS001G035082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P02AtanDown ^ 2) 0 5 q11EdgeS001G035082P02AtanH1 q11EdgeS001G035082P02AtanH0 q11EdgeS001G035082P02AtanH1_exact hBridge33
theorem q11EdgeS001G035082P02AtanP0_exact : (q11EdgeS001G035082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G035082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G035082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5ef852a19e515389 : q11EdgeS001G035082P02AtanP1 = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G035082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P02AtanP1_exact : (q11EdgeS001G035082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G035082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G035082P02AtanP1 = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5ef852a19e515389
  have hBridge2 : q11EdgeS001G035082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082P02AtanDown = N3.frac (9581909903) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9581909903 : Int) * (9581909903 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (91812997389209469409 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanDown) = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P02AtanDown ^ 2) = (q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanDown) := pow_two q11EdgeS001G035082P02AtanDown
  have hBridge10 : (q11EdgeS001G035082P02AtanDown ^ 2) = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (91812997389209469409 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (91812997389209469409 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P02AtanP0 * (q11EdgeS001G035082P02AtanDown ^ 2)) = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91812997389209469409 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (91812997389209469409 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P02AtanP0 * (q11EdgeS001G035082P02AtanDown ^ 2)) = q11EdgeS001G035082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P02AtanDown ^ 2) 0 q11EdgeS001G035082P02AtanP0 q11EdgeS001G035082P02AtanP1 q11EdgeS001G035082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2f38209dd5d942f2 : q11EdgeS001G035082P02AtanP2 = N3.frac (8429626489590984845924228623635306809281) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G035082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P02AtanP2_exact : (q11EdgeS001G035082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G035082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G035082P02AtanP2 = N3.frac (8429626489590984845924228623635306809281) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2f38209dd5d942f2
  have hBridge2 : q11EdgeS001G035082P02AtanP1 = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5ef852a19e515389
  have hBridge3 : q11EdgeS001G035082P02AtanDown = N3.frac (9581909903) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9581909903 : Int) * (9581909903 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (91812997389209469409 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanDown) = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P02AtanDown ^ 2) = (q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanDown) := pow_two q11EdgeS001G035082P02AtanDown
  have hBridge10 : (q11EdgeS001G035082P02AtanDown ^ 2) = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91812997389209469409 : Int) * (91812997389209469409 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (8429626489590984845924228623635306809281 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P02AtanP1 * (q11EdgeS001G035082P02AtanDown ^ 2)) = N3.frac (8429626489590984845924228623635306809281) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8429626489590984845924228623635306809281 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (8429626489590984845924228623635306809281 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P02AtanP1 * (q11EdgeS001G035082P02AtanDown ^ 2)) = q11EdgeS001G035082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P02AtanDown ^ 2) 1 q11EdgeS001G035082P02AtanP1 q11EdgeS001G035082P02AtanP2 q11EdgeS001G035082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_79a9072c4fd52b8f : q11EdgeS001G035082P02AtanP3 = N3.frac (773949274880828076215645138161071191997304145116182766784929) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G035082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P02AtanP3_exact : (q11EdgeS001G035082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G035082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G035082P02AtanP3 = N3.frac (773949274880828076215645138161071191997304145116182766784929) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_79a9072c4fd52b8f
  have hBridge2 : q11EdgeS001G035082P02AtanP2 = N3.frac (8429626489590984845924228623635306809281) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2f38209dd5d942f2
  have hBridge3 : q11EdgeS001G035082P02AtanDown = N3.frac (9581909903) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9581909903 : Int) * (9581909903 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (91812997389209469409 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanDown) = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P02AtanDown ^ 2) = (q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanDown) := pow_two q11EdgeS001G035082P02AtanDown
  have hBridge10 : (q11EdgeS001G035082P02AtanDown ^ 2) = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8429626489590984845924228623635306809281 : Int) * (91812997389209469409 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (773949274880828076215645138161071191997304145116182766784929 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P02AtanP2 * (q11EdgeS001G035082P02AtanDown ^ 2)) = N3.frac (773949274880828076215645138161071191997304145116182766784929) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (773949274880828076215645138161071191997304145116182766784929 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (773949274880828076215645138161071191997304145116182766784929 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P02AtanP2 * (q11EdgeS001G035082P02AtanDown ^ 2)) = q11EdgeS001G035082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P02AtanDown ^ 2) 2 q11EdgeS001G035082P02AtanP2 q11EdgeS001G035082P02AtanP3 q11EdgeS001G035082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1ce180098d7c45e2 : q11EdgeS001G035082P02AtanP4 = N3.frac (71058602754014030144950185673488471755935926099985566297342219242044804907736961) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G035082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P02AtanP4_exact : (q11EdgeS001G035082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G035082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G035082P02AtanP4 = N3.frac (71058602754014030144950185673488471755935926099985566297342219242044804907736961) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_1ce180098d7c45e2
  have hBridge2 : q11EdgeS001G035082P02AtanP3 = N3.frac (773949274880828076215645138161071191997304145116182766784929) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_79a9072c4fd52b8f
  have hBridge3 : q11EdgeS001G035082P02AtanDown = N3.frac (9581909903) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9581909903 : Int) * (9581909903 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (91812997389209469409 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanDown) = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P02AtanDown ^ 2) = (q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanDown) := pow_two q11EdgeS001G035082P02AtanDown
  have hBridge10 : (q11EdgeS001G035082P02AtanDown ^ 2) = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (773949274880828076215645138161071191997304145116182766784929 : Int) * (91812997389209469409 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (71058602754014030144950185673488471755935926099985566297342219242044804907736961 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P02AtanP3 * (q11EdgeS001G035082P02AtanDown ^ 2)) = N3.frac (71058602754014030144950185673488471755935926099985566297342219242044804907736961) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71058602754014030144950185673488471755935926099985566297342219242044804907736961 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (71058602754014030144950185673488471755935926099985566297342219242044804907736961 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P02AtanP3 * (q11EdgeS001G035082P02AtanDown ^ 2)) = q11EdgeS001G035082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P02AtanDown ^ 2) 3 q11EdgeS001G035082P02AtanP3 q11EdgeS001G035082P02AtanP4 q11EdgeS001G035082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1e2b0ead734749f1 : q11EdgeS001G035082P02AtanP5 = N3.frac (6524103309135162962490927780047233163576811325416300842077599224390159824950447539427338789748126049) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G035082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P02AtanP5_exact : (q11EdgeS001G035082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G035082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G035082P02AtanP5 = N3.frac (6524103309135162962490927780047233163576811325416300842077599224390159824950447539427338789748126049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1e2b0ead734749f1
  have hBridge2 : q11EdgeS001G035082P02AtanP4 = N3.frac (71058602754014030144950185673488471755935926099985566297342219242044804907736961) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_1ce180098d7c45e2
  have hBridge3 : q11EdgeS001G035082P02AtanDown = N3.frac (9581909903) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9581909903 : Int) * (9581909903 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (91812997389209469409 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanDown) = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P02AtanDown ^ 2) = (q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanDown) := pow_two q11EdgeS001G035082P02AtanDown
  have hBridge10 : (q11EdgeS001G035082P02AtanDown ^ 2) = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71058602754014030144950185673488471755935926099985566297342219242044804907736961 : Int) * (91812997389209469409 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (6524103309135162962490927780047233163576811325416300842077599224390159824950447539427338789748126049 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P02AtanP4 * (q11EdgeS001G035082P02AtanDown ^ 2)) = N3.frac (6524103309135162962490927780047233163576811325416300842077599224390159824950447539427338789748126049) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6524103309135162962490927780047233163576811325416300842077599224390159824950447539427338789748126049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (6524103309135162962490927780047233163576811325416300842077599224390159824950447539427338789748126049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P02AtanP4 * (q11EdgeS001G035082P02AtanDown ^ 2)) = q11EdgeS001G035082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P02AtanDown ^ 2) 4 q11EdgeS001G035082P02AtanP4 q11EdgeS001G035082P02AtanP5 q11EdgeS001G035082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_05a6dc7e6df32378 : q11EdgeS001G035082P02AtanP6 = N3.frac (598997480088559576987688544092535848554100164044252093546148578140678366167140002155771644558732465759211201283341535041) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G035082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P02AtanP6_exact : (q11EdgeS001G035082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G035082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G035082P02AtanP6 = N3.frac (598997480088559576987688544092535848554100164044252093546148578140678366167140002155771644558732465759211201283341535041) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_05a6dc7e6df32378
  have hBridge2 : q11EdgeS001G035082P02AtanP5 = N3.frac (6524103309135162962490927780047233163576811325416300842077599224390159824950447539427338789748126049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1e2b0ead734749f1
  have hBridge3 : q11EdgeS001G035082P02AtanDown = N3.frac (9581909903) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9581909903 : Int) * (9581909903 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (91812997389209469409 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanDown) = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P02AtanDown ^ 2) = (q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanDown) := pow_two q11EdgeS001G035082P02AtanDown
  have hBridge10 : (q11EdgeS001G035082P02AtanDown ^ 2) = N3.frac (91812997389209469409) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6524103309135162962490927780047233163576811325416300842077599224390159824950447539427338789748126049 : Int) * (91812997389209469409 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (598997480088559576987688544092535848554100164044252093546148578140678366167140002155771644558732465759211201283341535041 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P02AtanP5 * (q11EdgeS001G035082P02AtanDown ^ 2)) = N3.frac (598997480088559576987688544092535848554100164044252093546148578140678366167140002155771644558732465759211201283341535041) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (598997480088559576987688544092535848554100164044252093546148578140678366167140002155771644558732465759211201283341535041 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (598997480088559576987688544092535848554100164044252093546148578140678366167140002155771644558732465759211201283341535041 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P02AtanP5 * (q11EdgeS001G035082P02AtanDown ^ 2)) = q11EdgeS001G035082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P02AtanDown ^ 2) 5 q11EdgeS001G035082P02AtanP5 q11EdgeS001G035082P02AtanP6 q11EdgeS001G035082P02AtanP5_exact hBridge19
def q11EdgeS001G035082P02AtanSeries : QI := ⟨((19575577878270426139259822495650902686474083682104879019051896112327131091644966091597772150221632076896999222676219977832323349790426152978802888377 : Rat) / (45045 * 2 ^ 481)), ((19575577878526250682520419252424399349034645061862961568230708252288011272974056415884937903516468599944433638825916992962494210382949505837566177607 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G035082P02AtanShifted : QI := ⟨((19575577878270426139259822495650902686474083682104879019051896112327131091644966091597772150221632076896999222676219977832323349790426152978802888377 : Rat) / (45045 * 2 ^ 481)), ((19575577878526250682520419252424399349034645061862961568230708252288011272974056415884937903516468599944433638825916992962494210382949505837566177607 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G035082P02AtanPositive : QI := ⟨((8052683886847378685411692302646366482199942844058578236734075533551753130725482858394191758759553748879228843592346259381737472359384450957967485870937912311450389 : Rat) / (859165191650390625 * 2 ^ 481)), ((8052683886852258151366793094410880172446265511217056292909369802604722423103595605143123919195157843320273198990040789364096689082181100245039053976153660299506923 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS001G035082P02AtanValue : QI := ⟨((1650577381353 : Rat) / 1099511627776), ((1650577381355 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6f930589f4c1c311 : q11EdgeS001G035082P02AtanSeries.lo = N3.frac (19575577878270426139259822495650902686474083682104879019051896112327131091644966091597772150221632076896999222676219977832323349790426152978802888377) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G035082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc2259397339a011 : q11EdgeS001G035082P02AtanSeries.hi = N3.frac (19575577878526250682520419252424399349034645061862961568230708252288011272974056415884937903516468599944433638825916992962494210382949505837566177607) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G035082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P02AtanSeries_exact : atser q11EdgeS001G035082P02AtanRatio = q11EdgeS001G035082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G035082P02AtanRatio q11EdgeS001G035082P02AtanDown q11EdgeS001G035082P02AtanUp q11EdgeS001G035082P02AtanH0 q11EdgeS001G035082P02AtanP6 q11EdgeS001G035082P02AtanSeries
    q11EdgeS001G035082P02AtanDown_exact q11EdgeS001G035082P02AtanUp_exact q11EdgeS001G035082P02AtanH0_exact q11EdgeS001G035082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P02AtanDown = N3.frac (9581909903) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G035082P02AtanUp = N3.frac (76655279225) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G035082P02AtanH0 = N3.frac (8319543120785277663206548913339294614978270599553444693683307674335529282027194861050874200493011378807542588620197) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_76a7c4713f257dfe
  have hBridge7 : q11EdgeS001G035082P02AtanP6 = N3.frac (598997480088559576987688544092535848554100164044252093546148578140678366167140002155771644558732465759211201283341535041) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_05a6dc7e6df32378
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (9581909903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9581909903 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G035082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (9581909903 : Int) * (8319543120785277663206548913339294614978270599553444693683307674335529282027194861050874200493011378807542588620197 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (79717112617487977177683529767179675870294863187674899088166887350511506972202858354414080488511193212887676660994120740110891 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanH0) = N3.frac (79717112617487977177683529767179675870294863187674899088166887350511506972202858354414080488511193212887676660994120740110891) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9581909903 : Int) * (598997480088559576987688544092535848554100164044252093546148578140678366167140002155771644558732465759211201283341535041 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (5739539886332614327743823769719921395643040593109543665378323448395535363914778939843829669603914678785794223045376563540579411023 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanP6) = N3.frac (5739539886332614327743823769719921395643040593109543665378323448395535363914778939843829669603914678785794223045376563540579411023) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5739539886332614327743823769719921395643040593109543665378323448395535363914778939843829669603914678785794223045376563540579411023 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (5739539886332614327743823769719921395643040593109543665378323448395535363914778939843829669603914678785794223045376563540579411023 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanP6) / (13 : Rat)) = N3.frac (5739539886332614327743823769719921395643040593109543665378323448395535363914778939843829669603914678785794223045376563540579411023) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((79717112617487977177683529767179675870294863187674899088166887350511506972202858354414080488511193212887676660994120740110891 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (5739539886332614327743823769719921395643040593109543665378323448395535363914778939843829669603914678785794223045376563540579411023 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (19575577878270426139259822495650902686474083682104879019051896112327131091644966091597772150221632076896999222676219977832323349790426152978802888377 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanH0) - ((q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanP6) / (13 : Rat))) = N3.frac (19575577878270426139259822495650902686474083682104879019051896112327131091644966091597772150221632076896999222676219977832323349790426152978802888377) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((79717112617487977177683529767179675870294863187674899088166887350511506972202858354414080488511193212887676660994120740110891 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (5739539886332614327743823769719921395643040593109543665378323448395535363914778939843829669603914678785794223045376563540579411023 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (19575577878270465914271234780668193951172807841160150825323206361464732163426463472657844079639685194636609577804943963386289054250011489194121277767 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanH0) + ((q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanP6) / (13 : Rat))) = N3.frac (19575577878270465914271234780668193951172807841160150825323206361464732163426463472657844079639685194636609577804943963386289054250011489194121277767) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((76655279225 : Int) * 137438953472 - (9581909903 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G035082P02AtanUp - q11EdgeS001G035082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((19575577878270465914271234780668193951172807841160150825323206361464732163426463472657844079639685194636609577804943963386289054250011489194121277767 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (19575577878526250682520419252424399349034645061862961568230708252288011272974056415884937903516468599944433638825916992962494210382949505837566177607 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanH0) + ((q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G035082P02AtanUp - q11EdgeS001G035082P02AtanDown)) = N3.frac (19575577878526250682520419252424399349034645061862961568230708252288011272974056415884937903516468599944433638825916992962494210382949505837566177607) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G035082P02AtanSeries.lo = N3.frac (19575577878270426139259822495650902686474083682104879019051896112327131091644966091597772150221632076896999222676219977832323349790426152978802888377) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6f930589f4c1c311
  have hBridge52 : q11EdgeS001G035082P02AtanSeries.hi = N3.frac (19575577878526250682520419252424399349034645061862961568230708252288011272974056415884937903516468599944433638825916992962494210382949505837566177607) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fc2259397339a011
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (19575577878270426139259822495650902686474083682104879019051896112327131091644966091597772150221632076896999222676219977832323349790426152978802888377 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (19575577878270426139259822495650902686474083682104879019051896112327131091644966091597772150221632076896999222676219977832323349790426152978802888377 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanH0) - ((q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanP6) / (13 : Rat))) = q11EdgeS001G035082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (19575577878526250682520419252424399349034645061862961568230708252288011272974056415884937903516468599944433638825916992962494210382949505837566177607 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (19575577878526250682520419252424399349034645061862961568230708252288011272974056415884937903516468599944433638825916992962494210382949505837566177607 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanH0) + ((q11EdgeS001G035082P02AtanDown * q11EdgeS001G035082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G035082P02AtanUp - q11EdgeS001G035082P02AtanDown)) = q11EdgeS001G035082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_718f6126c644569e : q11EdgeS001G035082P02AtanShifted.lo = N3.frac (19575577878270426139259822495650902686474083682104879019051896112327131091644966091597772150221632076896999222676219977832323349790426152978802888377) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G035082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_048d7dca16d8e6ca : q11EdgeS001G035082P02AtanShifted.hi = N3.frac (19575577878526250682520419252424399349034645061862961568230708252288011272974056415884937903516468599944433638825916992962494210382949505837566177607) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G035082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P02AtanShifted_exact : atanS q11EdgeS001G035082P02AtanReduced = q11EdgeS001G035082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G035082P02AtanReduced q11EdgeS001G035082P02AtanRatio q11EdgeS001G035082P02AtanIndex q11EdgeS001G035082P02AtanSeries q11EdgeS001G035082P02AtanShifted
    q11EdgeS001G035082P02AtanIndex_exact q11EdgeS001G035082P02AtanRatio_exact q11EdgeS001G035082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P02AtanSeries.lo = N3.frac (19575577878270426139259822495650902686474083682104879019051896112327131091644966091597772150221632076896999222676219977832323349790426152978802888377) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6f930589f4c1c311
  have hBridge5 : q11EdgeS001G035082P02AtanSeries.hi = N3.frac (19575577878526250682520419252424399349034645061862961568230708252288011272974056415884937903516468599944433638825916992962494210382949505837566177607) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fc2259397339a011
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (19575577878270426139259822495650902686474083682104879019051896112327131091644966091597772150221632076896999222676219977832323349790426152978802888377 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (19575577878270426139259822495650902686474083682104879019051896112327131091644966091597772150221632076896999222676219977832323349790426152978802888377 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G035082P02AtanSeries.lo) = N3.frac (19575577878270426139259822495650902686474083682104879019051896112327131091644966091597772150221632076896999222676219977832323349790426152978802888377) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (19575577878526250682520419252424399349034645061862961568230708252288011272974056415884937903516468599944433638825916992962494210382949505837566177607 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (19575577878526250682520419252424399349034645061862961568230708252288011272974056415884937903516468599944433638825916992962494210382949505837566177607 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G035082P02AtanSeries.hi) = N3.frac (19575577878526250682520419252424399349034645061862961568230708252288011272974056415884937903516468599944433638825916992962494210382949505837566177607) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G035082P02AtanShifted.lo = N3.frac (19575577878270426139259822495650902686474083682104879019051896112327131091644966091597772150221632076896999222676219977832323349790426152978802888377) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_718f6126c644569e
  have hBridge17 : q11EdgeS001G035082P02AtanShifted.hi = N3.frac (19575577878526250682520419252424399349034645061862961568230708252288011272974056415884937903516468599944433638825916992962494210382949505837566177607) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_048d7dca16d8e6ca
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (19575577878270426139259822495650902686474083682104879019051896112327131091644966091597772150221632076896999222676219977832323349790426152978802888377 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (19575577878270426139259822495650902686474083682104879019051896112327131091644966091597772150221632076896999222676219977832323349790426152978802888377 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G035082P02AtanSeries.lo) = q11EdgeS001G035082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (19575577878526250682520419252424399349034645061862961568230708252288011272974056415884937903516468599944433638825916992962494210382949505837566177607 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (19575577878526250682520419252424399349034645061862961568230708252288011272974056415884937903516468599944433638825916992962494210382949505837566177607 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G035082P02AtanSeries.hi) = q11EdgeS001G035082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G035082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ec321311be9df60c : q11EdgeS001G035082P02AtanPositive.lo = N3.frac (8052683886847378685411692302646366482199942844058578236734075533551753130725482858394191758759553748879228843592346259381737472359384450957967485870937912311450389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G035082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0699f891e48838aa : q11EdgeS001G035082P02AtanPositive.hi = N3.frac (8052683886852258151366793094410880172446265511217056292909369802604722423103595605143123919195157843320273198990040789364096689082181100245039053976153660299506923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G035082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P02AtanPositive_exact : atanP q11EdgeS001G035082P02AtanMagnitude = q11EdgeS001G035082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G035082P02AtanMagnitude q11EdgeS001G035082P02AtanReduced q11EdgeS001G035082P02AtanShifted q11EdgeS001G035082P02AtanPositive
    q11EdgeS001G035082P02AtanReduced_exact q11EdgeS001G035082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P02AtanMagnitude = N3.frac (9521073970683995143829) (663786144050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt7 : (1 : Int) * 663786144050000000000 < (9521073970683995143829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8857287826633995143828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G035082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G035082P02AtanShifted.lo = N3.frac (19575577878270426139259822495650902686474083682104879019051896112327131091644966091597772150221632076896999222676219977832323349790426152978802888377) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_718f6126c644569e
  have hBridge24 : q11EdgeS001G035082P02AtanShifted.hi = N3.frac (19575577878526250682520419252424399349034645061862961568230708252288011272974056415884937903516468599944433638825916992962494210382949505837566177607) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_048d7dca16d8e6ca
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (19575577878526250682520419252424399349034645061862961568230708252288011272974056415884937903516468599944433638825916992962494210382949505837566177607 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8052683886847378685411692302646366482199942844058578236734075533551753130725482858394191758759553748879228843592346259381737472359384450957967485870937912311450389 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082P02AtanShifted.hi) = N3.frac (8052683886847378685411692302646366482199942844058578236734075533551753130725482858394191758759553748879228843592346259381737472359384450957967485870937912311450389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (19575577878270426139259822495650902686474083682104879019051896112327131091644966091597772150221632076896999222676219977832323349790426152978802888377 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8052683886852258151366793094410880172446265511217056292909369802604722423103595605143123919195157843320273198990040789364096689082181100245039053976153660299506923 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082P02AtanShifted.lo) = N3.frac (8052683886852258151366793094410880172446265511217056292909369802604722423103595605143123919195157843320273198990040789364096689082181100245039053976153660299506923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G035082P02AtanPositive.lo = N3.frac (8052683886847378685411692302646366482199942844058578236734075533551753130725482858394191758759553748879228843592346259381737472359384450957967485870937912311450389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ec321311be9df60c
  have hBridge46 : q11EdgeS001G035082P02AtanPositive.hi = N3.frac (8052683886852258151366793094410880172446265511217056292909369802604722423103595605143123919195157843320273198990040789364096689082181100245039053976153660299506923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0699f891e48838aa
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8052683886847378685411692302646366482199942844058578236734075533551753130725482858394191758759553748879228843592346259381737472359384450957967485870937912311450389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8052683886847378685411692302646366482199942844058578236734075533551753130725482858394191758759553748879228843592346259381737472359384450957967485870937912311450389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082P02AtanShifted.hi) = q11EdgeS001G035082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8052683886852258151366793094410880172446265511217056292909369802604722423103595605143123919195157843320273198990040789364096689082181100245039053976153660299506923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8052683886852258151366793094410880172446265511217056292909369802604722423103595605143123919195157843320273198990040789364096689082181100245039053976153660299506923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082P02AtanShifted.lo) = q11EdgeS001G035082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G035082P02AtanValue_exact : atanI q11EdgeS001G035082P02AtanArgument = q11EdgeS001G035082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G035082P02AtanArgument q11EdgeS001G035082P02AtanMagnitude q11EdgeS001G035082P02AtanPositive q11EdgeS001G035082P02AtanValue
    q11EdgeS001G035082P02AtanMagnitude_exact q11EdgeS001G035082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P02AtanArgument = N3.frac (9521073970683995143829) (663786144050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt7 : (0 : Int) * 663786144050000000000 ≤ (9521073970683995143829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9521073970683995143829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G035082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082P02AtanPositive.lo = N3.frac (8052683886847378685411692302646366482199942844058578236734075533551753130725482858394191758759553748879228843592346259381737472359384450957967485870937912311450389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ec321311be9df60c
  have hBridge10 : q11EdgeS001G035082P02AtanPositive.hi = N3.frac (8052683886852258151366793094410880172446265511217056292909369802604722423103595605143123919195157843320273198990040789364096689082181100245039053976153660299506923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0699f891e48838aa
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1650577381353 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8052683886847378685411692302646366482199942844058578236734075533551753130725482858394191758759553748879228843592346259381737472359384450957967485870937912311450389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 439639658189318073950592948428899248922127585233923552734321763086230800498398926442060931044641079352153234407909055253856261966754788623874617393967892858404864 rfl
  have hInt13 : (8052683886847378685411692302646366482199942844058578236734075533551753130725482858394191758759553748879228843592346259381737472359384450957967485870937912311450389 : Int) * 1099511627776 < ((1650577381353 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4924555724843819059174103676938577261791281965865610500703892548373305560247463742866379789036497372830403074810068900691176012831582797268682182606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS001G035082P02AtanPositive.lo) = N3.frac (1650577381353) 1099511627776 := root129_rdn_cert (1650577381353 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1650577381355 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8052683886852258151366793094410880172446265511217056292909369802604722423103595605143123919195157843320273198990040789364096689082181100245039053976153660299506923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 440473830126627023972759158832312903752782138208560061530476080428310692525387967481063315726614695905361423704950042947328011835066962305928923411404597911093247 rfl
  have hInt17 : (8052683886852258151366793094410880172446265511217056292909369802604722423103595605143123919195157843320273198990040789364096689082181100245039053976153660299506923 : Int) * 1099511627776 ≤ (1650577381355 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4923721552906510109151937466535163606960627412890973991907738231031225668220474701827377404354523756277194885513027912997704262963270623586627876588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS001G035082P02AtanPositive.hi) = N3.frac (1650577381355) 1099511627776 := root129_rup_cert (1650577381355 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G035082P02AtanValue.lo = N3.frac (1650577381353) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G035082P02AtanValue.hi = N3.frac (1650577381355) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1650577381353 : Int) * 1099511627776 = (1650577381353 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G035082P02AtanPositive.lo) = q11EdgeS001G035082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1650577381355 : Int) * 1099511627776 = (1650577381355 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G035082P02AtanPositive.hi) = q11EdgeS001G035082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G035082P02 : EV := ⟨⟨((-65783435677 : Rat) / 137438953472), ((-526267485413 : Rat) / 1099511627776)⟩, ⟨((1414277482483 : Rat) / 2199023255552), ((1414277482485 : Rat) / 2199023255552)⟩, ⟨((1650577381353 : Rat) / 1099511627776), ((1650577381355 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G035082P02AtU_exact : edge q11EdgeS001G035082P02U q11EdgeS001G035082Y = q11EdgeS001G035082P02 := by
  refine q11Edge082_exact q11EdgeS001G035082P02U q11EdgeS001G035082Y q11EdgeS001G035082P02LogArgument q11EdgeS001G035082P02AtanArgument q11EdgeS001G035082P02LogValue q11EdgeS001G035082P02AtanValue q11EdgeS001G035082P02
    q11EdgeS001G035082P02LogArgument_exact q11EdgeS001G035082P02AtanArgument_exact q11EdgeS001G035082P02LogValue_exact q11EdgeS001G035082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P02U = N3.frac (9521073970683995143829) (5016804105376814605000) := rfl
  have hBridge5 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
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
  have hInt17 : 0 < (5016804105376814605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5016804105376814604999 rfl
  have hInt18 : (0 : Int) * 5016804105376814605000 ≤ (9521073970683995143829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9521073970683995143829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G035082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003360821075362921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003360821075362920 rfl
  have hInt22 : (0 : Int) * 1003360821075362921 ≤ (132757228810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132757228810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G035082P02LogValue.lo = N3.frac (1414277482483) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G035082P02LogValue.hi = N3.frac (1414277482485) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1414277482483 : Int) * (2199023255552 : Int) = (1414277482483 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P02LogValue.lo) = N3.frac (1414277482483) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1414277482485 : Int) * (2199023255552 : Int) = (1414277482485 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P02LogValue.hi) = N3.frac (1414277482485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G035082P02AtanValue.lo = N3.frac (1650577381353) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G035082P02AtanValue.hi = N3.frac (1650577381355) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1414277482483 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-784745773069 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P02LogValue.lo) - (1 : Rat)) = N3.frac (-784745773069) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11032068896272361720386640936960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9521073970683995143829 : Int) * (-784745773069 : Int) * (11032068896272361720386640936960000 : Int) = (-7471622553571545211849530449741201 : Int) * 5016804105376814605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7471622553571545211849530449741201) (11032068896272361720386640936960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (132757228810000000 : Int) * (1650577381353 : Int) * (8618803825212782594052063232 : Int) = (1711922492850709752968203125 : Int) * 1003360821075362921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G035082Y * q11EdgeS001G035082P02AtanValue.lo) = N3.frac (1711922492850709752968203125) (8618803825212782594052063232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11032068896272361720386640936960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11032068896272361720386640936960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7471622553571545211849530449741201 : Int) * 8618803825212782594052063232 + (1711922492850709752968203125 : Int) * 11032068896272361720386640936960000) * (11032068896272361720386640936960000 : Int) = (-5280361762722636728050230449741201 : Int) * 11032068896272361720386640936960000 * 8618803825212782594052063232 := rfl
  have hBridge57 : ((q11EdgeS001G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P02AtanValue.lo)) = N3.frac (-5280361762722636728050230449741201) (11032068896272361720386640936960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1414277482485 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-784745773067 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P02LogValue.hi) - (1 : Rat)) = N3.frac (-784745773067) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11032068896272361720386640936960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9521073970683995143829 : Int) * (-784745773067 : Int) * (11032068896272361720386640936960000 : Int) = (-7471622553552503063908162459453543 : Int) * 5016804105376814605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P02LogValue.hi) - (1 : Rat))) = N3.frac (-7471622553552503063908162459453543) (11032068896272361720386640936960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (132757228810000000 : Int) * (1650577381355 : Int) * (8618803825212782594052063232 : Int) = (1711922492852784084668359375 : Int) * 1003360821075362921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G035082Y * q11EdgeS001G035082P02AtanValue.hi) = N3.frac (1711922492852784084668359375) (8618803825212782594052063232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11032068896272361720386640936960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11032068896272361720386640936960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7471622553552503063908162459453543 : Int) * 8618803825212782594052063232 + (1711922492852784084668359375 : Int) * 11032068896272361720386640936960000) * (11032068896272361720386640936960000 : Int) = (-5280361762700939435532662459453543 : Int) * 11032068896272361720386640936960000 * 8618803825212782594052063232 := rfl
  have hBridge77 : ((q11EdgeS001G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P02AtanValue.hi)) = N3.frac (-5280361762700939435532662459453543) (11032068896272361720386640936960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11032068896272361720386640936960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-526267485416 : Int) * 11032068896272361720386640936960000 ≤ (-5280361762722636728050230449741201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7351986221708685956905932161024 rfl
  have hInt80 : (-5280361762722636728050230449741201 : Int) * 1099511627776 < ((-526267485416 : Int)+1) * 11032068896272361720386640936960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11024716910050653034429735004798975 rfl
  have hBridge81 : (rdn ((q11EdgeS001G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P02AtanValue.lo))) = N3.frac (-526267485416) 1099511627776 := root129_rdn_cert (-526267485416 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11032068896272361720386640936960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-526267485413 : Int)-1) * 11032068896272361720386640936960000 < (-5280361762700939435532662459453543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1799639608000191323119430121029631 rfl
  have hInt84 : (-5280361762700939435532662459453543 : Int) * 1099511627776 ≤ (-526267485413 : Int) * 11032068896272361720386640936960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9232429288272170397267210815930368 rfl
  have hBridge85 : (rup ((q11EdgeS001G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P02AtanValue.hi))) = N3.frac (-526267485413) 1099511627776 := root129_rup_cert (-526267485413 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G035082P02.g.lo = N3.frac (-65783435677) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-526267485416 : Int) * 137438953472 = (-65783435677 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P02AtanValue.lo))) = q11EdgeS001G035082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G035082P02.g.hi = N3.frac (-526267485413) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-526267485413 : Int) * 1099511627776 = (-526267485413 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P02AtanValue.hi))) = q11EdgeS001G035082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G035082P02.l.lo = N3.frac (1414277482483) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1414277482483 : Int) * 2199023255552 = (1414277482483 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P02LogValue.lo) = q11EdgeS001G035082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G035082P02.l.hi = N3.frac (1414277482485) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1414277482485 : Int) * 2199023255552 = (1414277482485 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P02LogValue.hi) = q11EdgeS001G035082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G035082P02.a.lo = N3.frac (1650577381353) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1650577381353 : Int) * 1099511627776 = (1650577381353 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G035082P02AtanValue.lo = q11EdgeS001G035082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G035082P02.a.hi = N3.frac (1650577381355) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1650577381355 : Int) * 1099511627776 = (1650577381355 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G035082P02AtanValue.hi = q11EdgeS001G035082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G035082P02_exact : edge (q11EdgeS001G035082X - pinnedEdge 2) q11EdgeS001G035082Y = q11EdgeS001G035082P02 := by
  rw [q11EdgeS001G035082P02U_exact]
  exact q11EdgeS001G035082P02AtU_exact

end Li2Lean.P0.Q11Data
end
