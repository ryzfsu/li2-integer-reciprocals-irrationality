/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G032.Coordinates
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
def q11EdgeS001G032082P05U : Rat := ((3820558539535397951077 : Rat) / 2507746254842569302500)
def q11EdgeS001G032082P05LogArgument : Rat := ((14698222891566647146887949159023449685459929 : Rat) / 6288791278676932540869458699515336506250000)
def q11EdgeS001G032082P05AtanArgument : Rat := ((123243823855980579067 : Rat) / 10279918775000000000)
theorem q11EdgeS001G032082P05U_exact : q11EdgeS001G032082X - pinnedEdge 5 = q11EdgeS001G032082P05U := by
  have hBridge1 : q11EdgeS001G032082X = N3.frac (12029673025045292181529) (5015492509685138605000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2507746254842569302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029673025045292181529 : Int) * 32 - (28 : Int) * 5015492509685138605000) * (2507746254842569302500 : Int) = (3820558539535397951077 : Int) * 5015492509685138605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G032082X - pinnedEdge 5) = N3.frac (3820558539535397951077) (2507746254842569302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G032082P05U = N3.frac (3820558539535397951077) (2507746254842569302500) := rfl
  have hInt9 : (2507746254842569302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2507746254842569302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3820558539535397951077 : Int) * 2507746254842569302500 = (3820558539535397951077 : Int) * 2507746254842569302500 := rfl
  have hBridge12 : (q11EdgeS001G032082X - pinnedEdge 5) = q11EdgeS001G032082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G032082P05LogArgument_exact : q11EdgeS001G032082P05U ^ 2 + q11EdgeS001G032082Y ^ 2 = q11EdgeS001G032082P05LogArgument := by
  have hBridge1 : q11EdgeS001G032082P05U = N3.frac (3820558539535397951077) (2507746254842569302500) := rfl
  have hInt2 : (2507746254842569302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2507746254842569302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6288791278676932540869458699515336506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3820558539535397951077 : Int) * (3820558539535397951077 : Int) * (6288791278676932540869458699515336506250000 : Int) = (14596667554016852948787324159023449685459929 : Int) * 2507746254842569302500 * 2507746254842569302500 := rfl
  have hBridge6 : (q11EdgeS001G032082P05U * q11EdgeS001G032082P05U) = N3.frac (14596667554016852948787324159023449685459929) (6288791278676932540869458699515336506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P05U ^ 2) = (q11EdgeS001G032082P05U * q11EdgeS001G032082P05U) := pow_two q11EdgeS001G032082P05U
  have hBridge8 : (q11EdgeS001G032082P05U ^ 2) = N3.frac (14596667554016852948787324159023449685459929) (6288791278676932540869458699515336506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
  have hInt10 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006206604588309206539113391922453841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127470992810000000 : Int) * (127470992810000000 : Int) * (1006206604588309206539113391922453841 : Int) = (16248854007967071696100000000000000 : Int) * 1003098501937027721 * 1003098501937027721 := rfl
  have hBridge14 : (q11EdgeS001G032082Y * q11EdgeS001G032082Y) = N3.frac (16248854007967071696100000000000000) (1006206604588309206539113391922453841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G032082Y ^ 2) = (q11EdgeS001G032082Y * q11EdgeS001G032082Y) := pow_two q11EdgeS001G032082Y
  have hBridge16 : (q11EdgeS001G032082Y ^ 2) = N3.frac (16248854007967071696100000000000000) (1006206604588309206539113391922453841) := hBridge15.trans hBridge14
  have hInt17 : (6288791278676932540869458699515336506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006206604588309206539113391922453841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6288791278676932540869458699515336506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14596667554016852948787324159023449685459929 : Int) * 1006206604588309206539113391922453841 + (16248854007967071696100000000000000 : Int) * 6288791278676932540869458699515336506250000) * (6288791278676932540869458699515336506250000 : Int) = (14698222891566647146887949159023449685459929 : Int) * 6288791278676932540869458699515336506250000 * 1006206604588309206539113391922453841 := rfl
  have hBridge21 : ((q11EdgeS001G032082P05U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = N3.frac (14698222891566647146887949159023449685459929) (6288791278676932540869458699515336506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G032082P05LogArgument = N3.frac (14698222891566647146887949159023449685459929) (6288791278676932540869458699515336506250000) := rfl
  have hInt23 : (6288791278676932540869458699515336506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6288791278676932540869458699515336506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14698222891566647146887949159023449685459929 : Int) * 6288791278676932540869458699515336506250000 = (14698222891566647146887949159023449685459929 : Int) * 6288791278676932540869458699515336506250000 := rfl
  have hBridge26 : ((q11EdgeS001G032082P05U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = q11EdgeS001G032082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G032082P05AtanArgument_exact : q11EdgeS001G032082P05U / q11EdgeS001G032082Y = q11EdgeS001G032082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G032082P05U = N3.frac (3820558539535397951077) (2507746254842569302500) := rfl
  have hBridge2 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
  have hInt3 : (2507746254842569302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10279918775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (127470992810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3820558539535397951077 : Int) * 1003098501937027721 * (10279918775000000000 : Int) = (123243823855980579067 : Int) * 2507746254842569302500 * (127470992810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G032082P05U / q11EdgeS001G032082Y) = N3.frac (123243823855980579067) (10279918775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G032082P05AtanArgument = N3.frac (123243823855980579067) (10279918775000000000) := rfl
  have hInt10 : (10279918775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10279918775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (123243823855980579067 : Int) * 10279918775000000000 = (123243823855980579067 : Int) * 10279918775000000000 := rfl
  have hBridge13 : (q11EdgeS001G032082P05U / q11EdgeS001G032082Y) = q11EdgeS001G032082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G032082P05LogK : Int := 1
def q11EdgeS001G032082P05LogDown : Rat := ((1284894525893 : Rat) / 1099511627776)
def q11EdgeS001G032082P05LogUp : Rat := ((642447262947 : Rat) / 549755813888)
def q11EdgeS001G032082P05LogY : Rat := ((185382898117 : Rat) / 2384406153669)
theorem q11EdgeS001G032082P05LogK_exact : logRed q11EdgeS001G032082P05LogArgument = q11EdgeS001G032082P05LogK := by
  have hBridge1 : q11EdgeS001G032082P05LogArgument = N3.frac (14698222891566647146887949159023449685459929) (6288791278676932540869458699515336506250000) := rfl
  have hInt2 : (6288791278676932540869458699515336506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1738897587892425924128303783942095987468169 : Int) * 14698222891566647146887949159023449685459929 + (-4064168009377415521747233270800791971130242 : Int) * 6288791278676932540869458699515336506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G032082P05LogArgument.num = (14698222891566647146887949159023449685459929 : Int) ∧ q11EdgeS001G032082P05LogArgument.den = (6288791278676932540869458699515336506250000 : Nat) := N3.canonical hInt2 (1738897587892425924128303783942095987468169) (-4064168009377415521747233270800791971130242) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14698222891566647146887949159023449685459929 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14698222891566647146887949159023449685459929 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14698222891566647146887949159023449685459929 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6288791278676932540869458699515336506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6288791278676932540869458699515336506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6288791278676932540869458699515336506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6288791278676932540869458699515336506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12577582557353865081738917399030673012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14698222891566647146887949159023449685459929 : Int) * 1 * (12577582557353865081738917399030673012500000 : Int) = (14698222891566647146887949159023449685459929 : Int) * 6288791278676932540869458699515336506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G032082P05LogArgument / pow2z (1 : Int)) = N3.frac (14698222891566647146887949159023449685459929) (12577582557353865081738917399030673012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12577582557353865081738917399030673012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12577582557353865081738917399030673012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14698222891566647146887949159023449685459929 : Int) * 3 ≤ (4 : Int) * 12577582557353865081738917399030673012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6215661554715518886291822119052342993620213 rfl
  have hBridge42 : (q11EdgeS001G032082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12577582557353865081738917399030673012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12577582557353865081738917399030673012499999 rfl
  have hInt45 : (2 : Int) * 12577582557353865081738917399030673012500000 ≤ (14698222891566647146887949159023449685459929 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18939503559992211277186012679009003031379787 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G032082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G032082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G032082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14698222891566647146887949159023449685459929 : Int) - (Nat.log2 6288791278676932540869458699515336506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G032082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G032082P05LogDown_exact : rdn (q11EdgeS001G032082P05LogArgument / pow2z q11EdgeS001G032082P05LogK) = q11EdgeS001G032082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G032082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G032082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P05LogArgument = N3.frac (14698222891566647146887949159023449685459929) (6288791278676932540869458699515336506250000) := rfl
  have hInt10 : (6288791278676932540869458699515336506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12577582557353865081738917399030673012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14698222891566647146887949159023449685459929 : Int) * 1 * (12577582557353865081738917399030673012500000 : Int) = (14698222891566647146887949159023449685459929 : Int) * 6288791278676932540869458699515336506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P05LogArgument / pow2z q11EdgeS001G032082P05LogK) = N3.frac (14698222891566647146887949159023449685459929) (12577582557353865081738917399030673012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12577582557353865081738917399030673012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1284894525893 : Int) * 12577582557353865081738917399030673012500000 ≤ (14698222891566647146887949159023449685459929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9648792433381189081598144053984171348887904 rfl
  have hInt18 : (14698222891566647146887949159023449685459929 : Int) * 1099511627776 < ((1284894525893 : Int)+1) * 12577582557353865081738917399030673012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2928790123972676000140773345046501663612095 rfl
  have hBridge19 : (rdn (q11EdgeS001G032082P05LogArgument / pow2z q11EdgeS001G032082P05LogK)) = N3.frac (1284894525893) 1099511627776 := root129_rdn_cert (1284894525893 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082P05LogDown = N3.frac (1284894525893) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1284894525893 : Int) * 1099511627776 = (1284894525893 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G032082P05LogArgument / pow2z q11EdgeS001G032082P05LogK)) = q11EdgeS001G032082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082P05LogUp_exact : rup (q11EdgeS001G032082P05LogArgument / pow2z q11EdgeS001G032082P05LogK) = q11EdgeS001G032082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G032082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G032082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P05LogArgument = N3.frac (14698222891566647146887949159023449685459929) (6288791278676932540869458699515336506250000) := rfl
  have hInt10 : (6288791278676932540869458699515336506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12577582557353865081738917399030673012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14698222891566647146887949159023449685459929 : Int) * 1 * (12577582557353865081738917399030673012500000 : Int) = (14698222891566647146887949159023449685459929 : Int) * 6288791278676932540869458699515336506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P05LogArgument / pow2z q11EdgeS001G032082P05LogK) = N3.frac (14698222891566647146887949159023449685459929) (12577582557353865081738917399030673012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12577582557353865081738917399030673012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1284894525894 : Int)-1) * 12577582557353865081738917399030673012500000 < (14698222891566647146887949159023449685459929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9648792433381189081598144053984171348887903 rfl
  have hInt18 : (14698222891566647146887949159023449685459929 : Int) * 1099511627776 ≤ (1284894525894 : Int) * 12577582557353865081738917399030673012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2928790123972676000140773345046501663612096 rfl
  have hBridge19 : (rup (q11EdgeS001G032082P05LogArgument / pow2z q11EdgeS001G032082P05LogK)) = N3.frac (1284894525894) 1099511627776 := root129_rup_cert (1284894525894 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082P05LogUp = N3.frac (642447262947) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1284894525894 : Int) * 549755813888 = (642447262947 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G032082P05LogArgument / pow2z q11EdgeS001G032082P05LogK)) = q11EdgeS001G032082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082P05LogY_exact : logCoordinate q11EdgeS001G032082P05LogDown = q11EdgeS001G032082P05LogY := by
  have hBridge1 : q11EdgeS001G032082P05LogDown = N3.frac (1284894525893) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1284894525893 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (185382898117 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G032082P05LogDown - (1 : Rat)) = N3.frac (185382898117) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1284894525893 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2384406153669 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G032082P05LogDown + (1 : Rat)) = N3.frac (2384406153669) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185382898117 : Int) * 1099511627776 * (2384406153669 : Int) = (185382898117 : Int) * 1099511627776 * (2384406153669 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G032082P05LogDown - (1 : Rat)) / (q11EdgeS001G032082P05LogDown + (1 : Rat))) = N3.frac (185382898117) (2384406153669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G032082P05LogDown = ((q11EdgeS001G032082P05LogDown - (1 : Rat)) / (q11EdgeS001G032082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G032082P05LogDown = N3.frac (185382898117) (2384406153669) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G032082P05LogY = N3.frac (185382898117) (2384406153669) := rfl
  have hInt23 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (185382898117 : Int) * 2384406153669 = (185382898117 : Int) * 2384406153669 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G032082P05LogDown = q11EdgeS001G032082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G032082P05LogH0 : Rat := ((763869524307165958235445778611358273514580796654649751370239821036326371869870620619168654327852363859587122182940605706382564 : Rat) / 762327900146360765946596072950192832706247246029031837806591541620824483678805348354021797080926558758838711808219928691987795)
def q11EdgeS001G032082P05LogH1 : Rat := ((44857924285963165131041213404335114669453750702728966460821339507675067825714936950536468418803777721 : Rat) / 134085355157289734491829293960394069021664371308986496458268325599953363667392441293911013317184219595)
def q11EdgeS001G032082P05LogH2 : Rat := ((4737299096727741645751624946778157664842979710699712980926286455635356015904 : Rat) / 23584185314750680609003079824037379225656161366820256638182723488209394523395)
def q11EdgeS001G032082P05LogH3 : Rat := ((119080173400141478394253155982817304340606815204205 : Rat) / 829641382249435512324270910617911243269779199555839)
def q11EdgeS001G032082P05LogH4 : Rat := ((2327726708608476491966236 : Rat) / 20846439920733514421259057)
def q11EdgeS001G032082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082P05LogP1 : Rat := ((34366818914258002145689 : Rat) / 5685392705654594842161561)
def q11EdgeS001G032082P05LogP2 : Rat := ((1181078242285401565436701182630672127981284721 : Rat) / 32323690217510474506140425089009528958562825956721)
def q11EdgeS001G032082P05LogP3 : Rat := ((40589902076192533825871457088001619609868481654325432068052831717769 : Rat) / 183772872582472835914309712914576980979138919741456545232592650557475801481)
def q11EdgeS001G032082P05LogP4 : Rat := ((1394945814399973722421508043675229971500066741926786516053488686090922418334262837668047841 : Rat) / 1044820949277582346689578913977096641727254841368725946428064874804831405200460581510994908965071841)
def q11EdgeS001G032082P05LogP5 : Rat := ((47939850198686049498053551290230997021999556716819383180571017952120954215422107817493050880880114910093903907449 : Rat) / 5940217403737876098285164204806697397711017501524923411479934090551879093601080636524845172059167990328613338765350093703801)
def q11EdgeS001G032082P05LogP6 : Rat := ((1647540150554898968052917226404948409546638051491337774582007790093236755714190670292004474428355401994822507514193907222986423270337361 : Rat) / 33772468697213796175189488257672971853993247738986355440653262230468139416258926650697666021016188163779933225105882545768334555458698536883321793361)
theorem q11EdgeS001G032082P05LogH6_exact : hsum (q11EdgeS001G032082P05LogY ^ 2) 6 0 = q11EdgeS001G032082P05LogH6 := by
  have hBridge1 : q11EdgeS001G032082P05LogY = N3.frac (185382898117) (2384406153669) := rfl
  have hInt2 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185382898117 : Int) * (185382898117 : Int) * (5685392705654594842161561 : Int) = (34366818914258002145689 : Int) * 2384406153669 * 2384406153669 := rfl
  have hBridge6 : (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogY) = N3.frac (34366818914258002145689) (5685392705654594842161561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P05LogY ^ 2) = (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogY) := pow_two q11EdgeS001G032082P05LogY
  have hBridge8 : (q11EdgeS001G032082P05LogY ^ 2) = N3.frac (34366818914258002145689) (5685392705654594842161561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G032082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G032082P05LogH5_exact : hsum (q11EdgeS001G032082P05LogY ^ 2) 5 1 = q11EdgeS001G032082P05LogH5 := by
  have hBridge1 : q11EdgeS001G032082P05LogY = N3.frac (185382898117) (2384406153669) := rfl
  have hInt2 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185382898117 : Int) * (185382898117 : Int) * (5685392705654594842161561 : Int) = (34366818914258002145689 : Int) * 2384406153669 * 2384406153669 := rfl
  have hBridge6 : (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogY) = N3.frac (34366818914258002145689) (5685392705654594842161561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P05LogY ^ 2) = (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogY) := pow_two q11EdgeS001G032082P05LogY
  have hBridge8 : (q11EdgeS001G032082P05LogY ^ 2) = N3.frac (34366818914258002145689) (5685392705654594842161561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34366818914258002145689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5685392705654594842161561 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G032082P05LogY ^ 2) * q11EdgeS001G032082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082P05LogY ^ 2) * q11EdgeS001G032082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082P05LogY ^ 2) * q11EdgeS001G032082P05LogH6)) = q11EdgeS001G032082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P05LogY ^ 2) 5 0 q11EdgeS001G032082P05LogH6 q11EdgeS001G032082P05LogH5 q11EdgeS001G032082P05LogH6_exact hBridge32
theorem q11EdgeS001G032082P05LogH4_exact : hsum (q11EdgeS001G032082P05LogY ^ 2) 4 2 = q11EdgeS001G032082P05LogH4 := by
  have hBridge1 : q11EdgeS001G032082P05LogY = N3.frac (185382898117) (2384406153669) := rfl
  have hInt2 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185382898117 : Int) * (185382898117 : Int) * (5685392705654594842161561 : Int) = (34366818914258002145689 : Int) * 2384406153669 * 2384406153669 := rfl
  have hBridge6 : (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogY) = N3.frac (34366818914258002145689) (5685392705654594842161561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P05LogY ^ 2) = (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogY) := pow_two q11EdgeS001G032082P05LogY
  have hBridge8 : (q11EdgeS001G032082P05LogY ^ 2) = N3.frac (34366818914258002145689) (5685392705654594842161561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P05LogH4 = N3.frac (2327726708608476491966236) (20846439920733514421259057) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62539319762200543263777171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34366818914258002145689 : Int) * (1 : Int) * (62539319762200543263777171 : Int) = (34366818914258002145689 : Int) * 5685392705654594842161561 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G032082P05LogY ^ 2) * q11EdgeS001G032082P05LogH5) = N3.frac (34366818914258002145689) (62539319762200543263777171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62539319762200543263777171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20846439920733514421259057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62539319762200543263777171 + (34366818914258002145689 : Int) * 9) * (20846439920733514421259057 : Int) = (2327726708608476491966236 : Int) * 9 * 62539319762200543263777171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082P05LogY ^ 2) * q11EdgeS001G032082P05LogH5)) = N3.frac (2327726708608476491966236) (20846439920733514421259057) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20846439920733514421259057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20846439920733514421259057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2327726708608476491966236 : Int) * 20846439920733514421259057 = (2327726708608476491966236 : Int) * 20846439920733514421259057 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082P05LogY ^ 2) * q11EdgeS001G032082P05LogH5)) = q11EdgeS001G032082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P05LogY ^ 2) 4 1 q11EdgeS001G032082P05LogH5 q11EdgeS001G032082P05LogH4 q11EdgeS001G032082P05LogH5_exact hBridge32
theorem q11EdgeS001G032082P05LogH3_exact : hsum (q11EdgeS001G032082P05LogY ^ 2) 3 3 = q11EdgeS001G032082P05LogH3 := by
  have hBridge1 : q11EdgeS001G032082P05LogY = N3.frac (185382898117) (2384406153669) := rfl
  have hInt2 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185382898117 : Int) * (185382898117 : Int) * (5685392705654594842161561 : Int) = (34366818914258002145689 : Int) * 2384406153669 * 2384406153669 := rfl
  have hBridge6 : (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogY) = N3.frac (34366818914258002145689) (5685392705654594842161561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P05LogY ^ 2) = (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogY) := pow_two q11EdgeS001G032082P05LogY
  have hBridge8 : (q11EdgeS001G032082P05LogY ^ 2) = N3.frac (34366818914258002145689) (5685392705654594842161561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P05LogH3 = N3.frac (119080173400141478394253155982817304340606815204205) (829641382249435512324270910617911243269779199555839) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P05LogH4 = N3.frac (2327726708608476491966236) (20846439920733514421259057) := rfl
  have hInt19 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20846439920733514421259057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118520197464205073189181558659701606181397028507977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34366818914258002145689 : Int) * (2327726708608476491966236 : Int) * (118520197464205073189181558659701606181397028507977 : Int) = (79996562276629315010228189016528308458540956604 : Int) * 5685392705654594842161561 * 20846439920733514421259057 := rfl
  have hBridge23 : ((q11EdgeS001G032082P05LogY ^ 2) * q11EdgeS001G032082P05LogH4) = N3.frac (79996562276629315010228189016528308458540956604) (118520197464205073189181558659701606181397028507977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118520197464205073189181558659701606181397028507977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (829641382249435512324270910617911243269779199555839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 118520197464205073189181558659701606181397028507977 + (79996562276629315010228189016528308458540956604 : Int) * 7) * (829641382249435512324270910617911243269779199555839 : Int) = (119080173400141478394253155982817304340606815204205 : Int) * 7 * 118520197464205073189181558659701606181397028507977 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082P05LogY ^ 2) * q11EdgeS001G032082P05LogH4)) = N3.frac (119080173400141478394253155982817304340606815204205) (829641382249435512324270910617911243269779199555839) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (829641382249435512324270910617911243269779199555839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (829641382249435512324270910617911243269779199555839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119080173400141478394253155982817304340606815204205 : Int) * 829641382249435512324270910617911243269779199555839 = (119080173400141478394253155982817304340606815204205 : Int) * 829641382249435512324270910617911243269779199555839 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082P05LogY ^ 2) * q11EdgeS001G032082P05LogH4)) = q11EdgeS001G032082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P05LogY ^ 2) 3 2 q11EdgeS001G032082P05LogH4 q11EdgeS001G032082P05LogH3 q11EdgeS001G032082P05LogH4_exact hBridge32
theorem q11EdgeS001G032082P05LogH2_exact : hsum (q11EdgeS001G032082P05LogY ^ 2) 2 4 = q11EdgeS001G032082P05LogH2 := by
  have hBridge1 : q11EdgeS001G032082P05LogY = N3.frac (185382898117) (2384406153669) := rfl
  have hInt2 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185382898117 : Int) * (185382898117 : Int) * (5685392705654594842161561 : Int) = (34366818914258002145689 : Int) * 2384406153669 * 2384406153669 := rfl
  have hBridge6 : (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogY) = N3.frac (34366818914258002145689) (5685392705654594842161561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P05LogY ^ 2) = (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogY) := pow_two q11EdgeS001G032082P05LogY
  have hBridge8 : (q11EdgeS001G032082P05LogY ^ 2) = N3.frac (34366818914258002145689) (5685392705654594842161561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P05LogH2 = N3.frac (4737299096727741645751624946778157664842979710699712980926286455635356015904) (23584185314750680609003079824037379225656161366820256638182723488209394523395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P05LogH3 = N3.frac (119080173400141478394253155982817304340606815204205) (829641382249435512324270910617911243269779199555839) := rfl
  have hInt19 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (829641382249435512324270910617911243269779199555839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4716837062950136121800615964807475845131232273364051327636544697641878904679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34366818914258002145689 : Int) * (119080173400141478394253155982817304340606815204205 : Int) * (4716837062950136121800615964807475845131232273364051327636544697641878904679 : Int) = (4092406755521104790201796394136363942349487467132330657948351598695422245 : Int) * 5685392705654594842161561 * 829641382249435512324270910617911243269779199555839 := rfl
  have hBridge23 : ((q11EdgeS001G032082P05LogY ^ 2) * q11EdgeS001G032082P05LogH3) = N3.frac (4092406755521104790201796394136363942349487467132330657948351598695422245) (4716837062950136121800615964807475845131232273364051327636544697641878904679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4716837062950136121800615964807475845131232273364051327636544697641878904679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23584185314750680609003079824037379225656161366820256638182723488209394523395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4716837062950136121800615964807475845131232273364051327636544697641878904679 + (4092406755521104790201796394136363942349487467132330657948351598695422245 : Int) * 5) * (23584185314750680609003079824037379225656161366820256638182723488209394523395 : Int) = (4737299096727741645751624946778157664842979710699712980926286455635356015904 : Int) * 5 * 4716837062950136121800615964807475845131232273364051327636544697641878904679 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082P05LogY ^ 2) * q11EdgeS001G032082P05LogH3)) = N3.frac (4737299096727741645751624946778157664842979710699712980926286455635356015904) (23584185314750680609003079824037379225656161366820256638182723488209394523395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23584185314750680609003079824037379225656161366820256638182723488209394523395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23584185314750680609003079824037379225656161366820256638182723488209394523395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4737299096727741645751624946778157664842979710699712980926286455635356015904 : Int) * 23584185314750680609003079824037379225656161366820256638182723488209394523395 = (4737299096727741645751624946778157664842979710699712980926286455635356015904 : Int) * 23584185314750680609003079824037379225656161366820256638182723488209394523395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082P05LogY ^ 2) * q11EdgeS001G032082P05LogH3)) = q11EdgeS001G032082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P05LogY ^ 2) 2 3 q11EdgeS001G032082P05LogH3 q11EdgeS001G032082P05LogH2 q11EdgeS001G032082P05LogH3_exact hBridge32
theorem q11EdgeS001G032082P05LogH1_exact : hsum (q11EdgeS001G032082P05LogY ^ 2) 1 5 = q11EdgeS001G032082P05LogH1 := by
  have hBridge1 : q11EdgeS001G032082P05LogY = N3.frac (185382898117) (2384406153669) := rfl
  have hInt2 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185382898117 : Int) * (185382898117 : Int) * (5685392705654594842161561 : Int) = (34366818914258002145689 : Int) * 2384406153669 * 2384406153669 := rfl
  have hBridge6 : (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogY) = N3.frac (34366818914258002145689) (5685392705654594842161561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P05LogY ^ 2) = (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogY) := pow_two q11EdgeS001G032082P05LogY
  have hBridge8 : (q11EdgeS001G032082P05LogY ^ 2) = N3.frac (34366818914258002145689) (5685392705654594842161561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P05LogH1 = N3.frac (44857924285963165131041213404335114669453750702728966460821339507675067825714936950536468418803777721) (134085355157289734491829293960394069021664371308986496458268325599953363667392441293911013317184219595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P05LogH2 = N3.frac (4737299096727741645751624946778157664842979710699712980926286455635356015904) (23584185314750680609003079824037379225656161366820256638182723488209394523395) := rfl
  have hInt19 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23584185314750680609003079824037379225656161366820256638182723488209394523395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (134085355157289734491829293960394069021664371308986496458268325599953363667392441293911013317184219595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34366818914258002145689 : Int) * (4737299096727741645751624946778157664842979710699712980926286455635356015904 : Int) * (134085355157289734491829293960394069021664371308986496458268325599953363667392441293911013317184219595 : Int) = (162805900199920300431448750870424995565626933066800974731897641023946603250789852566130646409037856 : Int) * 5685392705654594842161561 * 23584185314750680609003079824037379225656161366820256638182723488209394523395 := rfl
  have hBridge23 : ((q11EdgeS001G032082P05LogY ^ 2) * q11EdgeS001G032082P05LogH2) = N3.frac (162805900199920300431448750870424995565626933066800974731897641023946603250789852566130646409037856) (134085355157289734491829293960394069021664371308986496458268325599953363667392441293911013317184219595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (134085355157289734491829293960394069021664371308986496458268325599953363667392441293911013317184219595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (134085355157289734491829293960394069021664371308986496458268325599953363667392441293911013317184219595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 134085355157289734491829293960394069021664371308986496458268325599953363667392441293911013317184219595 + (162805900199920300431448750870424995565626933066800974731897641023946603250789852566130646409037856 : Int) * 3) * (134085355157289734491829293960394069021664371308986496458268325599953363667392441293911013317184219595 : Int) = (44857924285963165131041213404335114669453750702728966460821339507675067825714936950536468418803777721 : Int) * 3 * 134085355157289734491829293960394069021664371308986496458268325599953363667392441293911013317184219595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082P05LogY ^ 2) * q11EdgeS001G032082P05LogH2)) = N3.frac (44857924285963165131041213404335114669453750702728966460821339507675067825714936950536468418803777721) (134085355157289734491829293960394069021664371308986496458268325599953363667392441293911013317184219595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (134085355157289734491829293960394069021664371308986496458268325599953363667392441293911013317184219595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (134085355157289734491829293960394069021664371308986496458268325599953363667392441293911013317184219595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44857924285963165131041213404335114669453750702728966460821339507675067825714936950536468418803777721 : Int) * 134085355157289734491829293960394069021664371308986496458268325599953363667392441293911013317184219595 = (44857924285963165131041213404335114669453750702728966460821339507675067825714936950536468418803777721 : Int) * 134085355157289734491829293960394069021664371308986496458268325599953363667392441293911013317184219595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082P05LogY ^ 2) * q11EdgeS001G032082P05LogH2)) = q11EdgeS001G032082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P05LogY ^ 2) 1 4 q11EdgeS001G032082P05LogH2 q11EdgeS001G032082P05LogH1 q11EdgeS001G032082P05LogH2_exact hBridge32
theorem q11EdgeS001G032082P05LogH0_exact : hsum (q11EdgeS001G032082P05LogY ^ 2) 0 6 = q11EdgeS001G032082P05LogH0 := by
  have hBridge1 : q11EdgeS001G032082P05LogY = N3.frac (185382898117) (2384406153669) := rfl
  have hInt2 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185382898117 : Int) * (185382898117 : Int) * (5685392705654594842161561 : Int) = (34366818914258002145689 : Int) * 2384406153669 * 2384406153669 := rfl
  have hBridge6 : (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogY) = N3.frac (34366818914258002145689) (5685392705654594842161561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P05LogY ^ 2) = (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogY) := pow_two q11EdgeS001G032082P05LogY
  have hBridge8 : (q11EdgeS001G032082P05LogY ^ 2) = N3.frac (34366818914258002145689) (5685392705654594842161561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P05LogH0 = N3.frac (763869524307165958235445778611358273514580796654649751370239821036326371869870620619168654327852363859587122182940605706382564) (762327900146360765946596072950192832706247246029031837806591541620824483678805348354021797080926558758838711808219928691987795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P05LogH1 = N3.frac (44857924285963165131041213404335114669453750702728966460821339507675067825714936950536468418803777721) (134085355157289734491829293960394069021664371308986496458268325599953363667392441293911013317184219595) := rfl
  have hInt19 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (134085355157289734491829293960394069021664371308986496458268325599953363667392441293911013317184219595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (762327900146360765946596072950192832706247246029031837806591541620824483678805348354021797080926558758838711808219928691987795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34366818914258002145689 : Int) * (44857924285963165131041213404335114669453750702728966460821339507675067825714936950536468418803777721 : Int) * (762327900146360765946596072950192832706247246029031837806591541620824483678805348354021797080926558758838711808219928691987795 : Int) = (1541624160805192288849705661165440808333550625617913563648279415501888191065272265146857246925805100748410374720677014394769 : Int) * 5685392705654594842161561 * 134085355157289734491829293960394069021664371308986496458268325599953363667392441293911013317184219595 := rfl
  have hBridge23 : ((q11EdgeS001G032082P05LogY ^ 2) * q11EdgeS001G032082P05LogH1) = N3.frac (1541624160805192288849705661165440808333550625617913563648279415501888191065272265146857246925805100748410374720677014394769) (762327900146360765946596072950192832706247246029031837806591541620824483678805348354021797080926558758838711808219928691987795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (762327900146360765946596072950192832706247246029031837806591541620824483678805348354021797080926558758838711808219928691987795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (762327900146360765946596072950192832706247246029031837806591541620824483678805348354021797080926558758838711808219928691987795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 762327900146360765946596072950192832706247246029031837806591541620824483678805348354021797080926558758838711808219928691987795 + (1541624160805192288849705661165440808333550625617913563648279415501888191065272265146857246925805100748410374720677014394769 : Int) * 1) * (762327900146360765946596072950192832706247246029031837806591541620824483678805348354021797080926558758838711808219928691987795 : Int) = (763869524307165958235445778611358273514580796654649751370239821036326371869870620619168654327852363859587122182940605706382564 : Int) * 1 * 762327900146360765946596072950192832706247246029031837806591541620824483678805348354021797080926558758838711808219928691987795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082P05LogY ^ 2) * q11EdgeS001G032082P05LogH1)) = N3.frac (763869524307165958235445778611358273514580796654649751370239821036326371869870620619168654327852363859587122182940605706382564) (762327900146360765946596072950192832706247246029031837806591541620824483678805348354021797080926558758838711808219928691987795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (762327900146360765946596072950192832706247246029031837806591541620824483678805348354021797080926558758838711808219928691987795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (762327900146360765946596072950192832706247246029031837806591541620824483678805348354021797080926558758838711808219928691987795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (763869524307165958235445778611358273514580796654649751370239821036326371869870620619168654327852363859587122182940605706382564 : Int) * 762327900146360765946596072950192832706247246029031837806591541620824483678805348354021797080926558758838711808219928691987795 = (763869524307165958235445778611358273514580796654649751370239821036326371869870620619168654327852363859587122182940605706382564 : Int) * 762327900146360765946596072950192832706247246029031837806591541620824483678805348354021797080926558758838711808219928691987795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082P05LogY ^ 2) * q11EdgeS001G032082P05LogH1)) = q11EdgeS001G032082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P05LogY ^ 2) 0 5 q11EdgeS001G032082P05LogH1 q11EdgeS001G032082P05LogH0 q11EdgeS001G032082P05LogH1_exact hBridge32
theorem q11EdgeS001G032082P05LogP0_exact : (q11EdgeS001G032082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G032082P05LogP0 := by
  have hBridge1 : q11EdgeS001G032082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G032082P05LogP1_exact : (q11EdgeS001G032082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G032082P05LogP1 := by
  have hBridge1 : q11EdgeS001G032082P05LogP1 = N3.frac (34366818914258002145689) (5685392705654594842161561) := rfl
  have hBridge2 : q11EdgeS001G032082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082P05LogY = N3.frac (185382898117) (2384406153669) := rfl
  have hInt4 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185382898117 : Int) * (185382898117 : Int) * (5685392705654594842161561 : Int) = (34366818914258002145689 : Int) * 2384406153669 * 2384406153669 := rfl
  have hBridge8 : (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogY) = N3.frac (34366818914258002145689) (5685392705654594842161561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P05LogY ^ 2) = (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogY) := pow_two q11EdgeS001G032082P05LogY
  have hBridge10 : (q11EdgeS001G032082P05LogY ^ 2) = N3.frac (34366818914258002145689) (5685392705654594842161561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (34366818914258002145689 : Int) * (5685392705654594842161561 : Int) = (34366818914258002145689 : Int) * 1 * 5685392705654594842161561 := rfl
  have hBridge15 : (q11EdgeS001G032082P05LogP0 * (q11EdgeS001G032082P05LogY ^ 2)) = N3.frac (34366818914258002145689) (5685392705654594842161561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34366818914258002145689 : Int) * 5685392705654594842161561 = (34366818914258002145689 : Int) * 5685392705654594842161561 := rfl
  have hBridge19 : (q11EdgeS001G032082P05LogP0 * (q11EdgeS001G032082P05LogY ^ 2)) = q11EdgeS001G032082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P05LogY ^ 2) 0 q11EdgeS001G032082P05LogP0 q11EdgeS001G032082P05LogP1 q11EdgeS001G032082P05LogP0_exact hBridge19
theorem q11EdgeS001G032082P05LogP2_exact : (q11EdgeS001G032082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G032082P05LogP2 := by
  have hBridge1 : q11EdgeS001G032082P05LogP2 = N3.frac (1181078242285401565436701182630672127981284721) (32323690217510474506140425089009528958562825956721) := rfl
  have hBridge2 : q11EdgeS001G032082P05LogP1 = N3.frac (34366818914258002145689) (5685392705654594842161561) := rfl
  have hBridge3 : q11EdgeS001G032082P05LogY = N3.frac (185382898117) (2384406153669) := rfl
  have hInt4 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185382898117 : Int) * (185382898117 : Int) * (5685392705654594842161561 : Int) = (34366818914258002145689 : Int) * 2384406153669 * 2384406153669 := rfl
  have hBridge8 : (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogY) = N3.frac (34366818914258002145689) (5685392705654594842161561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P05LogY ^ 2) = (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogY) := pow_two q11EdgeS001G032082P05LogY
  have hBridge10 : (q11EdgeS001G032082P05LogY ^ 2) = N3.frac (34366818914258002145689) (5685392705654594842161561) := hBridge9.trans hBridge8
  have hInt11 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32323690217510474506140425089009528958562825956721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34366818914258002145689 : Int) * (34366818914258002145689 : Int) * (32323690217510474506140425089009528958562825956721 : Int) = (1181078242285401565436701182630672127981284721 : Int) * 5685392705654594842161561 * 5685392705654594842161561 := rfl
  have hBridge15 : (q11EdgeS001G032082P05LogP1 * (q11EdgeS001G032082P05LogY ^ 2)) = N3.frac (1181078242285401565436701182630672127981284721) (32323690217510474506140425089009528958562825956721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32323690217510474506140425089009528958562825956721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32323690217510474506140425089009528958562825956721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1181078242285401565436701182630672127981284721 : Int) * 32323690217510474506140425089009528958562825956721 = (1181078242285401565436701182630672127981284721 : Int) * 32323690217510474506140425089009528958562825956721 := rfl
  have hBridge19 : (q11EdgeS001G032082P05LogP1 * (q11EdgeS001G032082P05LogY ^ 2)) = q11EdgeS001G032082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P05LogY ^ 2) 1 q11EdgeS001G032082P05LogP1 q11EdgeS001G032082P05LogP2 q11EdgeS001G032082P05LogP1_exact hBridge19
theorem q11EdgeS001G032082P05LogP3_exact : (q11EdgeS001G032082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G032082P05LogP3 := by
  have hBridge1 : q11EdgeS001G032082P05LogP3 = N3.frac (40589902076192533825871457088001619609868481654325432068052831717769) (183772872582472835914309712914576980979138919741456545232592650557475801481) := rfl
  have hBridge2 : q11EdgeS001G032082P05LogP2 = N3.frac (1181078242285401565436701182630672127981284721) (32323690217510474506140425089009528958562825956721) := rfl
  have hBridge3 : q11EdgeS001G032082P05LogY = N3.frac (185382898117) (2384406153669) := rfl
  have hInt4 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185382898117 : Int) * (185382898117 : Int) * (5685392705654594842161561 : Int) = (34366818914258002145689 : Int) * 2384406153669 * 2384406153669 := rfl
  have hBridge8 : (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogY) = N3.frac (34366818914258002145689) (5685392705654594842161561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P05LogY ^ 2) = (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogY) := pow_two q11EdgeS001G032082P05LogY
  have hBridge10 : (q11EdgeS001G032082P05LogY ^ 2) = N3.frac (34366818914258002145689) (5685392705654594842161561) := hBridge9.trans hBridge8
  have hInt11 : (32323690217510474506140425089009528958562825956721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183772872582472835914309712914576980979138919741456545232592650557475801481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1181078242285401565436701182630672127981284721 : Int) * (34366818914258002145689 : Int) * (183772872582472835914309712914576980979138919741456545232592650557475801481 : Int) = (40589902076192533825871457088001619609868481654325432068052831717769 : Int) * 32323690217510474506140425089009528958562825956721 * 5685392705654594842161561 := rfl
  have hBridge15 : (q11EdgeS001G032082P05LogP2 * (q11EdgeS001G032082P05LogY ^ 2)) = N3.frac (40589902076192533825871457088001619609868481654325432068052831717769) (183772872582472835914309712914576980979138919741456545232592650557475801481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183772872582472835914309712914576980979138919741456545232592650557475801481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183772872582472835914309712914576980979138919741456545232592650557475801481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40589902076192533825871457088001619609868481654325432068052831717769 : Int) * 183772872582472835914309712914576980979138919741456545232592650557475801481 = (40589902076192533825871457088001619609868481654325432068052831717769 : Int) * 183772872582472835914309712914576980979138919741456545232592650557475801481 := rfl
  have hBridge19 : (q11EdgeS001G032082P05LogP2 * (q11EdgeS001G032082P05LogY ^ 2)) = q11EdgeS001G032082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P05LogY ^ 2) 2 q11EdgeS001G032082P05LogP2 q11EdgeS001G032082P05LogP3 q11EdgeS001G032082P05LogP2_exact hBridge19
theorem q11EdgeS001G032082P05LogP4_exact : (q11EdgeS001G032082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G032082P05LogP4 := by
  have hBridge1 : q11EdgeS001G032082P05LogP4 = N3.frac (1394945814399973722421508043675229971500066741926786516053488686090922418334262837668047841) (1044820949277582346689578913977096641727254841368725946428064874804831405200460581510994908965071841) := rfl
  have hBridge2 : q11EdgeS001G032082P05LogP3 = N3.frac (40589902076192533825871457088001619609868481654325432068052831717769) (183772872582472835914309712914576980979138919741456545232592650557475801481) := rfl
  have hBridge3 : q11EdgeS001G032082P05LogY = N3.frac (185382898117) (2384406153669) := rfl
  have hInt4 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185382898117 : Int) * (185382898117 : Int) * (5685392705654594842161561 : Int) = (34366818914258002145689 : Int) * 2384406153669 * 2384406153669 := rfl
  have hBridge8 : (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogY) = N3.frac (34366818914258002145689) (5685392705654594842161561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P05LogY ^ 2) = (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogY) := pow_two q11EdgeS001G032082P05LogY
  have hBridge10 : (q11EdgeS001G032082P05LogY ^ 2) = N3.frac (34366818914258002145689) (5685392705654594842161561) := hBridge9.trans hBridge8
  have hInt11 : (183772872582472835914309712914576980979138919741456545232592650557475801481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1044820949277582346689578913977096641727254841368725946428064874804831405200460581510994908965071841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40589902076192533825871457088001619609868481654325432068052831717769 : Int) * (34366818914258002145689 : Int) * (1044820949277582346689578913977096641727254841368725946428064874804831405200460581510994908965071841 : Int) = (1394945814399973722421508043675229971500066741926786516053488686090922418334262837668047841 : Int) * 183772872582472835914309712914576980979138919741456545232592650557475801481 * 5685392705654594842161561 := rfl
  have hBridge15 : (q11EdgeS001G032082P05LogP3 * (q11EdgeS001G032082P05LogY ^ 2)) = N3.frac (1394945814399973722421508043675229971500066741926786516053488686090922418334262837668047841) (1044820949277582346689578913977096641727254841368725946428064874804831405200460581510994908965071841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1044820949277582346689578913977096641727254841368725946428064874804831405200460581510994908965071841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1044820949277582346689578913977096641727254841368725946428064874804831405200460581510994908965071841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1394945814399973722421508043675229971500066741926786516053488686090922418334262837668047841 : Int) * 1044820949277582346689578913977096641727254841368725946428064874804831405200460581510994908965071841 = (1394945814399973722421508043675229971500066741926786516053488686090922418334262837668047841 : Int) * 1044820949277582346689578913977096641727254841368725946428064874804831405200460581510994908965071841 := rfl
  have hBridge19 : (q11EdgeS001G032082P05LogP3 * (q11EdgeS001G032082P05LogY ^ 2)) = q11EdgeS001G032082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P05LogY ^ 2) 3 q11EdgeS001G032082P05LogP3 q11EdgeS001G032082P05LogP4 q11EdgeS001G032082P05LogP3_exact hBridge19
theorem q11EdgeS001G032082P05LogP5_exact : (q11EdgeS001G032082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G032082P05LogP5 := by
  have hBridge1 : q11EdgeS001G032082P05LogP5 = N3.frac (47939850198686049498053551290230997021999556716819383180571017952120954215422107817493050880880114910093903907449) (5940217403737876098285164204806697397711017501524923411479934090551879093601080636524845172059167990328613338765350093703801) := rfl
  have hBridge2 : q11EdgeS001G032082P05LogP4 = N3.frac (1394945814399973722421508043675229971500066741926786516053488686090922418334262837668047841) (1044820949277582346689578913977096641727254841368725946428064874804831405200460581510994908965071841) := rfl
  have hBridge3 : q11EdgeS001G032082P05LogY = N3.frac (185382898117) (2384406153669) := rfl
  have hInt4 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185382898117 : Int) * (185382898117 : Int) * (5685392705654594842161561 : Int) = (34366818914258002145689 : Int) * 2384406153669 * 2384406153669 := rfl
  have hBridge8 : (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogY) = N3.frac (34366818914258002145689) (5685392705654594842161561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P05LogY ^ 2) = (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogY) := pow_two q11EdgeS001G032082P05LogY
  have hBridge10 : (q11EdgeS001G032082P05LogY ^ 2) = N3.frac (34366818914258002145689) (5685392705654594842161561) := hBridge9.trans hBridge8
  have hInt11 : (1044820949277582346689578913977096641727254841368725946428064874804831405200460581510994908965071841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5940217403737876098285164204806697397711017501524923411479934090551879093601080636524845172059167990328613338765350093703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1394945814399973722421508043675229971500066741926786516053488686090922418334262837668047841 : Int) * (34366818914258002145689 : Int) * (5940217403737876098285164204806697397711017501524923411479934090551879093601080636524845172059167990328613338765350093703801 : Int) = (47939850198686049498053551290230997021999556716819383180571017952120954215422107817493050880880114910093903907449 : Int) * 1044820949277582346689578913977096641727254841368725946428064874804831405200460581510994908965071841 * 5685392705654594842161561 := rfl
  have hBridge15 : (q11EdgeS001G032082P05LogP4 * (q11EdgeS001G032082P05LogY ^ 2)) = N3.frac (47939850198686049498053551290230997021999556716819383180571017952120954215422107817493050880880114910093903907449) (5940217403737876098285164204806697397711017501524923411479934090551879093601080636524845172059167990328613338765350093703801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5940217403737876098285164204806697397711017501524923411479934090551879093601080636524845172059167990328613338765350093703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5940217403737876098285164204806697397711017501524923411479934090551879093601080636524845172059167990328613338765350093703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47939850198686049498053551290230997021999556716819383180571017952120954215422107817493050880880114910093903907449 : Int) * 5940217403737876098285164204806697397711017501524923411479934090551879093601080636524845172059167990328613338765350093703801 = (47939850198686049498053551290230997021999556716819383180571017952120954215422107817493050880880114910093903907449 : Int) * 5940217403737876098285164204806697397711017501524923411479934090551879093601080636524845172059167990328613338765350093703801 := rfl
  have hBridge19 : (q11EdgeS001G032082P05LogP4 * (q11EdgeS001G032082P05LogY ^ 2)) = q11EdgeS001G032082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P05LogY ^ 2) 4 q11EdgeS001G032082P05LogP4 q11EdgeS001G032082P05LogP5 q11EdgeS001G032082P05LogP4_exact hBridge19
theorem q11EdgeS001G032082P05LogP6_exact : (q11EdgeS001G032082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G032082P05LogP6 := by
  have hBridge1 : q11EdgeS001G032082P05LogP6 = N3.frac (1647540150554898968052917226404948409546638051491337774582007790093236755714190670292004474428355401994822507514193907222986423270337361) (33772468697213796175189488257672971853993247738986355440653262230468139416258926650697666021016188163779933225105882545768334555458698536883321793361) := rfl
  have hBridge2 : q11EdgeS001G032082P05LogP5 = N3.frac (47939850198686049498053551290230997021999556716819383180571017952120954215422107817493050880880114910093903907449) (5940217403737876098285164204806697397711017501524923411479934090551879093601080636524845172059167990328613338765350093703801) := rfl
  have hBridge3 : q11EdgeS001G032082P05LogY = N3.frac (185382898117) (2384406153669) := rfl
  have hInt4 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185382898117 : Int) * (185382898117 : Int) * (5685392705654594842161561 : Int) = (34366818914258002145689 : Int) * 2384406153669 * 2384406153669 := rfl
  have hBridge8 : (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogY) = N3.frac (34366818914258002145689) (5685392705654594842161561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P05LogY ^ 2) = (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogY) := pow_two q11EdgeS001G032082P05LogY
  have hBridge10 : (q11EdgeS001G032082P05LogY ^ 2) = N3.frac (34366818914258002145689) (5685392705654594842161561) := hBridge9.trans hBridge8
  have hInt11 : (5940217403737876098285164204806697397711017501524923411479934090551879093601080636524845172059167990328613338765350093703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33772468697213796175189488257672971853993247738986355440653262230468139416258926650697666021016188163779933225105882545768334555458698536883321793361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47939850198686049498053551290230997021999556716819383180571017952120954215422107817493050880880114910093903907449 : Int) * (34366818914258002145689 : Int) * (33772468697213796175189488257672971853993247738986355440653262230468139416258926650697666021016188163779933225105882545768334555458698536883321793361 : Int) = (1647540150554898968052917226404948409546638051491337774582007790093236755714190670292004474428355401994822507514193907222986423270337361 : Int) * 5940217403737876098285164204806697397711017501524923411479934090551879093601080636524845172059167990328613338765350093703801 * 5685392705654594842161561 := rfl
  have hBridge15 : (q11EdgeS001G032082P05LogP5 * (q11EdgeS001G032082P05LogY ^ 2)) = N3.frac (1647540150554898968052917226404948409546638051491337774582007790093236755714190670292004474428355401994822507514193907222986423270337361) (33772468697213796175189488257672971853993247738986355440653262230468139416258926650697666021016188163779933225105882545768334555458698536883321793361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33772468697213796175189488257672971853993247738986355440653262230468139416258926650697666021016188163779933225105882545768334555458698536883321793361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33772468697213796175189488257672971853993247738986355440653262230468139416258926650697666021016188163779933225105882545768334555458698536883321793361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1647540150554898968052917226404948409546638051491337774582007790093236755714190670292004474428355401994822507514193907222986423270337361 : Int) * 33772468697213796175189488257672971853993247738986355440653262230468139416258926650697666021016188163779933225105882545768334555458698536883321793361 = (1647540150554898968052917226404948409546638051491337774582007790093236755714190670292004474428355401994822507514193907222986423270337361 : Int) * 33772468697213796175189488257672971853993247738986355440653262230468139416258926650697666021016188163779933225105882545768334555458698536883321793361 := rfl
  have hBridge19 : (q11EdgeS001G032082P05LogP5 * (q11EdgeS001G032082P05LogY ^ 2)) = q11EdgeS001G032082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P05LogY ^ 2) 5 q11EdgeS001G032082P05LogP5 q11EdgeS001G032082P05LogP6 q11EdgeS001G032082P05LogP5_exact hBridge19
def q11EdgeS001G032082P05LogPositive : QI := ⟨((933438871493 : Rat) / 1099511627776), ((933438871495 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G032082P05LogPositive_exact : logPos q11EdgeS001G032082P05LogArgument q11EdgeS001G032082P05LogK = q11EdgeS001G032082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G032082P05LogArgument q11EdgeS001G032082P05LogK q11EdgeS001G032082P05LogDown q11EdgeS001G032082P05LogUp q11EdgeS001G032082P05LogY q11EdgeS001G032082P05LogH0 q11EdgeS001G032082P05LogP6 q11EdgeS001G032082P05LogPositive
    q11EdgeS001G032082P05LogDown_exact q11EdgeS001G032082P05LogUp_exact q11EdgeS001G032082P05LogY_exact q11EdgeS001G032082P05LogH0_exact q11EdgeS001G032082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P05LogDown = N3.frac (1284894525893) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G032082P05LogUp = N3.frac (642447262947) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G032082P05LogY = N3.frac (185382898117) (2384406153669) := rfl
  have hBridge7 : q11EdgeS001G032082P05LogH0 = N3.frac (763869524307165958235445778611358273514580796654649751370239821036326371869870620619168654327852363859587122182940605706382564) (762327900146360765946596072950192832706247246029031837806591541620824483678805348354021797080926558758838711808219928691987795) := rfl
  have hBridge8 : q11EdgeS001G032082P05LogP6 = N3.frac (1647540150554898968052917226404948409546638051491337774582007790093236755714190670292004474428355401994822507514193907222986423270337361) (33772468697213796175189488257672971853993247738986355440653262230468139416258926650697666021016188163779933225105882545768334555458698536883321793361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1284894525893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1284894525892 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G032082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2384406153669 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384406153668 rfl
  have hInt15 : (0 : Int) * 2384406153669 ≤ (185382898117 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185382898117 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G032082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (762327900146360765946596072950192832706247246029031837806591541620824483678805348354021797080926558758838711808219928691987795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1817699336222549576078771898166349425644954580051407738292357195291059233161123127885758773304719307892830935379776452150096072493842469855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (185382898117 : Int) * (763869524307165958235445778611358273514580796654649751370239821036326371869870620619168654327852363859587122182940605706382564 : Int) * (1817699336222549576078771898166349425644954580051407738292357195291059233161123127885758773304719307892830935379776452150096072493842469855 : Int) = (141608346199316601848572321874387168557938551340193629292588549889033605152312480044214902102500245884799452365325308943128587678637231988 : Int) * 2384406153669 * 762327900146360765946596072950192832706247246029031837806591541620824483678805348354021797080926558758838711808219928691987795 := rfl
  have hBridge21 : (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogH0) = N3.frac (141608346199316601848572321874387168557938551340193629292588549889033605152312480044214902102500245884799452365325308943128587678637231988) (1817699336222549576078771898166349425644954580051407738292357195291059233161123127885758773304719307892830935379776452150096072493842469855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1817699336222549576078771898166349425644954580051407738292357195291059233161123127885758773304719307892830935379776452150096072493842469855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1817699336222549576078771898166349425644954580051407738292357195291059233161123127885758773304719307892830935379776452150096072493842469855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (141608346199316601848572321874387168557938551340193629292588549889033605152312480044214902102500245884799452365325308943128587678637231988 : Int) * (1817699336222549576078771898166349425644954580051407738292357195291059233161123127885758773304719307892830935379776452150096072493842469855 : Int) = (283216692398633203697144643748774337115877102680387258585177099778067210304624960088429804205000491769598904730650617886257175357274463976 : Int) * 1 * 1817699336222549576078771898166349425644954580051407738292357195291059233161123127885758773304719307892830935379776452150096072493842469855 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogH0)) = N3.frac (283216692398633203697144643748774337115877102680387258585177099778067210304624960088429804205000491769598904730650617886257175357274463976) (1817699336222549576078771898166349425644954580051407738292357195291059233161123127885758773304719307892830935379776452150096072493842469855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (33772468697213796175189488257672971853993247738986355440653262230468139416258926650697666021016188163779933225105882545768334555458698536883321793361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (80527282186230251115045711383718451194840535699613886633120536591647768126772798216576418532566764938382474401440375746221156449717256346318559248343905229991509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (185382898117 : Int) * (1647540150554898968052917226404948409546638051491337774582007790093236755714190670292004474428355401994822507514193907222986423270337361 : Int) * (80527282186230251115045711383718451194840535699613886633120536591647768126772798216576418532566764938382474401440375746221156449717256346318559248343905229991509 : Int) = (305425767873985676409782392047262773191625592059494070573369862412154831415323426601854604122659941303872759472002276034101042505599188942481649237 : Int) * 2384406153669 * 33772468697213796175189488257672971853993247738986355440653262230468139416258926650697666021016188163779933225105882545768334555458698536883321793361 := rfl
  have hBridge31 : (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogP6) = N3.frac (305425767873985676409782392047262773191625592059494070573369862412154831415323426601854604122659941303872759472002276034101042505599188942481649237) (80527282186230251115045711383718451194840535699613886633120536591647768126772798216576418532566764938382474401440375746221156449717256346318559248343905229991509) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2384406153669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (185382898117 : Int) * (185382898117 : Int) * (5685392705654594842161561 : Int) = (34366818914258002145689 : Int) * 2384406153669 * 2384406153669 := rfl
  have hBridge36 : (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogY) = N3.frac (34366818914258002145689) (5685392705654594842161561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G032082P05LogY ^ 2) = (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogY) := pow_two q11EdgeS001G032082P05LogY
  have hBridge38 : (q11EdgeS001G032082P05LogY ^ 2) = N3.frac (34366818914258002145689) (5685392705654594842161561) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5685392705654594842161561 - (34366818914258002145689 : Int) * 1) * (5685392705654594842161561 : Int) = (5651025886740336840015872 : Int) * 1 * 5685392705654594842161561 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G032082P05LogY ^ 2)) = N3.frac (5651025886740336840015872) (5685392705654594842161561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (80527282186230251115045711383718451194840535699613886633120536591647768126772798216576418532566764938382474401440375746221156449717256346318559248343905229991509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5685392705654594842161561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (80040514311462505667668182743294169533623400827404633301195690193467166467699000292343117492429868460126390200480270053519087071276863765806298012853518643232768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5651025886740336840015872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (305425767873985676409782392047262773191625592059494070573369862412154831415323426601854604122659941303872759472002276034101042505599188942481649237 : Int) * 5685392705654594842161561 * (80040514311462505667668182743294169533623400827404633301195690193467166467699000292343117492429868460126390200480270053519087071276863765806298012853518643232768 : Int) = (305425767873985676409782392047262773191625592059494070573369862412154831415323426601854604122659941303872759472002276034101042505599188942481649237 : Int) * 80527282186230251115045711383718451194840535699613886633120536591647768126772798216576418532566764938382474401440375746221156449717256346318559248343905229991509 * (5651025886740336840015872 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogP6) / ((1 : Rat) - (q11EdgeS001G032082P05LogY ^ 2))) = N3.frac (305425767873985676409782392047262773191625592059494070573369862412154831415323426601854604122659941303872759472002276034101042505599188942481649237) (80040514311462505667668182743294169533623400827404633301195690193467166467699000292343117492429868460126390200480270053519087071276863765806298012853518643232768) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (80040514311462505667668182743294169533623400827404633301195690193467166467699000292343117492429868460126390200480270053519087071276863765806298012853518643232768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40020257155731252833834091371647084766811700413702316650597845096733583233849500146171558746214934230063195100240135026759543535638431882903149006426759321616384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (305425767873985676409782392047262773191625592059494070573369862412154831415323426601854604122659941303872759472002276034101042505599188942481649237 : Int) * (40020257155731252833834091371647084766811700413702316650597845096733583233849500146171558746214934230063195100240135026759543535638431882903149006426759321616384 : Int) = (305425767873985676409782392047262773191625592059494070573369862412154831415323426601854604122659941303872759472002276034101042505599188942481649237 : Int) * 1 * 80040514311462505667668182743294169533623400827404633301195690193467166467699000292343117492429868460126390200480270053519087071276863765806298012853518643232768 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogP6) / ((1 : Rat) - (q11EdgeS001G032082P05LogY ^ 2)))) = N3.frac (305425767873985676409782392047262773191625592059494070573369862412154831415323426601854604122659941303872759472002276034101042505599188942481649237) (40020257155731252833834091371647084766811700413702316650597845096733583233849500146171558746214934230063195100240135026759543535638431882903149006426759321616384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G032082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G032082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G032082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G032082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((642447262947 : Int) * 1099511627776 - (1284894525893 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G032082P05LogUp - q11EdgeS001G032082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1284894525893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1284894525893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1284894525893 : Int) = (1 : Int) * 1099511627776 * (1284894525893 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G032082P05LogUp - q11EdgeS001G032082P05LogDown) / q11EdgeS001G032082P05LogDown) = N3.frac (1) (1284894525893) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1817699336222549576078771898166349425644954580051407738292357195291059233161123127885758773304719307892830935379776452150096072493842469855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40020257155731252833834091371647084766811700413702316650597845096733583233849500146171558746214934230063195100240135026759543535638431882903149006426759321616384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1400709000450593849184193198007647966838409514479581082770924578385675413184732505116004556117522698052211828508404725936584023747345115901610215224936576256573440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((283216692398633203697144643748774337115877102680387258585177099778067210304624960088429804205000491769598904730650617886257175357274463976 : Int) * 40020257155731252833834091371647084766811700413702316650597845096733583233849500146171558746214934230063195100240135026759543535638431882903149006426759321616384 - (305425767873985676409782392047262773191625592059494070573369862412154831415323426601854604122659941303872759472002276034101042505599188942481649237 : Int) * 1817699336222549576078771898166349425644954580051407738292357195291059233161123127885758773304719307892830935379776452150096072493842469855) * (1400709000450593849184193198007647966838409514479581082770924578385675413184732505116004556117522698052211828508404725936584023747345115901610215224936576256573440 : Int) = (218245208222941775943828041564490659697999234244837215432669030586332475500847098084580368555794209471520119529006245584998285148026528859908431886926513523944033 : Int) * 1817699336222549576078771898166349425644954580051407738292357195291059233161123127885758773304719307892830935379776452150096072493842469855 * 40020257155731252833834091371647084766811700413702316650597845096733583233849500146171558746214934230063195100240135026759543535638431882903149006426759321616384 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogP6) / ((1 : Rat) - (q11EdgeS001G032082P05LogY ^ 2))))) = N3.frac (218245208222941775943828041564490659697999234244837215432669030586332475500847098084580368555794209471520119529006245584998285148026528859908431886926513523944033) (1400709000450593849184193198007647966838409514479581082770924578385675413184732505116004556117522698052211828508404725936584023747345115901610215224936576256573440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G032082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1400709000450593849184193198007647966838409514479581082770924578385675413184732505116004556117522698052211828508404725936584023747345115901610215224936576256573440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (133582019848880181234759635735287472423401786277731045033543069685523549383614779006576972591163892560216124392357323259027864813551436987076779863828332544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((218245208222941775943828041564490659697999234244837215432669030586332475500847098084580368555794209471520119529006245584998285148026528859908431886926513523944033 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1400709000450593849184193198007647966838409514479581082770924578385675413184732505116004556117522698052211828508404725936584023747345115901610215224936576256573440) * (133582019848880181234759635735287472423401786277731045033543069685523549383614779006576972591163892560216124392357323259027864813551436987076779863828332544000000000000000000000 : Int) = (113405485407849318169754163993979793513171719895865648399554038925910719997455267205841909737907936369553587779866886444280661191098924134360193899640581696290773853787119907473 : Int) * 1400709000450593849184193198007647966838409514479581082770924578385675413184732505116004556117522698052211828508404725936584023747345115901610215224936576256573440 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogP6) / ((1 : Rat) - (q11EdgeS001G032082P05LogY ^ 2))))) + ((q11EdgeS001G032082P05LogK : Rat) * L2.lo)) = N3.frac (113405485407849318169754163993979793513171719895865648399554038925910719997455267205841909737907936369553587779866886444280661191098924134360193899640581696290773853787119907473) (133582019848880181234759635735287472423401786277731045033543069685523549383614779006576972591163892560216124392357323259027864813551436987076779863828332544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1817699336222549576078771898166349425644954580051407738292357195291059233161123127885758773304719307892830935379776452150096072493842469855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40020257155731252833834091371647084766811700413702316650597845096733583233849500146171558746214934230063195100240135026759543535638431882903149006426759321616384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1400709000450593849184193198007647966838409514479581082770924578385675413184732505116004556117522698052211828508404725936584023747345115901610215224936576256573440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((283216692398633203697144643748774337115877102680387258585177099778067210304624960088429804205000491769598904730650617886257175357274463976 : Int) * 40020257155731252833834091371647084766811700413702316650597845096733583233849500146171558746214934230063195100240135026759543535638431882903149006426759321616384 + (305425767873985676409782392047262773191625592059494070573369862412154831415323426601854604122659941303872759472002276034101042505599188942481649237 : Int) * 1817699336222549576078771898166349425644954580051407738292357195291059233161123127885758773304719307892830935379776452150096072493842469855) * (1400709000450593849184193198007647966838409514479581082770924578385675413184732505116004556117522698052211828508404725936584023747345115901610215224936576256573440 : Int) = (218245208222963155747579220561839344465442542638960629224113195171272611391215948922779441195656339293808705724897516678161325307348915932883823830152487239390623 : Int) * 1817699336222549576078771898166349425644954580051407738292357195291059233161123127885758773304719307892830935379776452150096072493842469855 * 40020257155731252833834091371647084766811700413702316650597845096733583233849500146171558746214934230063195100240135026759543535638431882903149006426759321616384 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogP6) / ((1 : Rat) - (q11EdgeS001G032082P05LogY ^ 2))))) = N3.frac (218245208222963155747579220561839344465442542638960629224113195171272611391215948922779441195656339293808705724897516678161325307348915932883823830152487239390623) (1400709000450593849184193198007647966838409514479581082770924578385675413184732505116004556117522698052211828508404725936584023747345115901610215224936576256573440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1400709000450593849184193198007647966838409514479581082770924578385675413184732505116004556117522698052211828508404725936584023747345115901610215224936576256573440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1284894525893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1400709000450593849184193198007647966838409514479581082770924578385675413184732505116004556117522698052211828508404725936584023747345115901610215224936576256573440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((218245208222963155747579220561839344465442542638960629224113195171272611391215948922779441195656339293808705724897516678161325307348915932883823830152487239390623 : Int) * 1284894525893 + (1 : Int) * 1400709000450593849184193198007647966838409514479581082770924578385675413184732505116004556117522698052211828508404725936584023747345115901610215224936576256573440) * (1400709000450593849184193198007647966838409514479581082770924578385675413184732505116004556117522698052211828508404725936584023747345115901610215224936576256573440 : Int) = (218245208224053291141748717036416378596870845275297985599906236891321763536511129900717016182068356337193330216397892677972336221342304828016090684934591563404703 : Int) * 1400709000450593849184193198007647966838409514479581082770924578385675413184732505116004556117522698052211828508404725936584023747345115901610215224936576256573440 * 1284894525893 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogP6) / ((1 : Rat) - (q11EdgeS001G032082P05LogY ^ 2))))) + ((q11EdgeS001G032082P05LogUp - q11EdgeS001G032082P05LogDown) / q11EdgeS001G032082P05LogDown)) = N3.frac (218245208224053291141748717036416378596870845275297985599906236891321763536511129900717016182068356337193330216397892677972336221342304828016090684934591563404703) (1400709000450593849184193198007647966838409514479581082770924578385675413184732505116004556117522698052211828508404725936584023747345115901610215224936576256573440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G032082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1400709000450593849184193198007647966838409514479581082770924578385675413184732505116004556117522698052211828508404725936584023747345115901610215224936576256573440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (133582019848880181234759635735287472423401786277731045033543069685523549383614779006576972591163892560216124392357323259027864813551436987076779863828332544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((218245208224053291141748717036416378596870845275297985599906236891321763536511129900717016182068356337193330216397892677972336221342304828016090684934591563404703 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1400709000450593849184193198007647966838409514479581082770924578385675413184732505116004556117522698052211828508404725936584023747345115901610215224936576256573440) * (133582019848880181234759635735287472423401786277731045033543069685523549383614779006576972591163892560216124392357323259027864813551436987076779863828332544000000000000000000000 : Int) = (113405485407955320519542961799038874852822427543996868085497224333498617214102888016781920098574104522437996277058236407566704634952701132312106095013680370622656351119209958767 : Int) * 1400709000450593849184193198007647966838409514479581082770924578385675413184732505116004556117522698052211828508404725936584023747345115901610215224936576256573440 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogP6) / ((1 : Rat) - (q11EdgeS001G032082P05LogY ^ 2))))) + ((q11EdgeS001G032082P05LogUp - q11EdgeS001G032082P05LogDown) / q11EdgeS001G032082P05LogDown)) + ((q11EdgeS001G032082P05LogK : Rat) * L2.hi)) = N3.frac (113405485407955320519542961799038874852822427543996868085497224333498617214102888016781920098574104522437996277058236407566704634952701132312106095013680370622656351119209958767) (133582019848880181234759635735287472423401786277731045033543069685523549383614779006576972591163892560216124392357323259027864813551436987076779863828332544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (133582019848880181234759635735287472423401786277731045033543069685523549383614779006576972591163892560216124392357323259027864813551436987076779863828332544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (933438871493 : Int) * 133582019848880181234759635735287472423401786277731045033543069685523549383614779006576972591163892560216124392357323259027864813551436987076779863828332544000000000000000000000 ≤ (113405485407849318169754163993979793513171719895865648399554038925910719997455267205841909737907936369553587779866886444280661191098924134360193899640581696290773853787119907473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17576296610784256920278693279282172107124531713345273237202072132960362304472512111204715699659485318212098030807455819912882487259105856496221684894253196176831648532736770048 rfl
  have hInt114 : (113405485407849318169754163993979793513171719895865648399554038925910719997455267205841909737907936369553587779866886444280661191098924134360193899640581696290773853787119907473 : Int) * 1099511627776 < ((933438871493 : Int)+1) * 133582019848880181234759635735287472423401786277731045033543069685523549383614779006576972591163892560216124392357323259027864813551436987076779863828332544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116005723238095924314480942456005300316277254564385771796340997552563187079142266895372256891504407242004026361549867439114982326292331130580558178934079347823168351467263229951 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogP6) / ((1 : Rat) - (q11EdgeS001G032082P05LogY ^ 2))))) + ((q11EdgeS001G032082P05LogK : Rat) * L2.lo))) = N3.frac (933438871493) 1099511627776 := root129_rdn_cert (933438871493 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (133582019848880181234759635735287472423401786277731045033543069685523549383614779006576972591163892560216124392357323259027864813551436987076779863828332544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((933438871495 : Int)-1) * 133582019848880181234759635735287472423401786277731045033543069685523549383614779006576972591163892560216124392357323259027864813551436987076779863828332544000000000000000000000 < (113405485407955320519542961799038874852822427543996868085497224333498617214102888016781920098574104522437996277058236407566704634952701132312106095013680370622656351119209958767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545092926266080136165509154530997150772746771261521555197892920642096555121673446991132618962809075783095917965597415204227217521264975920900876781754548147141187014011912191 rfl
  have hInt118 : (113405485407955320519542961799038874852822427543996868085497224333498617214102888016781920098574104522437996277058236407566704634952701132312106095013680370622656351119209958767 : Int) * 1099511627776 ≤ (933438871495 : Int) * 133582019848880181234759635735287472423401786277731045033543069685523549383614779006576972591163892560216124392357323259027864813551436987076779863828332544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133036926922614101098594126580756475272629039506469523478345176764881452828493105559585839972201083484433028474391725843823637596030172011155878987046577995852858812985988087808 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogP6) / ((1 : Rat) - (q11EdgeS001G032082P05LogY ^ 2))))) + ((q11EdgeS001G032082P05LogUp - q11EdgeS001G032082P05LogDown) / q11EdgeS001G032082P05LogDown)) + ((q11EdgeS001G032082P05LogK : Rat) * L2.hi))) = N3.frac (933438871495) 1099511627776 := root129_rup_cert (933438871495 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G032082P05LogPositive.lo = N3.frac (933438871493) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G032082P05LogPositive.hi = N3.frac (933438871495) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (933438871493 : Int) * 1099511627776 = (933438871493 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogP6) / ((1 : Rat) - (q11EdgeS001G032082P05LogY ^ 2))))) + ((q11EdgeS001G032082P05LogK : Rat) * L2.lo))) = q11EdgeS001G032082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (933438871495 : Int) * 1099511627776 = (933438871495 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G032082P05LogY * q11EdgeS001G032082P05LogP6) / ((1 : Rat) - (q11EdgeS001G032082P05LogY ^ 2))))) + ((q11EdgeS001G032082P05LogUp - q11EdgeS001G032082P05LogDown) / q11EdgeS001G032082P05LogDown)) + ((q11EdgeS001G032082P05LogK : Rat) * L2.hi))) = q11EdgeS001G032082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G032082P05LogValue : QI := ⟨((933438871493 : Rat) / 1099511627776), ((933438871495 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G032082P05LogValue_exact : logI q11EdgeS001G032082P05LogArgument = q11EdgeS001G032082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G032082P05LogArgument q11EdgeS001G032082P05LogK q11EdgeS001G032082P05LogPositive q11EdgeS001G032082P05LogValue q11EdgeS001G032082P05LogK_exact q11EdgeS001G032082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P05LogArgument = N3.frac (14698222891566647146887949159023449685459929) (6288791278676932540869458699515336506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6288791278676932540869458699515336506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6288791278676932540869458699515336506249999 rfl
  have hInt7 : (0 : Int) * 6288791278676932540869458699515336506250000 < (14698222891566647146887949159023449685459929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14698222891566647146887949159023449685459928 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G032082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082P05LogPositive.lo = N3.frac (933438871493) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G032082P05LogPositive.hi = N3.frac (933438871495) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G032082P05LogValue.lo = N3.frac (933438871493) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G032082P05LogValue.hi = N3.frac (933438871495) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (933438871493 : Int) * 1099511627776 = (933438871493 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G032082P05LogPositive.lo = q11EdgeS001G032082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (933438871495 : Int) * 1099511627776 = (933438871495 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G032082P05LogPositive.hi = q11EdgeS001G032082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G032082P05AtanMagnitude : Rat := ((123243823855980579067 : Rat) / 10279918775000000000)
def q11EdgeS001G032082P05AtanReduced : Rat := ((10279918775000000000 : Rat) / 123243823855980579067)
def q11EdgeS001G032082P05AtanRatio : Rat := ((10279918775000000000 : Rat) / 123243823855980579067)
def q11EdgeS001G032082P05AtanDown : Rat := ((22927903955 : Rat) / 274877906944)
def q11EdgeS001G032082P05AtanUp : Rat := ((91711615821 : Rat) / 1099511627776)
def q11EdgeS001G032082P05AtanIndex : Nat := 0
theorem q11EdgeS001G032082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G032082P05AtanArgument = q11EdgeS001G032082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G032082P05AtanArgument = N3.frac (123243823855980579067) (10279918775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10279918775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10279918774999999999 rfl
  have hInt5 : (0 : Int) * 10279918775000000000 ≤ (123243823855980579067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123243823855980579067 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G032082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G032082P05AtanMagnitude = N3.frac (123243823855980579067) (10279918775000000000) := rfl
  have hInt8 : (10279918775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10279918775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (123243823855980579067 : Int) * 10279918775000000000 = (123243823855980579067 : Int) * 10279918775000000000 := rfl
  have hBridge11 : q11EdgeS001G032082P05AtanArgument = q11EdgeS001G032082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G032082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G032082P05AtanMagnitude = q11EdgeS001G032082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G032082P05AtanMagnitude = N3.frac (123243823855980579067) (10279918775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10279918775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10279918774999999999 rfl
  have hInt5 : (1 : Int) * 10279918775000000000 < (123243823855980579067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112963905080980579066 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G032082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10279918775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (123243823855980579067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (123243823855980579067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10279918775000000000 * (123243823855980579067 : Int) = (10279918775000000000 : Int) * 1 * (123243823855980579067 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G032082P05AtanMagnitude) = N3.frac (10279918775000000000) (123243823855980579067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G032082P05AtanReduced = N3.frac (10279918775000000000) (123243823855980579067) := rfl
  have hInt14 : (123243823855980579067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (123243823855980579067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10279918775000000000 : Int) * 123243823855980579067 = (10279918775000000000 : Int) * 123243823855980579067 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G032082P05AtanMagnitude) = q11EdgeS001G032082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G032082P05AtanIndex_exact : atIdx q11EdgeS001G032082P05AtanReduced = q11EdgeS001G032082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G032082P05AtanReduced = N3.frac (10279918775000000000) (123243823855980579067) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (123243823855980579067 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123243823855980579066 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (10279918775000000000 : Int) * 8 < (1 : Int) * 123243823855980579067 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41004473655980579066 rfl
  have hBridge13 : q11EdgeS001G032082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G032082P05AtanIndex]
theorem q11EdgeS001G032082P05AtanRatio_exact : (q11EdgeS001G032082P05AtanReduced - (q11EdgeS001G032082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G032082P05AtanReduced * ((q11EdgeS001G032082P05AtanIndex : Rat) / 4)) = q11EdgeS001G032082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G032082P05AtanReduced = N3.frac (10279918775000000000) (123243823855980579067) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G032082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G032082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G032082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G032082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (123243823855980579067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123243823855980579067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10279918775000000000 : Int) * 1 - (0 : Int) * 123243823855980579067) * (123243823855980579067 : Int) = (10279918775000000000 : Int) * 123243823855980579067 * 1 := rfl
  have hBridge16 : (q11EdgeS001G032082P05AtanReduced - ((q11EdgeS001G032082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (10279918775000000000) (123243823855980579067) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (123243823855980579067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10279918775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 123243823855980579067 * 1 := rfl
  have hBridge22 : (q11EdgeS001G032082P05AtanReduced * ((q11EdgeS001G032082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G032082P05AtanReduced * ((q11EdgeS001G032082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (123243823855980579067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123243823855980579067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (10279918775000000000 : Int) * 1 * (123243823855980579067 : Int) = (10279918775000000000 : Int) * 123243823855980579067 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082P05AtanReduced - ((q11EdgeS001G032082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082P05AtanReduced * ((q11EdgeS001G032082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10279918775000000000) (123243823855980579067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G032082P05AtanRatio = N3.frac (10279918775000000000) (123243823855980579067) := rfl
  have hInt35 : (123243823855980579067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (123243823855980579067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10279918775000000000 : Int) * 123243823855980579067 = (10279918775000000000 : Int) * 123243823855980579067 := rfl
  have hBridge38 : ((q11EdgeS001G032082P05AtanReduced - ((q11EdgeS001G032082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082P05AtanReduced * ((q11EdgeS001G032082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G032082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G032082P05AtanDown_exact : rdn q11EdgeS001G032082P05AtanRatio = q11EdgeS001G032082P05AtanDown := by
  have hBridge1 : q11EdgeS001G032082P05AtanRatio = N3.frac (10279918775000000000) (123243823855980579067) := rfl
  have hInt2 : 0 < (123243823855980579067 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (91711615820 : Int) * 123243823855980579067 ≤ (10279918775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37872017626161960060 rfl
  have hInt4 : (10279918775000000000 : Int) * 1099511627776 < ((91711615820 : Int)+1) * 123243823855980579067 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85371806229818619006 rfl
  have hBridge5 : (rdn q11EdgeS001G032082P05AtanRatio) = N3.frac (91711615820) 1099511627776 := root129_rdn_cert (91711615820 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082P05AtanDown = N3.frac (22927903955) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91711615820 : Int) * 274877906944 = (22927903955 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G032082P05AtanRatio) = q11EdgeS001G032082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G032082P05AtanUp_exact : rup q11EdgeS001G032082P05AtanRatio = q11EdgeS001G032082P05AtanUp := by
  have hBridge1 : q11EdgeS001G032082P05AtanRatio = N3.frac (10279918775000000000) (123243823855980579067) := rfl
  have hInt2 : 0 < (123243823855980579067 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((91711615821 : Int)-1) * 123243823855980579067 < (10279918775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37872017626161960059 rfl
  have hInt4 : (10279918775000000000 : Int) * 1099511627776 ≤ (91711615821 : Int) * 123243823855980579067 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85371806229818619007 rfl
  have hBridge5 : (rup q11EdgeS001G032082P05AtanRatio) = N3.frac (91711615821) 1099511627776 := root129_rup_cert (91711615821 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082P05AtanUp = N3.frac (91711615821) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91711615821 : Int) * 1099511627776 = (91711615821 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G032082P05AtanRatio) = q11EdgeS001G032082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G032082P05AtanH0 : Rat := ((154787089386477011458228045883782836656261512545355933369839897619073983722306420326536469421108619011891012631085563 : Rat) / (63 * 2 ^ 380))
def q11EdgeS001G032082P05AtanH1 : Rat := ((681601026339614842983111632553888274994846182316952300262623647861623283001853935575171762621 : Rat) / (63 * 2 ^ 304))
def q11EdgeS001G032082P05AtanH2 : Rat := ((27041301033835829855694378301763003264851064891476986592409985925546103 : Rat) / (315 * 2 ^ 228))
def q11EdgeS001G032082P05AtanH3 : Rat := ((51104460213459628004562720808075830640462103789 : Rat) / (63 * 2 ^ 152))
def q11EdgeS001G032082P05AtanH4 : Rat := ((75127754724284565075661 : Rat) / (9 * 2 ^ 76))
def q11EdgeS001G032082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082P05AtanP1 : Rat := ((525688779769704642025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G032082P05AtanP2 : Rat := ((276348693175761028505953910904833396100625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G032082P05AtanP3 : Rat := ((145273407306518319426004808506957728768714450374771596503765625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G032082P05AtanP4 : Rat := ((76368600219950910046804151135049056048815246160900173015103419086490536955125390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G032082P05AtanP5 : Rat := ((40146116262346391436690958542963767524091182267775549464836388160653247873314995650149119155003916015625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G032082P05AtanP6 : Rat := ((21104362870445570235813486004118981686845388955689303655101151320823434191296863090200712893481980247543810836154804931640625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G032082P05AtanH6_exact : hsum (-q11EdgeS001G032082P05AtanDown ^ 2) 6 0 = q11EdgeS001G032082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G032082P05AtanDown = N3.frac (22927903955) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22927903955 : Int) * (22927903955 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (525688779769704642025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanDown) = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P05AtanDown ^ 2) = (q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanDown) := pow_two q11EdgeS001G032082P05AtanDown
  have hBridge8 : (q11EdgeS001G032082P05AtanDown ^ 2) = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P05AtanDown ^ 2)) = N3.frac (-525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G032082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G032082P05AtanH5_exact : hsum (-q11EdgeS001G032082P05AtanDown ^ 2) 5 1 = q11EdgeS001G032082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G032082P05AtanDown = N3.frac (22927903955) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22927903955 : Int) * (22927903955 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (525688779769704642025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanDown) = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P05AtanDown ^ 2) = (q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanDown) := pow_two q11EdgeS001G032082P05AtanDown
  have hBridge8 : (q11EdgeS001G032082P05AtanDown ^ 2) = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P05AtanDown ^ 2)) = N3.frac (-525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-525688779769704642025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P05AtanDown ^ 2)) * q11EdgeS001G032082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082P05AtanDown ^ 2)) * q11EdgeS001G032082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082P05AtanDown ^ 2)) * q11EdgeS001G032082P05AtanH6)) = q11EdgeS001G032082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P05AtanDown ^ 2) 5 0 q11EdgeS001G032082P05AtanH6 q11EdgeS001G032082P05AtanH5 q11EdgeS001G032082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8bd6382bfa585489 : q11EdgeS001G032082P05AtanH4 = N3.frac (75127754724284565075661) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G032082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P05AtanH4_exact : hsum (-q11EdgeS001G032082P05AtanDown ^ 2) 4 2 = q11EdgeS001G032082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G032082P05AtanDown = N3.frac (22927903955) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22927903955 : Int) * (22927903955 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (525688779769704642025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanDown) = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P05AtanDown ^ 2) = (q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanDown) := pow_two q11EdgeS001G032082P05AtanDown
  have hBridge8 : (q11EdgeS001G032082P05AtanDown ^ 2) = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P05AtanDown ^ 2)) = N3.frac (-525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P05AtanH4 = N3.frac (75127754724284565075661) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8bd6382bfa585489
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-525688779769704642025 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-47789889069973149275 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P05AtanDown ^ 2)) * q11EdgeS001G032082P05AtanH5) = N3.frac (-47789889069973149275) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-47789889069973149275 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75127754724284565075661 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082P05AtanDown ^ 2)) * q11EdgeS001G032082P05AtanH5)) = N3.frac (75127754724284565075661) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75127754724284565075661 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75127754724284565075661 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082P05AtanDown ^ 2)) * q11EdgeS001G032082P05AtanH5)) = q11EdgeS001G032082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P05AtanDown ^ 2) 4 1 q11EdgeS001G032082P05AtanH5 q11EdgeS001G032082P05AtanH4 q11EdgeS001G032082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b46a0da76c9d72d5 : q11EdgeS001G032082P05AtanH3 = N3.frac (51104460213459628004562720808075830640462103789) (((63 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G032082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P05AtanH3_exact : hsum (-q11EdgeS001G032082P05AtanDown ^ 2) 3 3 = q11EdgeS001G032082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G032082P05AtanDown = N3.frac (22927903955) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22927903955 : Int) * (22927903955 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (525688779769704642025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanDown) = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P05AtanDown ^ 2) = (q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanDown) := pow_two q11EdgeS001G032082P05AtanDown
  have hBridge8 : (q11EdgeS001G032082P05AtanDown ^ 2) = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P05AtanDown ^ 2)) = N3.frac (-525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P05AtanH3 = N3.frac (51104460213459628004562720808075830640462103789) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b46a0da76c9d72d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P05AtanH4 = N3.frac (75127754724284565075661) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8bd6382bfa585489
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-525688779769704642025 : Int) * (75127754724284565075661 : Int) * (((9 * 2 ^ 152 : Nat) : Int) : Int) = (-39493817707846816219367727443713467045253525 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P05AtanDown ^ 2)) * q11EdgeS001G032082P05AtanH4) = N3.frac (-39493817707846816219367727443713467045253525) (((9 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 152 : Nat) : Int) + (-39493817707846816219367727443713467045253525 : Int) * 7) * (((63 * 2 ^ 152 : Nat) : Int) : Int) = (51104460213459628004562720808075830640462103789 : Int) * 7 * ((9 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082P05AtanDown ^ 2)) * q11EdgeS001G032082P05AtanH4)) = N3.frac (51104460213459628004562720808075830640462103789) (((63 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (51104460213459628004562720808075830640462103789 : Int) * ((63 * 2 ^ 152 : Nat) : Int) = (51104460213459628004562720808075830640462103789 : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082P05AtanDown ^ 2)) * q11EdgeS001G032082P05AtanH4)) = q11EdgeS001G032082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P05AtanDown ^ 2) 3 2 q11EdgeS001G032082P05AtanH4 q11EdgeS001G032082P05AtanH3 q11EdgeS001G032082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2b54c94b58c4e2d6 : q11EdgeS001G032082P05AtanH2 = N3.frac (27041301033835829855694378301763003264851064891476986592409985925546103) (((315 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G032082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P05AtanH2_exact : hsum (-q11EdgeS001G032082P05AtanDown ^ 2) 2 4 = q11EdgeS001G032082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G032082P05AtanDown = N3.frac (22927903955) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22927903955 : Int) * (22927903955 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (525688779769704642025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanDown) = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P05AtanDown ^ 2) = (q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanDown) := pow_two q11EdgeS001G032082P05AtanDown
  have hBridge8 : (q11EdgeS001G032082P05AtanDown ^ 2) = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P05AtanDown ^ 2)) = N3.frac (-525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P05AtanH2 = N3.frac (27041301033835829855694378301763003264851064891476986592409985925546103) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2b54c94b58c4e2d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P05AtanH3 = N3.frac (51104460213459628004562720808075830640462103789) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b46a0da76c9d72d5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-525688779769704642025 : Int) * (51104460213459628004562720808075830640462103789 : Int) * (((63 * 2 ^ 228 : Nat) : Int) : Int) = (-26865041330403011465994581190556890835035337288782093708490641132725 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P05AtanDown ^ 2)) * q11EdgeS001G032082P05AtanH3) = N3.frac (-26865041330403011465994581190556890835035337288782093708490641132725) (((63 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 228 : Nat) : Int) + (-26865041330403011465994581190556890835035337288782093708490641132725 : Int) * 5) * (((315 * 2 ^ 228 : Nat) : Int) : Int) = (27041301033835829855694378301763003264851064891476986592409985925546103 : Int) * 5 * ((63 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082P05AtanDown ^ 2)) * q11EdgeS001G032082P05AtanH3)) = N3.frac (27041301033835829855694378301763003264851064891476986592409985925546103) (((315 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (27041301033835829855694378301763003264851064891476986592409985925546103 : Int) * ((315 * 2 ^ 228 : Nat) : Int) = (27041301033835829855694378301763003264851064891476986592409985925546103 : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082P05AtanDown ^ 2)) * q11EdgeS001G032082P05AtanH3)) = q11EdgeS001G032082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P05AtanDown ^ 2) 2 3 q11EdgeS001G032082P05AtanH3 q11EdgeS001G032082P05AtanH2 q11EdgeS001G032082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7bf197ca78a69822 : q11EdgeS001G032082P05AtanH1 = N3.frac (681601026339614842983111632553888274994846182316952300262623647861623283001853935575171762621) (((63 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G032082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P05AtanH1_exact : hsum (-q11EdgeS001G032082P05AtanDown ^ 2) 1 5 = q11EdgeS001G032082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G032082P05AtanDown = N3.frac (22927903955) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22927903955 : Int) * (22927903955 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (525688779769704642025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanDown) = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P05AtanDown ^ 2) = (q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanDown) := pow_two q11EdgeS001G032082P05AtanDown
  have hBridge8 : (q11EdgeS001G032082P05AtanDown ^ 2) = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P05AtanDown ^ 2)) = N3.frac (-525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P05AtanH1 = N3.frac (681601026339614842983111632553888274994846182316952300262623647861623283001853935575171762621) (((63 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7bf197ca78a69822
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P05AtanH2 = N3.frac (27041301033835829855694378301763003264851064891476986592409985925546103) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2b54c94b58c4e2d6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-525688779769704642025 : Int) * (27041301033835829855694378301763003264851064891476986592409985925546103 : Int) * (((63 * 2 ^ 304 : Nat) : Int) : Int) = (-2843061708772482003086118751662787118447197954802279951119543121448833718627197702449755715 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P05AtanDown ^ 2)) * q11EdgeS001G032082P05AtanH2) = N3.frac (-2843061708772482003086118751662787118447197954802279951119543121448833718627197702449755715) (((63 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 304 : Nat) : Int) + (-2843061708772482003086118751662787118447197954802279951119543121448833718627197702449755715 : Int) * 3) * (((63 * 2 ^ 304 : Nat) : Int) : Int) = (681601026339614842983111632553888274994846182316952300262623647861623283001853935575171762621 : Int) * 3 * ((63 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082P05AtanDown ^ 2)) * q11EdgeS001G032082P05AtanH2)) = N3.frac (681601026339614842983111632553888274994846182316952300262623647861623283001853935575171762621) (((63 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (681601026339614842983111632553888274994846182316952300262623647861623283001853935575171762621 : Int) * ((63 * 2 ^ 304 : Nat) : Int) = (681601026339614842983111632553888274994846182316952300262623647861623283001853935575171762621 : Int) * ((63 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082P05AtanDown ^ 2)) * q11EdgeS001G032082P05AtanH2)) = q11EdgeS001G032082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P05AtanDown ^ 2) 1 4 q11EdgeS001G032082P05AtanH2 q11EdgeS001G032082P05AtanH1 q11EdgeS001G032082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3730ab5fb2ce8bfe : q11EdgeS001G032082P05AtanH0 = N3.frac (154787089386477011458228045883782836656261512545355933369839897619073983722306420326536469421108619011891012631085563) (((63 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G032082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P05AtanH0_exact : hsum (-q11EdgeS001G032082P05AtanDown ^ 2) 0 6 = q11EdgeS001G032082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G032082P05AtanDown = N3.frac (22927903955) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22927903955 : Int) * (22927903955 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (525688779769704642025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanDown) = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P05AtanDown ^ 2) = (q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanDown) := pow_two q11EdgeS001G032082P05AtanDown
  have hBridge8 : (q11EdgeS001G032082P05AtanDown ^ 2) = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P05AtanDown ^ 2)) = N3.frac (-525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P05AtanH0 = N3.frac (154787089386477011458228045883782836656261512545355933369839897619073983722306420326536469421108619011891012631085563) (((63 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3730ab5fb2ce8bfe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P05AtanH1 = N3.frac (681601026339614842983111632553888274994846182316952300262623647861623283001853935575171762621) (((63 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7bf197ca78a69822
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-525688779769704642025 : Int) * (681601026339614842983111632553888274994846182316952300262623647861623283001853935575171762621 : Int) * (((63 * 2 ^ 380 : Nat) : Int) : Int) = (-358310011826250440120674510532642701239960832101762885206507660143545752963846455907203957500736323785085080747525 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((63 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P05AtanDown ^ 2)) * q11EdgeS001G032082P05AtanH1) = N3.frac (-358310011826250440120674510532642701239960832101762885206507660143545752963846455907203957500736323785085080747525) (((63 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 380 : Nat) : Int) + (-358310011826250440120674510532642701239960832101762885206507660143545752963846455907203957500736323785085080747525 : Int) * 1) * (((63 * 2 ^ 380 : Nat) : Int) : Int) = (154787089386477011458228045883782836656261512545355933369839897619073983722306420326536469421108619011891012631085563 : Int) * 1 * ((63 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082P05AtanDown ^ 2)) * q11EdgeS001G032082P05AtanH1)) = N3.frac (154787089386477011458228045883782836656261512545355933369839897619073983722306420326536469421108619011891012631085563) (((63 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (154787089386477011458228045883782836656261512545355933369839897619073983722306420326536469421108619011891012631085563 : Int) * ((63 * 2 ^ 380 : Nat) : Int) = (154787089386477011458228045883782836656261512545355933369839897619073983722306420326536469421108619011891012631085563 : Int) * ((63 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082P05AtanDown ^ 2)) * q11EdgeS001G032082P05AtanH1)) = q11EdgeS001G032082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P05AtanDown ^ 2) 0 5 q11EdgeS001G032082P05AtanH1 q11EdgeS001G032082P05AtanH0 q11EdgeS001G032082P05AtanH1_exact hBridge33
theorem q11EdgeS001G032082P05AtanP0_exact : (q11EdgeS001G032082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G032082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G032082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_990058a52e1f299e : q11EdgeS001G032082P05AtanP1 = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G032082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P05AtanP1_exact : (q11EdgeS001G032082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G032082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G032082P05AtanP1 = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_990058a52e1f299e
  have hBridge2 : q11EdgeS001G032082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082P05AtanDown = N3.frac (22927903955) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22927903955 : Int) * (22927903955 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (525688779769704642025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanDown) = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P05AtanDown ^ 2) = (q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanDown) := pow_two q11EdgeS001G032082P05AtanDown
  have hBridge10 : (q11EdgeS001G032082P05AtanDown ^ 2) = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (525688779769704642025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (525688779769704642025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P05AtanP0 * (q11EdgeS001G032082P05AtanDown ^ 2)) = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (525688779769704642025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (525688779769704642025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P05AtanP0 * (q11EdgeS001G032082P05AtanDown ^ 2)) = q11EdgeS001G032082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P05AtanDown ^ 2) 0 q11EdgeS001G032082P05AtanP0 q11EdgeS001G032082P05AtanP1 q11EdgeS001G032082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c3e0cc7af32bdd0c : q11EdgeS001G032082P05AtanP2 = N3.frac (276348693175761028505953910904833396100625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G032082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P05AtanP2_exact : (q11EdgeS001G032082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G032082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G032082P05AtanP2 = N3.frac (276348693175761028505953910904833396100625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c3e0cc7af32bdd0c
  have hBridge2 : q11EdgeS001G032082P05AtanP1 = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_990058a52e1f299e
  have hBridge3 : q11EdgeS001G032082P05AtanDown = N3.frac (22927903955) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22927903955 : Int) * (22927903955 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (525688779769704642025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanDown) = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P05AtanDown ^ 2) = (q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanDown) := pow_two q11EdgeS001G032082P05AtanDown
  have hBridge10 : (q11EdgeS001G032082P05AtanDown ^ 2) = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (525688779769704642025 : Int) * (525688779769704642025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (276348693175761028505953910904833396100625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P05AtanP1 * (q11EdgeS001G032082P05AtanDown ^ 2)) = N3.frac (276348693175761028505953910904833396100625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (276348693175761028505953910904833396100625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (276348693175761028505953910904833396100625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P05AtanP1 * (q11EdgeS001G032082P05AtanDown ^ 2)) = q11EdgeS001G032082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P05AtanDown ^ 2) 1 q11EdgeS001G032082P05AtanP1 q11EdgeS001G032082P05AtanP2 q11EdgeS001G032082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9b9677bcbe3263a1 : q11EdgeS001G032082P05AtanP3 = N3.frac (145273407306518319426004808506957728768714450374771596503765625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G032082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P05AtanP3_exact : (q11EdgeS001G032082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G032082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G032082P05AtanP3 = N3.frac (145273407306518319426004808506957728768714450374771596503765625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9b9677bcbe3263a1
  have hBridge2 : q11EdgeS001G032082P05AtanP2 = N3.frac (276348693175761028505953910904833396100625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c3e0cc7af32bdd0c
  have hBridge3 : q11EdgeS001G032082P05AtanDown = N3.frac (22927903955) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22927903955 : Int) * (22927903955 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (525688779769704642025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanDown) = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P05AtanDown ^ 2) = (q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanDown) := pow_two q11EdgeS001G032082P05AtanDown
  have hBridge10 : (q11EdgeS001G032082P05AtanDown ^ 2) = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (276348693175761028505953910904833396100625 : Int) * (525688779769704642025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (145273407306518319426004808506957728768714450374771596503765625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P05AtanP2 * (q11EdgeS001G032082P05AtanDown ^ 2)) = N3.frac (145273407306518319426004808506957728768714450374771596503765625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (145273407306518319426004808506957728768714450374771596503765625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (145273407306518319426004808506957728768714450374771596503765625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P05AtanP2 * (q11EdgeS001G032082P05AtanDown ^ 2)) = q11EdgeS001G032082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P05AtanDown ^ 2) 2 q11EdgeS001G032082P05AtanP2 q11EdgeS001G032082P05AtanP3 q11EdgeS001G032082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f38194ba27714055 : q11EdgeS001G032082P05AtanP4 = N3.frac (76368600219950910046804151135049056048815246160900173015103419086490536955125390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G032082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P05AtanP4_exact : (q11EdgeS001G032082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G032082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G032082P05AtanP4 = N3.frac (76368600219950910046804151135049056048815246160900173015103419086490536955125390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f38194ba27714055
  have hBridge2 : q11EdgeS001G032082P05AtanP3 = N3.frac (145273407306518319426004808506957728768714450374771596503765625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9b9677bcbe3263a1
  have hBridge3 : q11EdgeS001G032082P05AtanDown = N3.frac (22927903955) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22927903955 : Int) * (22927903955 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (525688779769704642025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanDown) = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P05AtanDown ^ 2) = (q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanDown) := pow_two q11EdgeS001G032082P05AtanDown
  have hBridge10 : (q11EdgeS001G032082P05AtanDown ^ 2) = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (145273407306518319426004808506957728768714450374771596503765625 : Int) * (525688779769704642025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (76368600219950910046804151135049056048815246160900173015103419086490536955125390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P05AtanP3 * (q11EdgeS001G032082P05AtanDown ^ 2)) = N3.frac (76368600219950910046804151135049056048815246160900173015103419086490536955125390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76368600219950910046804151135049056048815246160900173015103419086490536955125390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (76368600219950910046804151135049056048815246160900173015103419086490536955125390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P05AtanP3 * (q11EdgeS001G032082P05AtanDown ^ 2)) = q11EdgeS001G032082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P05AtanDown ^ 2) 3 q11EdgeS001G032082P05AtanP3 q11EdgeS001G032082P05AtanP4 q11EdgeS001G032082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_71d8f69b8b8a5c59 : q11EdgeS001G032082P05AtanP5 = N3.frac (40146116262346391436690958542963767524091182267775549464836388160653247873314995650149119155003916015625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G032082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P05AtanP5_exact : (q11EdgeS001G032082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G032082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G032082P05AtanP5 = N3.frac (40146116262346391436690958542963767524091182267775549464836388160653247873314995650149119155003916015625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_71d8f69b8b8a5c59
  have hBridge2 : q11EdgeS001G032082P05AtanP4 = N3.frac (76368600219950910046804151135049056048815246160900173015103419086490536955125390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f38194ba27714055
  have hBridge3 : q11EdgeS001G032082P05AtanDown = N3.frac (22927903955) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22927903955 : Int) * (22927903955 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (525688779769704642025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanDown) = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P05AtanDown ^ 2) = (q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanDown) := pow_two q11EdgeS001G032082P05AtanDown
  have hBridge10 : (q11EdgeS001G032082P05AtanDown ^ 2) = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76368600219950910046804151135049056048815246160900173015103419086490536955125390625 : Int) * (525688779769704642025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (40146116262346391436690958542963767524091182267775549464836388160653247873314995650149119155003916015625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P05AtanP4 * (q11EdgeS001G032082P05AtanDown ^ 2)) = N3.frac (40146116262346391436690958542963767524091182267775549464836388160653247873314995650149119155003916015625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40146116262346391436690958542963767524091182267775549464836388160653247873314995650149119155003916015625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (40146116262346391436690958542963767524091182267775549464836388160653247873314995650149119155003916015625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P05AtanP4 * (q11EdgeS001G032082P05AtanDown ^ 2)) = q11EdgeS001G032082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P05AtanDown ^ 2) 4 q11EdgeS001G032082P05AtanP4 q11EdgeS001G032082P05AtanP5 q11EdgeS001G032082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cefaadebf8751c7e : q11EdgeS001G032082P05AtanP6 = N3.frac (21104362870445570235813486004118981686845388955689303655101151320823434191296863090200712893481980247543810836154804931640625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G032082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P05AtanP6_exact : (q11EdgeS001G032082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G032082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G032082P05AtanP6 = N3.frac (21104362870445570235813486004118981686845388955689303655101151320823434191296863090200712893481980247543810836154804931640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_cefaadebf8751c7e
  have hBridge2 : q11EdgeS001G032082P05AtanP5 = N3.frac (40146116262346391436690958542963767524091182267775549464836388160653247873314995650149119155003916015625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_71d8f69b8b8a5c59
  have hBridge3 : q11EdgeS001G032082P05AtanDown = N3.frac (22927903955) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22927903955 : Int) * (22927903955 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (525688779769704642025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanDown) = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P05AtanDown ^ 2) = (q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanDown) := pow_two q11EdgeS001G032082P05AtanDown
  have hBridge10 : (q11EdgeS001G032082P05AtanDown ^ 2) = N3.frac (525688779769704642025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40146116262346391436690958542963767524091182267775549464836388160653247873314995650149119155003916015625 : Int) * (525688779769704642025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (21104362870445570235813486004118981686845388955689303655101151320823434191296863090200712893481980247543810836154804931640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P05AtanP5 * (q11EdgeS001G032082P05AtanDown ^ 2)) = N3.frac (21104362870445570235813486004118981686845388955689303655101151320823434191296863090200712893481980247543810836154804931640625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21104362870445570235813486004118981686845388955689303655101151320823434191296863090200712893481980247543810836154804931640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (21104362870445570235813486004118981686845388955689303655101151320823434191296863090200712893481980247543810836154804931640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P05AtanP5 * (q11EdgeS001G032082P05AtanDown ^ 2)) = q11EdgeS001G032082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P05AtanDown ^ 2) 5 q11EdgeS001G032082P05AtanP5 q11EdgeS001G032082P05AtanP6 q11EdgeS001G032082P05AtanP5_exact hBridge19
def q11EdgeS001G032082P05AtanSeries : QI := ⟨((3485957680062802123527811845248427026595618276799019775392788093198271443103245816803684332097420810432075684611281154171622742103864524472350553170595 : Rat) / (819 * 2 ^ 494)), ((3485957680100961070829910931585405547536733840741760298720153300071219182078553219626858263660788378758596995572282582848194551833160710641728616635741 : Rat) / (819 * 2 ^ 494))⟩
def q11EdgeS001G032082P05AtanShifted : QI := ⟨((3485957680062802123527811845248427026595618276799019775392788093198271443103245816803684332097420810432075684611281154171622742103864524472350553170595 : Rat) / (819 * 2 ^ 494)), ((3485957680100961070829910931585405547536733840741760298720153300071219182078553219626858263660788378758596995572282582848194551833160710641728616635741 : Rat) / (819 * 2 ^ 494))⟩
def q11EdgeS001G032082P05AtanPositive : QI := ⟨((5942668664202082870505300429720048390788517892900062401928221194594434175191427068087174632032158657139986938659822297434282501506388058787371705587027861894121202483 : Rat) / (78105926513671875 * 2 ^ 494)), ((5942668664205721991323585889096772941360459340010304667422804030057741981455818239919612146570227229832775114793423171618106380262817782296955984539097061999420824781 : Rat) / (78105926513671875 * 2 ^ 494))⟩
def q11EdgeS001G032082P05AtanValue : QI := ⟨((817804509673 : Rat) / 549755813888), ((408902254837 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_f050920ca63dbd20 : q11EdgeS001G032082P05AtanSeries.lo = N3.frac (3485957680062802123527811845248427026595618276799019775392788093198271443103245816803684332097420810432075684611281154171622742103864524472350553170595) (((819 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G032082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8480adf694723c12 : q11EdgeS001G032082P05AtanSeries.hi = N3.frac (3485957680100961070829910931585405547536733840741760298720153300071219182078553219626858263660788378758596995572282582848194551833160710641728616635741) (((819 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G032082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P05AtanSeries_exact : atser q11EdgeS001G032082P05AtanRatio = q11EdgeS001G032082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G032082P05AtanRatio q11EdgeS001G032082P05AtanDown q11EdgeS001G032082P05AtanUp q11EdgeS001G032082P05AtanH0 q11EdgeS001G032082P05AtanP6 q11EdgeS001G032082P05AtanSeries
    q11EdgeS001G032082P05AtanDown_exact q11EdgeS001G032082P05AtanUp_exact q11EdgeS001G032082P05AtanH0_exact q11EdgeS001G032082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P05AtanDown = N3.frac (22927903955) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G032082P05AtanUp = N3.frac (91711615821) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G032082P05AtanH0 = N3.frac (154787089386477011458228045883782836656261512545355933369839897619073983722306420326536469421108619011891012631085563) (((63 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3730ab5fb2ce8bfe
  have hBridge7 : q11EdgeS001G032082P05AtanP6 = N3.frac (21104362870445570235813486004118981686845388955689303655101151320823434191296863090200712893481980247543810836154804931640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_cefaadebf8751c7e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (22927903955 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22927903955 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G032082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (22927903955 : Int) * (154787089386477011458228045883782836656261512545355933369839897619073983722306420326536469421108619011891012631085563 : Int) * (((63 * 2 ^ 418 : Nat) : Int) : Int) = (3548943518927144794529687130510705970932217309002948421593068666337161474824274996326687908691972866327324140533221635851101665 : Int) * 274877906944 * ((63 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanH0) = N3.frac (3548943518927144794529687130510705970932217309002948421593068666337161474824274996326687908691972866327324140533221635851101665) (((63 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22927903955 : Int) * (21104362870445570235813486004118981686845388955689303655101151320823434191296863090200712893481980247543810836154804931640625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (483878804925044142421938308396176746508394964910662105024989643293761090651317573824906446894284988638891619506045608984416590576171875 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanP6) = N3.frac (483878804925044142421938308396176746508394964910662105024989643293761090651317573824906446894284988638891619506045608984416590576171875) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (483878804925044142421938308396176746508394964910662105024989643293761090651317573824906446894284988638891619506045608984416590576171875 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (483878804925044142421938308396176746508394964910662105024989643293761090651317573824906446894284988638891619506045608984416590576171875 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanP6) / (13 : Rat)) = N3.frac (483878804925044142421938308396176746508394964910662105024989643293761090651317573824906446894284988638891619506045608984416590576171875) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((3548943518927144794529687130510705970932217309002948421593068666337161474824274996326687908691972866327324140533221635851101665 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (483878804925044142421938308396176746508394964910662105024989643293761090651317573824906446894284988638891619506045608984416590576171875 : Int) * ((63 * 2 ^ 418 : Nat) : Int)) * (((819 * 2 ^ 494 : Nat) : Int) : Int) = (3485957680062802123527811845248427026595618276799019775392788093198271443103245816803684332097420810432075684611281154171622742103864524472350553170595 : Int) * ((63 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanH0) - ((q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanP6) / (13 : Rat))) = N3.frac (3485957680062802123527811845248427026595618276799019775392788093198271443103245816803684332097420810432075684611281154171622742103864524472350553170595) (((819 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((3548943518927144794529687130510705970932217309002948421593068666337161474824274996326687908691972866327324140533221635851101665 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (483878804925044142421938308396176746508394964910662105024989643293761090651317573824906446894284988638891619506045608984416590576171875 : Int) * ((63 * 2 ^ 418 : Nat) : Int)) * (((819 * 2 ^ 494 : Nat) : Int) : Int) = (3485957680062863092257232400810372190822476195069079833158366836623504591798300830701106398111722748644384364519849654515680503850596560962763150826845 : Int) * ((63 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanH0) + ((q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanP6) / (13 : Rat))) = N3.frac (3485957680062863092257232400810372190822476195069079833158366836623504591798300830701106398111722748644384364519849654515680503850596560962763150826845) (((819 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((91711615821 : Int) * 274877906944 - (22927903955 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G032082P05AtanUp - q11EdgeS001G032082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((3485957680062863092257232400810372190822476195069079833158366836623504591798300830701106398111722748644384364519849654515680503850596560962763150826845 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 494 : Nat) : Int)) * (((819 * 2 ^ 494 : Nat) : Int) : Int) = (3485957680100961070829910931585405547536733840741760298720153300071219182078553219626858263660788378758596995572282582848194551833160710641728616635741 : Int) * ((819 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanH0) + ((q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G032082P05AtanUp - q11EdgeS001G032082P05AtanDown)) = N3.frac (3485957680100961070829910931585405547536733840741760298720153300071219182078553219626858263660788378758596995572282582848194551833160710641728616635741) (((819 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G032082P05AtanSeries.lo = N3.frac (3485957680062802123527811845248427026595618276799019775392788093198271443103245816803684332097420810432075684611281154171622742103864524472350553170595) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f050920ca63dbd20
  have hBridge52 : q11EdgeS001G032082P05AtanSeries.hi = N3.frac (3485957680100961070829910931585405547536733840741760298720153300071219182078553219626858263660788378758596995572282582848194551833160710641728616635741) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8480adf694723c12
  have hInt53 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (3485957680062802123527811845248427026595618276799019775392788093198271443103245816803684332097420810432075684611281154171622742103864524472350553170595 : Int) * ((819 * 2 ^ 494 : Nat) : Int) = (3485957680062802123527811845248427026595618276799019775392788093198271443103245816803684332097420810432075684611281154171622742103864524472350553170595 : Int) * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanH0) - ((q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanP6) / (13 : Rat))) = q11EdgeS001G032082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (3485957680100961070829910931585405547536733840741760298720153300071219182078553219626858263660788378758596995572282582848194551833160710641728616635741 : Int) * ((819 * 2 ^ 494 : Nat) : Int) = (3485957680100961070829910931585405547536733840741760298720153300071219182078553219626858263660788378758596995572282582848194551833160710641728616635741 : Int) * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanH0) + ((q11EdgeS001G032082P05AtanDown * q11EdgeS001G032082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G032082P05AtanUp - q11EdgeS001G032082P05AtanDown)) = q11EdgeS001G032082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_99d074dd5d686e17 : q11EdgeS001G032082P05AtanShifted.lo = N3.frac (3485957680062802123527811845248427026595618276799019775392788093198271443103245816803684332097420810432075684611281154171622742103864524472350553170595) (((819 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G032082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a71c6f0a5186d69 : q11EdgeS001G032082P05AtanShifted.hi = N3.frac (3485957680100961070829910931585405547536733840741760298720153300071219182078553219626858263660788378758596995572282582848194551833160710641728616635741) (((819 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G032082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P05AtanShifted_exact : atanS q11EdgeS001G032082P05AtanReduced = q11EdgeS001G032082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G032082P05AtanReduced q11EdgeS001G032082P05AtanRatio q11EdgeS001G032082P05AtanIndex q11EdgeS001G032082P05AtanSeries q11EdgeS001G032082P05AtanShifted
    q11EdgeS001G032082P05AtanIndex_exact q11EdgeS001G032082P05AtanRatio_exact q11EdgeS001G032082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P05AtanSeries.lo = N3.frac (3485957680062802123527811845248427026595618276799019775392788093198271443103245816803684332097420810432075684611281154171622742103864524472350553170595) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f050920ca63dbd20
  have hBridge5 : q11EdgeS001G032082P05AtanSeries.hi = N3.frac (3485957680100961070829910931585405547536733840741760298720153300071219182078553219626858263660788378758596995572282582848194551833160710641728616635741) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8480adf694723c12
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt8 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt9 : ((0 : Int) * ((819 * 2 ^ 494 : Nat) : Int) + (3485957680062802123527811845248427026595618276799019775392788093198271443103245816803684332097420810432075684611281154171622742103864524472350553170595 : Int) * 1) * (((819 * 2 ^ 494 : Nat) : Int) : Int) = (3485957680062802123527811845248427026595618276799019775392788093198271443103245816803684332097420810432075684611281154171622742103864524472350553170595 : Int) * 1 * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G032082P05AtanSeries.lo) = N3.frac (3485957680062802123527811845248427026595618276799019775392788093198271443103245816803684332097420810432075684611281154171622742103864524472350553170595) (((819 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt13 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt14 : ((0 : Int) * ((819 * 2 ^ 494 : Nat) : Int) + (3485957680100961070829910931585405547536733840741760298720153300071219182078553219626858263660788378758596995572282582848194551833160710641728616635741 : Int) * 1) * (((819 * 2 ^ 494 : Nat) : Int) : Int) = (3485957680100961070829910931585405547536733840741760298720153300071219182078553219626858263660788378758596995572282582848194551833160710641728616635741 : Int) * 1 * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G032082P05AtanSeries.hi) = N3.frac (3485957680100961070829910931585405547536733840741760298720153300071219182078553219626858263660788378758596995572282582848194551833160710641728616635741) (((819 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G032082P05AtanShifted.lo = N3.frac (3485957680062802123527811845248427026595618276799019775392788093198271443103245816803684332097420810432075684611281154171622742103864524472350553170595) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_99d074dd5d686e17
  have hBridge17 : q11EdgeS001G032082P05AtanShifted.hi = N3.frac (3485957680100961070829910931585405547536733840741760298720153300071219182078553219626858263660788378758596995572282582848194551833160710641728616635741) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2a71c6f0a5186d69
  have hInt18 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt19 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt20 : (3485957680062802123527811845248427026595618276799019775392788093198271443103245816803684332097420810432075684611281154171622742103864524472350553170595 : Int) * ((819 * 2 ^ 494 : Nat) : Int) = (3485957680062802123527811845248427026595618276799019775392788093198271443103245816803684332097420810432075684611281154171622742103864524472350553170595 : Int) * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G032082P05AtanSeries.lo) = q11EdgeS001G032082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt23 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt24 : (3485957680100961070829910931585405547536733840741760298720153300071219182078553219626858263660788378758596995572282582848194551833160710641728616635741 : Int) * ((819 * 2 ^ 494 : Nat) : Int) = (3485957680100961070829910931585405547536733840741760298720153300071219182078553219626858263660788378758596995572282582848194551833160710641728616635741 : Int) * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G032082P05AtanSeries.hi) = q11EdgeS001G032082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G032082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_14b1f00ccc5aec5e : q11EdgeS001G032082P05AtanPositive.lo = N3.frac (5942668664202082870505300429720048390788517892900062401928221194594434175191427068087174632032158657139986938659822297434282501506388058787371705587027861894121202483) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G032082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd680c70129d0f3d : q11EdgeS001G032082P05AtanPositive.hi = N3.frac (5942668664205721991323585889096772941360459340010304667422804030057741981455818239919612146570227229832775114793423171618106380262817782296955984539097061999420824781) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G032082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P05AtanPositive_exact : atanP q11EdgeS001G032082P05AtanMagnitude = q11EdgeS001G032082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G032082P05AtanMagnitude q11EdgeS001G032082P05AtanReduced q11EdgeS001G032082P05AtanShifted q11EdgeS001G032082P05AtanPositive
    q11EdgeS001G032082P05AtanReduced_exact q11EdgeS001G032082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P05AtanMagnitude = N3.frac (123243823855980579067) (10279918775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10279918775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10279918774999999999 rfl
  have hInt7 : (1 : Int) * 10279918775000000000 < (123243823855980579067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112963905080980579066 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G032082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G032082P05AtanShifted.lo = N3.frac (3485957680062802123527811845248427026595618276799019775392788093198271443103245816803684332097420810432075684611281154171622742103864524472350553170595) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_99d074dd5d686e17
  have hBridge24 : q11EdgeS001G032082P05AtanShifted.hi = N3.frac (3485957680100961070829910931585405547536733840741760298720153300071219182078553219626858263660788378758596995572282582848194551833160710641728616635741) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2a71c6f0a5186d69
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((819 * 2 ^ 494 : Nat) : Int) - (3485957680100961070829910931585405547536733840741760298720153300071219182078553219626858263660788378758596995572282582848194551833160710641728616635741 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) = (5942668664202082870505300429720048390788517892900062401928221194594434175191427068087174632032158657139986938659822297434282501506388058787371705587027861894121202483 : Int) * 100000000000000000000 * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082P05AtanShifted.hi) = N3.frac (5942668664202082870505300429720048390788517892900062401928221194594434175191427068087174632032158657139986938659822297434282501506388058787371705587027861894121202483) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt42 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((819 * 2 ^ 494 : Nat) : Int) - (3485957680062802123527811845248427026595618276799019775392788093198271443103245816803684332097420810432075684611281154171622742103864524472350553170595 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) = (5942668664205721991323585889096772941360459340010304667422804030057741981455818239919612146570227229832775114793423171618106380262817782296955984539097061999420824781 : Int) * 200000000000000000000 * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082P05AtanShifted.lo) = N3.frac (5942668664205721991323585889096772941360459340010304667422804030057741981455818239919612146570227229832775114793423171618106380262817782296955984539097061999420824781) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G032082P05AtanPositive.lo = N3.frac (5942668664202082870505300429720048390788517892900062401928221194594434175191427068087174632032158657139986938659822297434282501506388058787371705587027861894121202483) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_14b1f00ccc5aec5e
  have hBridge46 : q11EdgeS001G032082P05AtanPositive.hi = N3.frac (5942668664205721991323585889096772941360459340010304667422804030057741981455818239919612146570227229832775114793423171618106380262817782296955984539097061999420824781) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cd680c70129d0f3d
  have hInt47 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (5942668664202082870505300429720048390788517892900062401928221194594434175191427068087174632032158657139986938659822297434282501506388058787371705587027861894121202483 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) = (5942668664202082870505300429720048390788517892900062401928221194594434175191427068087174632032158657139986938659822297434282501506388058787371705587027861894121202483 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082P05AtanShifted.hi) = q11EdgeS001G032082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (5942668664205721991323585889096772941360459340010304667422804030057741981455818239919612146570227229832775114793423171618106380262817782296955984539097061999420824781 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) = (5942668664205721991323585889096772941360459340010304667422804030057741981455818239919612146570227229832775114793423171618106380262817782296955984539097061999420824781 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082P05AtanShifted.lo) = q11EdgeS001G032082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G032082P05AtanValue_exact : atanI q11EdgeS001G032082P05AtanArgument = q11EdgeS001G032082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G032082P05AtanArgument q11EdgeS001G032082P05AtanMagnitude q11EdgeS001G032082P05AtanPositive q11EdgeS001G032082P05AtanValue
    q11EdgeS001G032082P05AtanMagnitude_exact q11EdgeS001G032082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P05AtanArgument = N3.frac (123243823855980579067) (10279918775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10279918775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10279918774999999999 rfl
  have hInt7 : (0 : Int) * 10279918775000000000 ≤ (123243823855980579067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123243823855980579067 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G032082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082P05AtanPositive.lo = N3.frac (5942668664202082870505300429720048390788517892900062401928221194594434175191427068087174632032158657139986938659822297434282501506388058787371705587027861894121202483) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_14b1f00ccc5aec5e
  have hBridge10 : q11EdgeS001G032082P05AtanPositive.hi = N3.frac (5942668664205721991323585889096772941360459340010304667422804030057741981455818239919612146570227229832775114793423171618106380262817782296955984539097061999420824781) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cd680c70129d0f3d
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1635609019346 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) ≤ (5942668664202082870505300429720048390788517892900062401928221194594434175191427068087174632032158657139986938659822297434282501506388058787371705587027861894121202483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2095051782935713477636080441121581294574725241915784062644092837031740915423133237420019741712410166083424198481781199633896788123087816540005139470125907117822967808 rfl
  have hInt13 : (5942668664202082870505300429720048390788517892900062401928221194594434175191427068087174632032158657139986938659822297434282501506388058787371705587027861894121202483 : Int) * 1099511627776 < ((1635609019346 : Int)+1) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1899810815046782830960057263879361212312933943775796206970984584738851981597785579577684474551652215760166827437643838102621793254001411062888070129874092882177032191 rfl
  have hBridge14 : (rdn q11EdgeS001G032082P05AtanPositive.lo) = N3.frac (1635609019346) 1099511627776 := root129_rdn_cert (1635609019346 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1635609019348 : Int)-1) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) < (5942668664205721991323585889096772941360459340010304667422804030057741981455818239919612146570227229832775114793423171618106380262817782296955984539097061999420824781 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2101444839539791713774275742658011092430550711886934923360160602349535185489706747981756606004858900861524394715124541477490128918624676585973621042384224189788717055 rfl
  have hInt17 : (5942668664205721991323585889096772941360459340010304667422804030057741981455818239919612146570227229832775114793423171618106380262817782296955984539097061999420824781 : Int) * 1099511627776 ≤ (1635609019348 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1893417758442704594821861962342931414457108473804645346254916819421057711531212069015947610259203480982066631204300496259028452458464551016919588557615775810211282944 rfl
  have hBridge18 : (rup q11EdgeS001G032082P05AtanPositive.hi) = N3.frac (1635609019348) 1099511627776 := root129_rup_cert (1635609019348 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G032082P05AtanValue.lo = N3.frac (817804509673) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G032082P05AtanValue.hi = N3.frac (408902254837) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1635609019346 : Int) * 549755813888 = (817804509673 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G032082P05AtanPositive.lo) = q11EdgeS001G032082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1635609019348 : Int) * 274877906944 = (408902254837 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G032082P05AtanPositive.hi) = q11EdgeS001G032082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G032082P05 : EV := ⟨⟨((-756212015265 : Rat) / 1099511627776), ((-378106007631 : Rat) / 549755813888)⟩, ⟨((933438871493 : Rat) / 2199023255552), ((933438871495 : Rat) / 2199023255552)⟩, ⟨((817804509673 : Rat) / 549755813888), ((408902254837 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G032082P05AtU_exact : edge q11EdgeS001G032082P05U q11EdgeS001G032082Y = q11EdgeS001G032082P05 := by
  refine q11Edge082_exact q11EdgeS001G032082P05U q11EdgeS001G032082Y q11EdgeS001G032082P05LogArgument q11EdgeS001G032082P05AtanArgument q11EdgeS001G032082P05LogValue q11EdgeS001G032082P05AtanValue q11EdgeS001G032082P05
    q11EdgeS001G032082P05LogArgument_exact q11EdgeS001G032082P05AtanArgument_exact q11EdgeS001G032082P05LogValue_exact q11EdgeS001G032082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P05U = N3.frac (3820558539535397951077) (2507746254842569302500) := rfl
  have hBridge5 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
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
  have hInt17 : 0 < (2507746254842569302500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2507746254842569302499 rfl
  have hInt18 : (0 : Int) * 2507746254842569302500 ≤ (3820558539535397951077 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3820558539535397951077 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G032082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003098501937027721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003098501937027720 rfl
  have hInt22 : (0 : Int) * 1003098501937027721 ≤ (127470992810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127470992810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G032082P05LogValue.lo = N3.frac (933438871493) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G032082P05LogValue.hi = N3.frac (933438871495) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (933438871493 : Int) * (2199023255552 : Int) = (933438871493 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P05LogValue.lo) = N3.frac (933438871493) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (933438871495 : Int) * (2199023255552 : Int) = (933438871495 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P05LogValue.hi) = N3.frac (933438871495) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G032082P05AtanValue.lo = N3.frac (817804509673) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G032082P05AtanValue.hi = N3.frac (408902254837) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((933438871493 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1265584384059 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1265584384059) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2507746254842569302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5514592333422242192819727892480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3820558539535397951077 : Int) * (-1265584384059 : Int) * (5514592333422242192819727892480000 : Int) = (-4835239226019259215941235660681543 : Int) * 2507746254842569302500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4835239226019259215941235660681543) (5514592333422242192819727892480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4308275260486126713140412416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (127470992810000000 : Int) * (817804509673 : Int) * (4308275260486126713140412416 : Int) = (814424631035254362899453125 : Int) * 1003098501937027721 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G032082Y * q11EdgeS001G032082P05AtanValue.lo) = N3.frac (814424631035254362899453125) (4308275260486126713140412416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5514592333422242192819727892480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4308275260486126713140412416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5514592333422242192819727892480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4835239226019259215941235660681543 : Int) * 4308275260486126713140412416 + (814424631035254362899453125 : Int) * 5514592333422242192819727892480000) * (5514592333422242192819727892480000 : Int) = (-3792775698294133631429935660681543 : Int) * 5514592333422242192819727892480000 * 4308275260486126713140412416 := rfl
  have hBridge57 : ((q11EdgeS001G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P05AtanValue.lo)) = N3.frac (-3792775698294133631429935660681543) (5514592333422242192819727892480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((933438871495 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1265584384057 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1265584384057) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2507746254842569302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5514592333422242192819727892480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3820558539535397951077 : Int) * (-1265584384057 : Int) * (5514592333422242192819727892480000 : Int) = (-4835239226011618098862164864779389 : Int) * 2507746254842569302500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4835239226011618098862164864779389) (5514592333422242192819727892480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2154137630243063356570206208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (127470992810000000 : Int) * (408902254837 : Int) * (2154137630243063356570206208 : Int) = (407212315518125115015390625 : Int) * 1003098501937027721 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G032082Y * q11EdgeS001G032082P05AtanValue.hi) = N3.frac (407212315518125115015390625) (2154137630243063356570206208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5514592333422242192819727892480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2154137630243063356570206208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5514592333422242192819727892480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4835239226011618098862164864779389 : Int) * 2154137630243063356570206208 + (407212315518125115015390625 : Int) * 5514592333422242192819727892480000) * (5514592333422242192819727892480000 : Int) = (-3792775698285217804422764864779389 : Int) * 5514592333422242192819727892480000 * 2154137630243063356570206208 := rfl
  have hBridge77 : ((q11EdgeS001G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P05AtanValue.hi)) = N3.frac (-3792775698285217804422764864779389) (5514592333422242192819727892480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5514592333422242192819727892480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-756212015265 : Int) * 5514592333422242192819727892480000 ≤ (-3792775698294133631429935660681543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1514647281924549650318693217861632 rfl
  have hInt80 : (-3792775698294133631429935660681543 : Int) * 1099511627776 < ((-756212015265 : Int)+1) * 5514592333422242192819727892480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3999945051497692542501034674618367 rfl
  have hBridge81 : (rdn ((q11EdgeS001G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P05AtanValue.lo))) = N3.frac (-756212015265) 1099511627776 := root129_rdn_cert (-756212015265 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5514592333422242192819727892480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-756212015262 : Int)-1) * 5514592333422242192819727892480000 < (-3792775698285217804422764864779389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288518080703649491506052397531135 rfl
  have hInt84 : (-3792775698285217804422764864779389 : Int) * 1099511627776 ≤ (-756212015262 : Int) * 5514592333422242192819727892480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5226074252718592701313675494948864 rfl
  have hBridge85 : (rup ((q11EdgeS001G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P05AtanValue.hi))) = N3.frac (-756212015262) 1099511627776 := root129_rup_cert (-756212015262 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G032082P05.g.lo = N3.frac (-756212015265) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-756212015265 : Int) * 1099511627776 = (-756212015265 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P05AtanValue.lo))) = q11EdgeS001G032082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G032082P05.g.hi = N3.frac (-378106007631) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-756212015262 : Int) * 549755813888 = (-378106007631 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P05AtanValue.hi))) = q11EdgeS001G032082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G032082P05.l.lo = N3.frac (933438871493) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (933438871493 : Int) * 2199023255552 = (933438871493 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P05LogValue.lo) = q11EdgeS001G032082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G032082P05.l.hi = N3.frac (933438871495) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (933438871495 : Int) * 2199023255552 = (933438871495 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P05LogValue.hi) = q11EdgeS001G032082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G032082P05.a.lo = N3.frac (817804509673) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (817804509673 : Int) * 549755813888 = (817804509673 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G032082P05AtanValue.lo = q11EdgeS001G032082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G032082P05.a.hi = N3.frac (408902254837) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (408902254837 : Int) * 274877906944 = (408902254837 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G032082P05AtanValue.hi = q11EdgeS001G032082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G032082P05_exact : edge (q11EdgeS001G032082X - pinnedEdge 5) q11EdgeS001G032082Y = q11EdgeS001G032082P05 := by
  rw [q11EdgeS001G032082P05U_exact]
  exact q11EdgeS001G032082P05AtU_exact

end Li2Lean.P0.Q11Data
end
