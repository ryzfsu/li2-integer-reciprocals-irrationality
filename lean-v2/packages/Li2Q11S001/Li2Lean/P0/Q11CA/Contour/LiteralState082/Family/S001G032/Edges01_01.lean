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
def q11EdgeS001G032082P01U : Rat := ((5074431666956682602327 : Rat) / 2507746254842569302500)
def q11EdgeS001G032082P01LogArgument : Rat := ((25851412080162570738134694775159160825814929 : Rat) / 6288791278676932540869458699515336506250000)
def q11EdgeS001G032082P01AtanArgument : Rat := ((724918809565240371761 : Rat) / 45525354575000000000)
theorem q11EdgeS001G032082P01U_exact : q11EdgeS001G032082X - pinnedEdge 1 = q11EdgeS001G032082P01U := by
  have hBridge1 : q11EdgeS001G032082X = N3.frac (12029673025045292181529) (5015492509685138605000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2507746254842569302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029673025045292181529 : Int) * 32 - (12 : Int) * 5015492509685138605000) * (2507746254842569302500 : Int) = (5074431666956682602327 : Int) * 5015492509685138605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G032082X - pinnedEdge 1) = N3.frac (5074431666956682602327) (2507746254842569302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G032082P01U = N3.frac (5074431666956682602327) (2507746254842569302500) := rfl
  have hInt9 : (2507746254842569302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2507746254842569302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5074431666956682602327 : Int) * 2507746254842569302500 = (5074431666956682602327 : Int) * 2507746254842569302500 := rfl
  have hBridge12 : (q11EdgeS001G032082X - pinnedEdge 1) = q11EdgeS001G032082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G032082P01LogArgument_exact : q11EdgeS001G032082P01U ^ 2 + q11EdgeS001G032082Y ^ 2 = q11EdgeS001G032082P01LogArgument := by
  have hBridge1 : q11EdgeS001G032082P01U = N3.frac (5074431666956682602327) (2507746254842569302500) := rfl
  have hInt2 : (2507746254842569302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2507746254842569302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6288791278676932540869458699515336506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5074431666956682602327 : Int) * (5074431666956682602327 : Int) * (6288791278676932540869458699515336506250000 : Int) = (25749856742612776540034069775159160825814929 : Int) * 2507746254842569302500 * 2507746254842569302500 := rfl
  have hBridge6 : (q11EdgeS001G032082P01U * q11EdgeS001G032082P01U) = N3.frac (25749856742612776540034069775159160825814929) (6288791278676932540869458699515336506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P01U ^ 2) = (q11EdgeS001G032082P01U * q11EdgeS001G032082P01U) := pow_two q11EdgeS001G032082P01U
  have hBridge8 : (q11EdgeS001G032082P01U ^ 2) = N3.frac (25749856742612776540034069775159160825814929) (6288791278676932540869458699515336506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((25749856742612776540034069775159160825814929 : Int) * 1006206604588309206539113391922453841 + (16248854007967071696100000000000000 : Int) * 6288791278676932540869458699515336506250000) * (6288791278676932540869458699515336506250000 : Int) = (25851412080162570738134694775159160825814929 : Int) * 6288791278676932540869458699515336506250000 * 1006206604588309206539113391922453841 := rfl
  have hBridge21 : ((q11EdgeS001G032082P01U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = N3.frac (25851412080162570738134694775159160825814929) (6288791278676932540869458699515336506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G032082P01LogArgument = N3.frac (25851412080162570738134694775159160825814929) (6288791278676932540869458699515336506250000) := rfl
  have hInt23 : (6288791278676932540869458699515336506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6288791278676932540869458699515336506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25851412080162570738134694775159160825814929 : Int) * 6288791278676932540869458699515336506250000 = (25851412080162570738134694775159160825814929 : Int) * 6288791278676932540869458699515336506250000 := rfl
  have hBridge26 : ((q11EdgeS001G032082P01U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = q11EdgeS001G032082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G032082P01AtanArgument_exact : q11EdgeS001G032082P01U / q11EdgeS001G032082Y = q11EdgeS001G032082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G032082P01U = N3.frac (5074431666956682602327) (2507746254842569302500) := rfl
  have hBridge2 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
  have hInt3 : (2507746254842569302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45525354575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (127470992810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5074431666956682602327 : Int) * 1003098501937027721 * (45525354575000000000 : Int) = (724918809565240371761 : Int) * 2507746254842569302500 * (127470992810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G032082P01U / q11EdgeS001G032082Y) = N3.frac (724918809565240371761) (45525354575000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G032082P01AtanArgument = N3.frac (724918809565240371761) (45525354575000000000) := rfl
  have hInt10 : (45525354575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (45525354575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (724918809565240371761 : Int) * 45525354575000000000 = (724918809565240371761 : Int) * 45525354575000000000 := rfl
  have hBridge13 : (q11EdgeS001G032082P01U / q11EdgeS001G032082Y) = q11EdgeS001G032082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G032082P01LogK : Int := 2
def q11EdgeS001G032082P01LogDown : Rat := ((1129944011377 : Rat) / 1099511627776)
def q11EdgeS001G032082P01LogUp : Rat := ((564972005689 : Rat) / 549755813888)
def q11EdgeS001G032082P01LogY : Rat := ((30432383601 : Rat) / 2229455639153)
theorem q11EdgeS001G032082P01LogK_exact : logRed q11EdgeS001G032082P01LogArgument = q11EdgeS001G032082P01LogK := by
  have hBridge1 : q11EdgeS001G032082P01LogArgument = N3.frac (25851412080162570738134694775159160825814929) (6288791278676932540869458699515336506250000) := rfl
  have hInt2 : (6288791278676932540869458699515336506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1354048291498629955237538795176087980436831 : Int) * 25851412080162570738134694775159160825814929 + (5566103056823902444278173572355888277869517 : Int) * 6288791278676932540869458699515336506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G032082P01LogArgument.num = (25851412080162570738134694775159160825814929 : Int) ∧ q11EdgeS001G032082P01LogArgument.den = (6288791278676932540869458699515336506250000 : Nat) := N3.canonical hInt2 (-1354048291498629955237538795176087980436831) (5566103056823902444278173572355888277869517) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25851412080162570738134694775159160825814929 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25851412080162570738134694775159160825814929 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25851412080162570738134694775159160825814929 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6288791278676932540869458699515336506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6288791278676932540869458699515336506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6288791278676932540869458699515336506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6288791278676932540869458699515336506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25851412080162570738134694775159160825814929 : Int) * 1 * (25155165114707730163477834798061346025000000 : Int) = (25851412080162570738134694775159160825814929 : Int) * 6288791278676932540869458699515336506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G032082P01LogArgument / pow2z (2 : Int)) = N3.frac (25851412080162570738134694775159160825814929) (25155165114707730163477834798061346025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25155165114707730163477834798061346025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25155165114707730163477834798061346024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25851412080162570738134694775159160825814929 : Int) * 3 ≤ (4 : Int) * 25155165114707730163477834798061346025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23066424218343208439507254866767901622555213 rfl
  have hBridge42 : (q11EdgeS001G032082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25155165114707730163477834798061346025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25155165114707730163477834798061346024999999 rfl
  have hInt45 : (2 : Int) * 25155165114707730163477834798061346025000000 ≤ (25851412080162570738134694775159160825814929 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27243906011072251887448414729354790427444787 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G032082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G032082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G032082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25851412080162570738134694775159160825814929 : Int) - (Nat.log2 6288791278676932540869458699515336506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G032082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G032082P01LogDown_exact : rdn (q11EdgeS001G032082P01LogArgument / pow2z q11EdgeS001G032082P01LogK) = q11EdgeS001G032082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G032082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G032082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P01LogArgument = N3.frac (25851412080162570738134694775159160825814929) (6288791278676932540869458699515336506250000) := rfl
  have hInt10 : (6288791278676932540869458699515336506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25851412080162570738134694775159160825814929 : Int) * 1 * (25155165114707730163477834798061346025000000 : Int) = (25851412080162570738134694775159160825814929 : Int) * 6288791278676932540869458699515336506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P01LogArgument / pow2z q11EdgeS001G032082P01LogK) = N3.frac (25851412080162570738134694775159160825814929) (25155165114707730163477834798061346025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25155165114707730163477834798061346025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1129944011377 : Int) * 25155165114707730163477834798061346025000000 ≤ (25851412080162570738134694775159160825814929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4073389124579457228215178653411260086867904 rfl
  have hInt18 : (25851412080162570738134694775159160825814929 : Int) * 1099511627776 < ((1129944011377 : Int)+1) * 25155165114707730163477834798061346025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21081775990128272935262656144650085938132095 rfl
  have hBridge19 : (rdn (q11EdgeS001G032082P01LogArgument / pow2z q11EdgeS001G032082P01LogK)) = N3.frac (1129944011377) 1099511627776 := root129_rdn_cert (1129944011377 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082P01LogDown = N3.frac (1129944011377) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1129944011377 : Int) * 1099511627776 = (1129944011377 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G032082P01LogArgument / pow2z q11EdgeS001G032082P01LogK)) = q11EdgeS001G032082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082P01LogUp_exact : rup (q11EdgeS001G032082P01LogArgument / pow2z q11EdgeS001G032082P01LogK) = q11EdgeS001G032082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G032082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G032082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P01LogArgument = N3.frac (25851412080162570738134694775159160825814929) (6288791278676932540869458699515336506250000) := rfl
  have hInt10 : (6288791278676932540869458699515336506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25851412080162570738134694775159160825814929 : Int) * 1 * (25155165114707730163477834798061346025000000 : Int) = (25851412080162570738134694775159160825814929 : Int) * 6288791278676932540869458699515336506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P01LogArgument / pow2z q11EdgeS001G032082P01LogK) = N3.frac (25851412080162570738134694775159160825814929) (25155165114707730163477834798061346025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25155165114707730163477834798061346025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1129944011378 : Int)-1) * 25155165114707730163477834798061346025000000 < (25851412080162570738134694775159160825814929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4073389124579457228215178653411260086867903 rfl
  have hInt18 : (25851412080162570738134694775159160825814929 : Int) * 1099511627776 ≤ (1129944011378 : Int) * 25155165114707730163477834798061346025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21081775990128272935262656144650085938132096 rfl
  have hBridge19 : (rup (q11EdgeS001G032082P01LogArgument / pow2z q11EdgeS001G032082P01LogK)) = N3.frac (1129944011378) 1099511627776 := root129_rup_cert (1129944011378 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082P01LogUp = N3.frac (564972005689) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1129944011378 : Int) * 549755813888 = (564972005689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G032082P01LogArgument / pow2z q11EdgeS001G032082P01LogK)) = q11EdgeS001G032082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082P01LogY_exact : logCoordinate q11EdgeS001G032082P01LogDown = q11EdgeS001G032082P01LogY := by
  have hBridge1 : q11EdgeS001G032082P01LogDown = N3.frac (1129944011377) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1129944011377 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (30432383601 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G032082P01LogDown - (1 : Rat)) = N3.frac (30432383601) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1129944011377 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2229455639153 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G032082P01LogDown + (1 : Rat)) = N3.frac (2229455639153) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30432383601 : Int) * 1099511627776 * (2229455639153 : Int) = (30432383601 : Int) * 1099511627776 * (2229455639153 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G032082P01LogDown - (1 : Rat)) / (q11EdgeS001G032082P01LogDown + (1 : Rat))) = N3.frac (30432383601) (2229455639153) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G032082P01LogDown = ((q11EdgeS001G032082P01LogDown - (1 : Rat)) / (q11EdgeS001G032082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G032082P01LogDown = N3.frac (30432383601) (2229455639153) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G032082P01LogY = N3.frac (30432383601) (2229455639153) := rfl
  have hInt23 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30432383601 : Int) * 2229455639153 = (30432383601 : Int) * 2229455639153 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G032082P01LogDown = q11EdgeS001G032082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G032082P01LogH0 : Rat := ((1168089334873191108326985074479780552613041444249349094679773628184511971019253238680419835469962538241132128905638248617603468 : Rat) / 1168016782662046780307845172601440541966504727030729516534924913355469735695716611018750242296005694804727959365230731546928865)
def q11EdgeS001G032082P01LogH1 : Rat := ((235017373477211159232778805318809533412858850845265939068822695124424939445654511666290193187919679009 : Rat) / 704973296881572121937112261630336305786541000791870702016735650435316825261146088072579499185950429955)
def q11EdgeS001G032082P01LogH2 : Rat := ((9456742031083901827061600913369848142354413058338387352626688969557206925408 : Rat) / 47277417080275256778631060496475555330840787279688979692864594264838448037665)
def q11EdgeS001G032082P01LogH3 : Rat := ((271800949627806408361125883567713426181628444723575 : Rat) / 1902330918634313272918557909606312101828745825082637)
def q11EdgeS001G032082P01LogH4 : Rat := ((54683532086206974935676308 : Rat) / 492076772248160062909183491)
def q11EdgeS001G032082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082P01LogP1 : Rat := ((926129971638413727201 : Rat) / 4970472446951111746557409)
def q11EdgeS001G032082P01LogP2 : Rat := ((857716724366969014724900169420672847294401 : Rat) / 24705596345900172375565687137744313010762932793281)
def q11EdgeS001G032082P01LogP3 : Rat := ((794357165611774137850819832865264999687739143934846650948701601 : Rat) / 122798485922792874749691066224611832028157889038153194007440504583995968929)
def q11EdgeS001G032082P01LogP4 : Rat := ((735677979258803098373364526853252982281166566127166002753038599758316422745965948801 : Rat) / 610366490806555949729101525221070394620381818867420521226610952757850065161165444218683549078744961)
def q11EdgeS001G032082P01LogP5 : Rat := ((681333426065960835749546693849738613626743394123010191269408042112870195206474029772038911332076747036001 : Rat) / 3033809825096225403397000448315429979133778511768128614376428346377843469339523664983766863106508298194098595753846055966049)
def q11EdgeS001G032082P01LogP6 : Rat := ((631003306558771564901260466464365371962514556188644697326717578115169950307537564658701062674825410858939413989008027739963201 : Rat) / 15079468144930359827660323989633029161368991029700097175886243267602701137831422221531087400570857568845229224857997865996683478651492157321533407041)
theorem q11EdgeS001G032082P01LogH6_exact : hsum (q11EdgeS001G032082P01LogY ^ 2) 6 0 = q11EdgeS001G032082P01LogH6 := by
  have hBridge1 : q11EdgeS001G032082P01LogY = N3.frac (30432383601) (2229455639153) := rfl
  have hInt2 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30432383601 : Int) * (30432383601 : Int) * (4970472446951111746557409 : Int) = (926129971638413727201 : Int) * 2229455639153 * 2229455639153 := rfl
  have hBridge6 : (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogY) = N3.frac (926129971638413727201) (4970472446951111746557409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P01LogY ^ 2) = (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogY) := pow_two q11EdgeS001G032082P01LogY
  have hBridge8 : (q11EdgeS001G032082P01LogY ^ 2) = N3.frac (926129971638413727201) (4970472446951111746557409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G032082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G032082P01LogH5_exact : hsum (q11EdgeS001G032082P01LogY ^ 2) 5 1 = q11EdgeS001G032082P01LogH5 := by
  have hBridge1 : q11EdgeS001G032082P01LogY = N3.frac (30432383601) (2229455639153) := rfl
  have hInt2 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30432383601 : Int) * (30432383601 : Int) * (4970472446951111746557409 : Int) = (926129971638413727201 : Int) * 2229455639153 * 2229455639153 := rfl
  have hBridge6 : (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogY) = N3.frac (926129971638413727201) (4970472446951111746557409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P01LogY ^ 2) = (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogY) := pow_two q11EdgeS001G032082P01LogY
  have hBridge8 : (q11EdgeS001G032082P01LogY ^ 2) = N3.frac (926129971638413727201) (4970472446951111746557409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (926129971638413727201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4970472446951111746557409 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G032082P01LogY ^ 2) * q11EdgeS001G032082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082P01LogY ^ 2) * q11EdgeS001G032082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082P01LogY ^ 2) * q11EdgeS001G032082P01LogH6)) = q11EdgeS001G032082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P01LogY ^ 2) 5 0 q11EdgeS001G032082P01LogH6 q11EdgeS001G032082P01LogH5 q11EdgeS001G032082P01LogH6_exact hBridge32
theorem q11EdgeS001G032082P01LogH4_exact : hsum (q11EdgeS001G032082P01LogY ^ 2) 4 2 = q11EdgeS001G032082P01LogH4 := by
  have hBridge1 : q11EdgeS001G032082P01LogY = N3.frac (30432383601) (2229455639153) := rfl
  have hInt2 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30432383601 : Int) * (30432383601 : Int) * (4970472446951111746557409 : Int) = (926129971638413727201 : Int) * 2229455639153 * 2229455639153 := rfl
  have hBridge6 : (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogY) = N3.frac (926129971638413727201) (4970472446951111746557409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P01LogY ^ 2) = (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogY) := pow_two q11EdgeS001G032082P01LogY
  have hBridge8 : (q11EdgeS001G032082P01LogY ^ 2) = N3.frac (926129971638413727201) (4970472446951111746557409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P01LogH4 = N3.frac (54683532086206974935676308) (492076772248160062909183491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54675196916462229212131499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (926129971638413727201 : Int) * (1 : Int) * (54675196916462229212131499 : Int) = (926129971638413727201 : Int) * 4970472446951111746557409 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G032082P01LogY ^ 2) * q11EdgeS001G032082P01LogH5) = N3.frac (926129971638413727201) (54675196916462229212131499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54675196916462229212131499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (492076772248160062909183491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54675196916462229212131499 + (926129971638413727201 : Int) * 9) * (492076772248160062909183491 : Int) = (54683532086206974935676308 : Int) * 9 * 54675196916462229212131499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082P01LogY ^ 2) * q11EdgeS001G032082P01LogH5)) = N3.frac (54683532086206974935676308) (492076772248160062909183491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (492076772248160062909183491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (492076772248160062909183491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54683532086206974935676308 : Int) * 492076772248160062909183491 = (54683532086206974935676308 : Int) * 492076772248160062909183491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082P01LogY ^ 2) * q11EdgeS001G032082P01LogH5)) = q11EdgeS001G032082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P01LogY ^ 2) 4 1 q11EdgeS001G032082P01LogH5 q11EdgeS001G032082P01LogH4 q11EdgeS001G032082P01LogH5_exact hBridge32
theorem q11EdgeS001G032082P01LogH3_exact : hsum (q11EdgeS001G032082P01LogY ^ 2) 3 3 = q11EdgeS001G032082P01LogH3 := by
  have hBridge1 : q11EdgeS001G032082P01LogY = N3.frac (30432383601) (2229455639153) := rfl
  have hInt2 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30432383601 : Int) * (30432383601 : Int) * (4970472446951111746557409 : Int) = (926129971638413727201 : Int) * 2229455639153 * 2229455639153 := rfl
  have hBridge6 : (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogY) = N3.frac (926129971638413727201) (4970472446951111746557409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P01LogY ^ 2) = (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogY) := pow_two q11EdgeS001G032082P01LogY
  have hBridge8 : (q11EdgeS001G032082P01LogY ^ 2) = N3.frac (926129971638413727201) (4970472446951111746557409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P01LogH3 = N3.frac (271800949627806408361125883567713426181628444723575) (1902330918634313272918557909606312101828745825082637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P01LogH4 = N3.frac (54683532086206974935676308) (492076772248160062909183491) := rfl
  have hInt19 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (492076772248160062909183491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (271761559804901896131222558515187443118392260726091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (926129971638413727201 : Int) * (54683532086206974935676308 : Int) * (271761559804901896131222558515187443118392260726091 : Int) = (5627117557787461414760721789426151890883428212 : Int) * 4970472446951111746557409 * 492076772248160062909183491 := rfl
  have hBridge23 : ((q11EdgeS001G032082P01LogY ^ 2) * q11EdgeS001G032082P01LogH4) = N3.frac (5627117557787461414760721789426151890883428212) (271761559804901896131222558515187443118392260726091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (271761559804901896131222558515187443118392260726091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1902330918634313272918557909606312101828745825082637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 271761559804901896131222558515187443118392260726091 + (5627117557787461414760721789426151890883428212 : Int) * 7) * (1902330918634313272918557909606312101828745825082637 : Int) = (271800949627806408361125883567713426181628444723575 : Int) * 7 * 271761559804901896131222558515187443118392260726091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082P01LogY ^ 2) * q11EdgeS001G032082P01LogH4)) = N3.frac (271800949627806408361125883567713426181628444723575) (1902330918634313272918557909606312101828745825082637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1902330918634313272918557909606312101828745825082637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1902330918634313272918557909606312101828745825082637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (271800949627806408361125883567713426181628444723575 : Int) * 1902330918634313272918557909606312101828745825082637 = (271800949627806408361125883567713426181628444723575 : Int) * 1902330918634313272918557909606312101828745825082637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082P01LogY ^ 2) * q11EdgeS001G032082P01LogH4)) = q11EdgeS001G032082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P01LogY ^ 2) 3 2 q11EdgeS001G032082P01LogH4 q11EdgeS001G032082P01LogH3 q11EdgeS001G032082P01LogH4_exact hBridge32
theorem q11EdgeS001G032082P01LogH2_exact : hsum (q11EdgeS001G032082P01LogY ^ 2) 2 4 = q11EdgeS001G032082P01LogH2 := by
  have hBridge1 : q11EdgeS001G032082P01LogY = N3.frac (30432383601) (2229455639153) := rfl
  have hInt2 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30432383601 : Int) * (30432383601 : Int) * (4970472446951111746557409 : Int) = (926129971638413727201 : Int) * 2229455639153 * 2229455639153 := rfl
  have hBridge6 : (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogY) = N3.frac (926129971638413727201) (4970472446951111746557409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P01LogY ^ 2) = (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogY) := pow_two q11EdgeS001G032082P01LogY
  have hBridge8 : (q11EdgeS001G032082P01LogY ^ 2) = N3.frac (926129971638413727201) (4970472446951111746557409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P01LogH2 = N3.frac (9456742031083901827061600913369848142354413058338387352626688969557206925408) (47277417080275256778631060496475555330840787279688979692864594264838448037665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P01LogH3 = N3.frac (271800949627806408361125883567713426181628444723575) (1902330918634313272918557909606312101828745825082637) := rfl
  have hInt19 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1902330918634313272918557909606312101828745825082637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9455483416055051355726212099295111066168157455937795938572918852967689607533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (926129971638413727201 : Int) * (271800949627806408361125883567713426181628444723575 : Int) * (9455483416055051355726212099295111066168157455937795938572918852967689607533 : Int) = (251723005770094267077762814947415237251120480118282810754023317903463575 : Int) * 4970472446951111746557409 * 1902330918634313272918557909606312101828745825082637 := rfl
  have hBridge23 : ((q11EdgeS001G032082P01LogY ^ 2) * q11EdgeS001G032082P01LogH3) = N3.frac (251723005770094267077762814947415237251120480118282810754023317903463575) (9455483416055051355726212099295111066168157455937795938572918852967689607533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9455483416055051355726212099295111066168157455937795938572918852967689607533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47277417080275256778631060496475555330840787279688979692864594264838448037665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9455483416055051355726212099295111066168157455937795938572918852967689607533 + (251723005770094267077762814947415237251120480118282810754023317903463575 : Int) * 5) * (47277417080275256778631060496475555330840787279688979692864594264838448037665 : Int) = (9456742031083901827061600913369848142354413058338387352626688969557206925408 : Int) * 5 * 9455483416055051355726212099295111066168157455937795938572918852967689607533 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082P01LogY ^ 2) * q11EdgeS001G032082P01LogH3)) = N3.frac (9456742031083901827061600913369848142354413058338387352626688969557206925408) (47277417080275256778631060496475555330840787279688979692864594264838448037665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47277417080275256778631060496475555330840787279688979692864594264838448037665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47277417080275256778631060496475555330840787279688979692864594264838448037665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9456742031083901827061600913369848142354413058338387352626688969557206925408 : Int) * 47277417080275256778631060496475555330840787279688979692864594264838448037665 = (9456742031083901827061600913369848142354413058338387352626688969557206925408 : Int) * 47277417080275256778631060496475555330840787279688979692864594264838448037665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082P01LogY ^ 2) * q11EdgeS001G032082P01LogH3)) = q11EdgeS001G032082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P01LogY ^ 2) 2 3 q11EdgeS001G032082P01LogH3 q11EdgeS001G032082P01LogH2 q11EdgeS001G032082P01LogH3_exact hBridge32
theorem q11EdgeS001G032082P01LogH1_exact : hsum (q11EdgeS001G032082P01LogY ^ 2) 1 5 = q11EdgeS001G032082P01LogH1 := by
  have hBridge1 : q11EdgeS001G032082P01LogY = N3.frac (30432383601) (2229455639153) := rfl
  have hInt2 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30432383601 : Int) * (30432383601 : Int) * (4970472446951111746557409 : Int) = (926129971638413727201 : Int) * 2229455639153 * 2229455639153 := rfl
  have hBridge6 : (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogY) = N3.frac (926129971638413727201) (4970472446951111746557409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P01LogY ^ 2) = (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogY) := pow_two q11EdgeS001G032082P01LogY
  have hBridge8 : (q11EdgeS001G032082P01LogY ^ 2) = N3.frac (926129971638413727201) (4970472446951111746557409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P01LogH1 = N3.frac (235017373477211159232778805318809533412858850845265939068822695124424939445654511666290193187919679009) (704973296881572121937112261630336305786541000791870702016735650435316825261146088072579499185950429955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P01LogH2 = N3.frac (9456742031083901827061600913369848142354413058338387352626688969557206925408) (47277417080275256778631060496475555330840787279688979692864594264838448037665) := rfl
  have hInt19 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47277417080275256778631060496475555330840787279688979692864594264838448037665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (234991098960524040645704087210112101928847000263956900672245216811772275087048696024193166395316809985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (926129971638413727201 : Int) * (9456742031083901827061600913369848142354413058338387352626688969557206925408 : Int) * (234991098960524040645704087210112101928847000263956900672245216811772275087048696024193166395316809985 : Int) = (8758172229039529024906036232477161337283527103012798859159437550888119535271880699008930867623008 : Int) * 4970472446951111746557409 * 47277417080275256778631060496475555330840787279688979692864594264838448037665 := rfl
  have hBridge23 : ((q11EdgeS001G032082P01LogY ^ 2) * q11EdgeS001G032082P01LogH2) = N3.frac (8758172229039529024906036232477161337283527103012798859159437550888119535271880699008930867623008) (234991098960524040645704087210112101928847000263956900672245216811772275087048696024193166395316809985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (234991098960524040645704087210112101928847000263956900672245216811772275087048696024193166395316809985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (704973296881572121937112261630336305786541000791870702016735650435316825261146088072579499185950429955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 234991098960524040645704087210112101928847000263956900672245216811772275087048696024193166395316809985 + (8758172229039529024906036232477161337283527103012798859159437550888119535271880699008930867623008 : Int) * 3) * (704973296881572121937112261630336305786541000791870702016735650435316825261146088072579499185950429955 : Int) = (235017373477211159232778805318809533412858850845265939068822695124424939445654511666290193187919679009 : Int) * 3 * 234991098960524040645704087210112101928847000263956900672245216811772275087048696024193166395316809985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082P01LogY ^ 2) * q11EdgeS001G032082P01LogH2)) = N3.frac (235017373477211159232778805318809533412858850845265939068822695124424939445654511666290193187919679009) (704973296881572121937112261630336305786541000791870702016735650435316825261146088072579499185950429955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (704973296881572121937112261630336305786541000791870702016735650435316825261146088072579499185950429955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (704973296881572121937112261630336305786541000791870702016735650435316825261146088072579499185950429955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (235017373477211159232778805318809533412858850845265939068822695124424939445654511666290193187919679009 : Int) * 704973296881572121937112261630336305786541000791870702016735650435316825261146088072579499185950429955 = (235017373477211159232778805318809533412858850845265939068822695124424939445654511666290193187919679009 : Int) * 704973296881572121937112261630336305786541000791870702016735650435316825261146088072579499185950429955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082P01LogY ^ 2) * q11EdgeS001G032082P01LogH2)) = q11EdgeS001G032082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P01LogY ^ 2) 1 4 q11EdgeS001G032082P01LogH2 q11EdgeS001G032082P01LogH1 q11EdgeS001G032082P01LogH2_exact hBridge32
theorem q11EdgeS001G032082P01LogH0_exact : hsum (q11EdgeS001G032082P01LogY ^ 2) 0 6 = q11EdgeS001G032082P01LogH0 := by
  have hBridge1 : q11EdgeS001G032082P01LogY = N3.frac (30432383601) (2229455639153) := rfl
  have hInt2 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30432383601 : Int) * (30432383601 : Int) * (4970472446951111746557409 : Int) = (926129971638413727201 : Int) * 2229455639153 * 2229455639153 := rfl
  have hBridge6 : (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogY) = N3.frac (926129971638413727201) (4970472446951111746557409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P01LogY ^ 2) = (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogY) := pow_two q11EdgeS001G032082P01LogY
  have hBridge8 : (q11EdgeS001G032082P01LogY ^ 2) = N3.frac (926129971638413727201) (4970472446951111746557409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P01LogH0 = N3.frac (1168089334873191108326985074479780552613041444249349094679773628184511971019253238680419835469962538241132128905638248617603468) (1168016782662046780307845172601440541966504727030729516534924913355469735695716611018750242296005694804727959365230731546928865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P01LogH1 = N3.frac (235017373477211159232778805318809533412858850845265939068822695124424939445654511666290193187919679009) (704973296881572121937112261630336305786541000791870702016735650435316825261146088072579499185950429955) := rfl
  have hInt19 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (704973296881572121937112261630336305786541000791870702016735650435316825261146088072579499185950429955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1168016782662046780307845172601440541966504727030729516534924913355469735695716611018750242296005694804727959365230731546928865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (926129971638413727201 : Int) * (235017373477211159232778805318809533412858850845265939068822695124424939445654511666290193187919679009 : Int) * (1168016782662046780307845172601440541966504727030729516534924913355469735695716611018750242296005694804727959365230731546928865 : Int) = (72552211144328019139901878340010646536717218619578144848714829042235323536627661669593173956843436404169540407517070674603 : Int) * 4970472446951111746557409 * 704973296881572121937112261630336305786541000791870702016735650435316825261146088072579499185950429955 := rfl
  have hBridge23 : ((q11EdgeS001G032082P01LogY ^ 2) * q11EdgeS001G032082P01LogH1) = N3.frac (72552211144328019139901878340010646536717218619578144848714829042235323536627661669593173956843436404169540407517070674603) (1168016782662046780307845172601440541966504727030729516534924913355469735695716611018750242296005694804727959365230731546928865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1168016782662046780307845172601440541966504727030729516534924913355469735695716611018750242296005694804727959365230731546928865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1168016782662046780307845172601440541966504727030729516534924913355469735695716611018750242296005694804727959365230731546928865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1168016782662046780307845172601440541966504727030729516534924913355469735695716611018750242296005694804727959365230731546928865 + (72552211144328019139901878340010646536717218619578144848714829042235323536627661669593173956843436404169540407517070674603 : Int) * 1) * (1168016782662046780307845172601440541966504727030729516534924913355469735695716611018750242296005694804727959365230731546928865 : Int) = (1168089334873191108326985074479780552613041444249349094679773628184511971019253238680419835469962538241132128905638248617603468 : Int) * 1 * 1168016782662046780307845172601440541966504727030729516534924913355469735695716611018750242296005694804727959365230731546928865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082P01LogY ^ 2) * q11EdgeS001G032082P01LogH1)) = N3.frac (1168089334873191108326985074479780552613041444249349094679773628184511971019253238680419835469962538241132128905638248617603468) (1168016782662046780307845172601440541966504727030729516534924913355469735695716611018750242296005694804727959365230731546928865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1168016782662046780307845172601440541966504727030729516534924913355469735695716611018750242296005694804727959365230731546928865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1168016782662046780307845172601440541966504727030729516534924913355469735695716611018750242296005694804727959365230731546928865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1168089334873191108326985074479780552613041444249349094679773628184511971019253238680419835469962538241132128905638248617603468 : Int) * 1168016782662046780307845172601440541966504727030729516534924913355469735695716611018750242296005694804727959365230731546928865 = (1168089334873191108326985074479780552613041444249349094679773628184511971019253238680419835469962538241132128905638248617603468 : Int) * 1168016782662046780307845172601440541966504727030729516534924913355469735695716611018750242296005694804727959365230731546928865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082P01LogY ^ 2) * q11EdgeS001G032082P01LogH1)) = q11EdgeS001G032082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P01LogY ^ 2) 0 5 q11EdgeS001G032082P01LogH1 q11EdgeS001G032082P01LogH0 q11EdgeS001G032082P01LogH1_exact hBridge32
theorem q11EdgeS001G032082P01LogP0_exact : (q11EdgeS001G032082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G032082P01LogP0 := by
  have hBridge1 : q11EdgeS001G032082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G032082P01LogP1_exact : (q11EdgeS001G032082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G032082P01LogP1 := by
  have hBridge1 : q11EdgeS001G032082P01LogP1 = N3.frac (926129971638413727201) (4970472446951111746557409) := rfl
  have hBridge2 : q11EdgeS001G032082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082P01LogY = N3.frac (30432383601) (2229455639153) := rfl
  have hInt4 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30432383601 : Int) * (30432383601 : Int) * (4970472446951111746557409 : Int) = (926129971638413727201 : Int) * 2229455639153 * 2229455639153 := rfl
  have hBridge8 : (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogY) = N3.frac (926129971638413727201) (4970472446951111746557409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P01LogY ^ 2) = (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogY) := pow_two q11EdgeS001G032082P01LogY
  have hBridge10 : (q11EdgeS001G032082P01LogY ^ 2) = N3.frac (926129971638413727201) (4970472446951111746557409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (926129971638413727201 : Int) * (4970472446951111746557409 : Int) = (926129971638413727201 : Int) * 1 * 4970472446951111746557409 := rfl
  have hBridge15 : (q11EdgeS001G032082P01LogP0 * (q11EdgeS001G032082P01LogY ^ 2)) = N3.frac (926129971638413727201) (4970472446951111746557409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (926129971638413727201 : Int) * 4970472446951111746557409 = (926129971638413727201 : Int) * 4970472446951111746557409 := rfl
  have hBridge19 : (q11EdgeS001G032082P01LogP0 * (q11EdgeS001G032082P01LogY ^ 2)) = q11EdgeS001G032082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P01LogY ^ 2) 0 q11EdgeS001G032082P01LogP0 q11EdgeS001G032082P01LogP1 q11EdgeS001G032082P01LogP0_exact hBridge19
theorem q11EdgeS001G032082P01LogP2_exact : (q11EdgeS001G032082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G032082P01LogP2 := by
  have hBridge1 : q11EdgeS001G032082P01LogP2 = N3.frac (857716724366969014724900169420672847294401) (24705596345900172375565687137744313010762932793281) := rfl
  have hBridge2 : q11EdgeS001G032082P01LogP1 = N3.frac (926129971638413727201) (4970472446951111746557409) := rfl
  have hBridge3 : q11EdgeS001G032082P01LogY = N3.frac (30432383601) (2229455639153) := rfl
  have hInt4 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30432383601 : Int) * (30432383601 : Int) * (4970472446951111746557409 : Int) = (926129971638413727201 : Int) * 2229455639153 * 2229455639153 := rfl
  have hBridge8 : (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogY) = N3.frac (926129971638413727201) (4970472446951111746557409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P01LogY ^ 2) = (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogY) := pow_two q11EdgeS001G032082P01LogY
  have hBridge10 : (q11EdgeS001G032082P01LogY ^ 2) = N3.frac (926129971638413727201) (4970472446951111746557409) := hBridge9.trans hBridge8
  have hInt11 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24705596345900172375565687137744313010762932793281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (926129971638413727201 : Int) * (926129971638413727201 : Int) * (24705596345900172375565687137744313010762932793281 : Int) = (857716724366969014724900169420672847294401 : Int) * 4970472446951111746557409 * 4970472446951111746557409 := rfl
  have hBridge15 : (q11EdgeS001G032082P01LogP1 * (q11EdgeS001G032082P01LogY ^ 2)) = N3.frac (857716724366969014724900169420672847294401) (24705596345900172375565687137744313010762932793281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24705596345900172375565687137744313010762932793281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24705596345900172375565687137744313010762932793281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (857716724366969014724900169420672847294401 : Int) * 24705596345900172375565687137744313010762932793281 = (857716724366969014724900169420672847294401 : Int) * 24705596345900172375565687137744313010762932793281 := rfl
  have hBridge19 : (q11EdgeS001G032082P01LogP1 * (q11EdgeS001G032082P01LogY ^ 2)) = q11EdgeS001G032082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P01LogY ^ 2) 1 q11EdgeS001G032082P01LogP1 q11EdgeS001G032082P01LogP2 q11EdgeS001G032082P01LogP1_exact hBridge19
theorem q11EdgeS001G032082P01LogP3_exact : (q11EdgeS001G032082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G032082P01LogP3 := by
  have hBridge1 : q11EdgeS001G032082P01LogP3 = N3.frac (794357165611774137850819832865264999687739143934846650948701601) (122798485922792874749691066224611832028157889038153194007440504583995968929) := rfl
  have hBridge2 : q11EdgeS001G032082P01LogP2 = N3.frac (857716724366969014724900169420672847294401) (24705596345900172375565687137744313010762932793281) := rfl
  have hBridge3 : q11EdgeS001G032082P01LogY = N3.frac (30432383601) (2229455639153) := rfl
  have hInt4 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30432383601 : Int) * (30432383601 : Int) * (4970472446951111746557409 : Int) = (926129971638413727201 : Int) * 2229455639153 * 2229455639153 := rfl
  have hBridge8 : (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogY) = N3.frac (926129971638413727201) (4970472446951111746557409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P01LogY ^ 2) = (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogY) := pow_two q11EdgeS001G032082P01LogY
  have hBridge10 : (q11EdgeS001G032082P01LogY ^ 2) = N3.frac (926129971638413727201) (4970472446951111746557409) := hBridge9.trans hBridge8
  have hInt11 : (24705596345900172375565687137744313010762932793281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (122798485922792874749691066224611832028157889038153194007440504583995968929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (857716724366969014724900169420672847294401 : Int) * (926129971638413727201 : Int) * (122798485922792874749691066224611832028157889038153194007440504583995968929 : Int) = (794357165611774137850819832865264999687739143934846650948701601 : Int) * 24705596345900172375565687137744313010762932793281 * 4970472446951111746557409 := rfl
  have hBridge15 : (q11EdgeS001G032082P01LogP2 * (q11EdgeS001G032082P01LogY ^ 2)) = N3.frac (794357165611774137850819832865264999687739143934846650948701601) (122798485922792874749691066224611832028157889038153194007440504583995968929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122798485922792874749691066224611832028157889038153194007440504583995968929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122798485922792874749691066224611832028157889038153194007440504583995968929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (794357165611774137850819832865264999687739143934846650948701601 : Int) * 122798485922792874749691066224611832028157889038153194007440504583995968929 = (794357165611774137850819832865264999687739143934846650948701601 : Int) * 122798485922792874749691066224611832028157889038153194007440504583995968929 := rfl
  have hBridge19 : (q11EdgeS001G032082P01LogP2 * (q11EdgeS001G032082P01LogY ^ 2)) = q11EdgeS001G032082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P01LogY ^ 2) 2 q11EdgeS001G032082P01LogP2 q11EdgeS001G032082P01LogP3 q11EdgeS001G032082P01LogP2_exact hBridge19
theorem q11EdgeS001G032082P01LogP4_exact : (q11EdgeS001G032082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G032082P01LogP4 := by
  have hBridge1 : q11EdgeS001G032082P01LogP4 = N3.frac (735677979258803098373364526853252982281166566127166002753038599758316422745965948801) (610366490806555949729101525221070394620381818867420521226610952757850065161165444218683549078744961) := rfl
  have hBridge2 : q11EdgeS001G032082P01LogP3 = N3.frac (794357165611774137850819832865264999687739143934846650948701601) (122798485922792874749691066224611832028157889038153194007440504583995968929) := rfl
  have hBridge3 : q11EdgeS001G032082P01LogY = N3.frac (30432383601) (2229455639153) := rfl
  have hInt4 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30432383601 : Int) * (30432383601 : Int) * (4970472446951111746557409 : Int) = (926129971638413727201 : Int) * 2229455639153 * 2229455639153 := rfl
  have hBridge8 : (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogY) = N3.frac (926129971638413727201) (4970472446951111746557409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P01LogY ^ 2) = (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogY) := pow_two q11EdgeS001G032082P01LogY
  have hBridge10 : (q11EdgeS001G032082P01LogY ^ 2) = N3.frac (926129971638413727201) (4970472446951111746557409) := hBridge9.trans hBridge8
  have hInt11 : (122798485922792874749691066224611832028157889038153194007440504583995968929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (610366490806555949729101525221070394620381818867420521226610952757850065161165444218683549078744961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (794357165611774137850819832865264999687739143934846650948701601 : Int) * (926129971638413727201 : Int) * (610366490806555949729101525221070394620381818867420521226610952757850065161165444218683549078744961 : Int) = (735677979258803098373364526853252982281166566127166002753038599758316422745965948801 : Int) * 122798485922792874749691066224611832028157889038153194007440504583995968929 * 4970472446951111746557409 := rfl
  have hBridge15 : (q11EdgeS001G032082P01LogP3 * (q11EdgeS001G032082P01LogY ^ 2)) = N3.frac (735677979258803098373364526853252982281166566127166002753038599758316422745965948801) (610366490806555949729101525221070394620381818867420521226610952757850065161165444218683549078744961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (610366490806555949729101525221070394620381818867420521226610952757850065161165444218683549078744961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (610366490806555949729101525221070394620381818867420521226610952757850065161165444218683549078744961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (735677979258803098373364526853252982281166566127166002753038599758316422745965948801 : Int) * 610366490806555949729101525221070394620381818867420521226610952757850065161165444218683549078744961 = (735677979258803098373364526853252982281166566127166002753038599758316422745965948801 : Int) * 610366490806555949729101525221070394620381818867420521226610952757850065161165444218683549078744961 := rfl
  have hBridge19 : (q11EdgeS001G032082P01LogP3 * (q11EdgeS001G032082P01LogY ^ 2)) = q11EdgeS001G032082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P01LogY ^ 2) 3 q11EdgeS001G032082P01LogP3 q11EdgeS001G032082P01LogP4 q11EdgeS001G032082P01LogP3_exact hBridge19
theorem q11EdgeS001G032082P01LogP5_exact : (q11EdgeS001G032082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G032082P01LogP5 := by
  have hBridge1 : q11EdgeS001G032082P01LogP5 = N3.frac (681333426065960835749546693849738613626743394123010191269408042112870195206474029772038911332076747036001) (3033809825096225403397000448315429979133778511768128614376428346377843469339523664983766863106508298194098595753846055966049) := rfl
  have hBridge2 : q11EdgeS001G032082P01LogP4 = N3.frac (735677979258803098373364526853252982281166566127166002753038599758316422745965948801) (610366490806555949729101525221070394620381818867420521226610952757850065161165444218683549078744961) := rfl
  have hBridge3 : q11EdgeS001G032082P01LogY = N3.frac (30432383601) (2229455639153) := rfl
  have hInt4 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30432383601 : Int) * (30432383601 : Int) * (4970472446951111746557409 : Int) = (926129971638413727201 : Int) * 2229455639153 * 2229455639153 := rfl
  have hBridge8 : (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogY) = N3.frac (926129971638413727201) (4970472446951111746557409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P01LogY ^ 2) = (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogY) := pow_two q11EdgeS001G032082P01LogY
  have hBridge10 : (q11EdgeS001G032082P01LogY ^ 2) = N3.frac (926129971638413727201) (4970472446951111746557409) := hBridge9.trans hBridge8
  have hInt11 : (610366490806555949729101525221070394620381818867420521226610952757850065161165444218683549078744961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3033809825096225403397000448315429979133778511768128614376428346377843469339523664983766863106508298194098595753846055966049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (735677979258803098373364526853252982281166566127166002753038599758316422745965948801 : Int) * (926129971638413727201 : Int) * (3033809825096225403397000448315429979133778511768128614376428346377843469339523664983766863106508298194098595753846055966049 : Int) = (681333426065960835749546693849738613626743394123010191269408042112870195206474029772038911332076747036001 : Int) * 610366490806555949729101525221070394620381818867420521226610952757850065161165444218683549078744961 * 4970472446951111746557409 := rfl
  have hBridge15 : (q11EdgeS001G032082P01LogP4 * (q11EdgeS001G032082P01LogY ^ 2)) = N3.frac (681333426065960835749546693849738613626743394123010191269408042112870195206474029772038911332076747036001) (3033809825096225403397000448315429979133778511768128614376428346377843469339523664983766863106508298194098595753846055966049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3033809825096225403397000448315429979133778511768128614376428346377843469339523664983766863106508298194098595753846055966049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3033809825096225403397000448315429979133778511768128614376428346377843469339523664983766863106508298194098595753846055966049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (681333426065960835749546693849738613626743394123010191269408042112870195206474029772038911332076747036001 : Int) * 3033809825096225403397000448315429979133778511768128614376428346377843469339523664983766863106508298194098595753846055966049 = (681333426065960835749546693849738613626743394123010191269408042112870195206474029772038911332076747036001 : Int) * 3033809825096225403397000448315429979133778511768128614376428346377843469339523664983766863106508298194098595753846055966049 := rfl
  have hBridge19 : (q11EdgeS001G032082P01LogP4 * (q11EdgeS001G032082P01LogY ^ 2)) = q11EdgeS001G032082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P01LogY ^ 2) 4 q11EdgeS001G032082P01LogP4 q11EdgeS001G032082P01LogP5 q11EdgeS001G032082P01LogP4_exact hBridge19
theorem q11EdgeS001G032082P01LogP6_exact : (q11EdgeS001G032082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G032082P01LogP6 := by
  have hBridge1 : q11EdgeS001G032082P01LogP6 = N3.frac (631003306558771564901260466464365371962514556188644697326717578115169950307537564658701062674825410858939413989008027739963201) (15079468144930359827660323989633029161368991029700097175886243267602701137831422221531087400570857568845229224857997865996683478651492157321533407041) := rfl
  have hBridge2 : q11EdgeS001G032082P01LogP5 = N3.frac (681333426065960835749546693849738613626743394123010191269408042112870195206474029772038911332076747036001) (3033809825096225403397000448315429979133778511768128614376428346377843469339523664983766863106508298194098595753846055966049) := rfl
  have hBridge3 : q11EdgeS001G032082P01LogY = N3.frac (30432383601) (2229455639153) := rfl
  have hInt4 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30432383601 : Int) * (30432383601 : Int) * (4970472446951111746557409 : Int) = (926129971638413727201 : Int) * 2229455639153 * 2229455639153 := rfl
  have hBridge8 : (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogY) = N3.frac (926129971638413727201) (4970472446951111746557409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P01LogY ^ 2) = (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogY) := pow_two q11EdgeS001G032082P01LogY
  have hBridge10 : (q11EdgeS001G032082P01LogY ^ 2) = N3.frac (926129971638413727201) (4970472446951111746557409) := hBridge9.trans hBridge8
  have hInt11 : (3033809825096225403397000448315429979133778511768128614376428346377843469339523664983766863106508298194098595753846055966049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15079468144930359827660323989633029161368991029700097175886243267602701137831422221531087400570857568845229224857997865996683478651492157321533407041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (681333426065960835749546693849738613626743394123010191269408042112870195206474029772038911332076747036001 : Int) * (926129971638413727201 : Int) * (15079468144930359827660323989633029161368991029700097175886243267602701137831422221531087400570857568845229224857997865996683478651492157321533407041 : Int) = (631003306558771564901260466464365371962514556188644697326717578115169950307537564658701062674825410858939413989008027739963201 : Int) * 3033809825096225403397000448315429979133778511768128614376428346377843469339523664983766863106508298194098595753846055966049 * 4970472446951111746557409 := rfl
  have hBridge15 : (q11EdgeS001G032082P01LogP5 * (q11EdgeS001G032082P01LogY ^ 2)) = N3.frac (631003306558771564901260466464365371962514556188644697326717578115169950307537564658701062674825410858939413989008027739963201) (15079468144930359827660323989633029161368991029700097175886243267602701137831422221531087400570857568845229224857997865996683478651492157321533407041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15079468144930359827660323989633029161368991029700097175886243267602701137831422221531087400570857568845229224857997865996683478651492157321533407041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15079468144930359827660323989633029161368991029700097175886243267602701137831422221531087400570857568845229224857997865996683478651492157321533407041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (631003306558771564901260466464365371962514556188644697326717578115169950307537564658701062674825410858939413989008027739963201 : Int) * 15079468144930359827660323989633029161368991029700097175886243267602701137831422221531087400570857568845229224857997865996683478651492157321533407041 = (631003306558771564901260466464365371962514556188644697326717578115169950307537564658701062674825410858939413989008027739963201 : Int) * 15079468144930359827660323989633029161368991029700097175886243267602701137831422221531087400570857568845229224857997865996683478651492157321533407041 := rfl
  have hBridge19 : (q11EdgeS001G032082P01LogP5 * (q11EdgeS001G032082P01LogY ^ 2)) = q11EdgeS001G032082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P01LogY ^ 2) 5 q11EdgeS001G032082P01LogP5 q11EdgeS001G032082P01LogP6 q11EdgeS001G032082P01LogP5_exact hBridge19
def q11EdgeS001G032082P01LogPositive : QI := ⟨((777132805687 : Rat) / 549755813888), ((97141600711 : Rat) / 68719476736)⟩
theorem q11EdgeS001G032082P01LogPositive_exact : logPos q11EdgeS001G032082P01LogArgument q11EdgeS001G032082P01LogK = q11EdgeS001G032082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G032082P01LogArgument q11EdgeS001G032082P01LogK q11EdgeS001G032082P01LogDown q11EdgeS001G032082P01LogUp q11EdgeS001G032082P01LogY q11EdgeS001G032082P01LogH0 q11EdgeS001G032082P01LogP6 q11EdgeS001G032082P01LogPositive
    q11EdgeS001G032082P01LogDown_exact q11EdgeS001G032082P01LogUp_exact q11EdgeS001G032082P01LogY_exact q11EdgeS001G032082P01LogH0_exact q11EdgeS001G032082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P01LogDown = N3.frac (1129944011377) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G032082P01LogUp = N3.frac (564972005689) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G032082P01LogY = N3.frac (30432383601) (2229455639153) := rfl
  have hBridge7 : q11EdgeS001G032082P01LogH0 = N3.frac (1168089334873191108326985074479780552613041444249349094679773628184511971019253238680419835469962538241132128905638248617603468) (1168016782662046780307845172601440541966504727030729516534924913355469735695716611018750242296005694804727959365230731546928865) := rfl
  have hBridge8 : q11EdgeS001G032082P01LogP6 = N3.frac (631003306558771564901260466464365371962514556188644697326717578115169950307537564658701062674825410858939413989008027739963201) (15079468144930359827660323989633029161368991029700097175886243267602701137831422221531087400570857568845229224857997865996683478651492157321533407041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1129944011377 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1129944011376 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G032082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2229455639153 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2229455639152 rfl
  have hInt15 : (0 : Int) * 2229455639153 ≤ (30432383601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30432383601 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G032082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1168016782662046780307845172601440541966504727030729516534924913355469735695716611018750242296005694804727959365230731546928865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2604041602731244193386412733382310227218460515719690870158233704551781925484041856143166903905314990529802624172899892766276053132799851345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30432383601 : Int) * (1168089334873191108326985074479780552613041444249349094679773628184511971019253238680419835469962538241132128905638248617603468 : Int) * (2604041602731244193386412733382310227218460515719690870158233704551781925484041856143166903905314990529802624172899892766276053132799851345 : Int) = (35547742719097898499589155126370237295419840146707247143856939308754613509034509516084147480751206076853764783382163513668716699483928268 : Int) * 2229455639153 * 1168016782662046780307845172601440541966504727030729516534924913355469735695716611018750242296005694804727959365230731546928865 := rfl
  have hBridge21 : (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogH0) = N3.frac (35547742719097898499589155126370237295419840146707247143856939308754613509034509516084147480751206076853764783382163513668716699483928268) (2604041602731244193386412733382310227218460515719690870158233704551781925484041856143166903905314990529802624172899892766276053132799851345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2604041602731244193386412733382310227218460515719690870158233704551781925484041856143166903905314990529802624172899892766276053132799851345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2604041602731244193386412733382310227218460515719690870158233704551781925484041856143166903905314990529802624172899892766276053132799851345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (35547742719097898499589155126370237295419840146707247143856939308754613509034509516084147480751206076853764783382163513668716699483928268 : Int) * (2604041602731244193386412733382310227218460515719690870158233704551781925484041856143166903905314990529802624172899892766276053132799851345 : Int) = (71095485438195796999178310252740474590839680293414494287713878617509227018069019032168294961502412153707529566764327027337433398967856536 : Int) * 1 * 2604041602731244193386412733382310227218460515719690870158233704551781925484041856143166903905314990529802624172899892766276053132799851345 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogH0)) = N3.frac (71095485438195796999178310252740474590839680293414494287713878617509227018069019032168294961502412153707529566764327027337433398967856536) (2604041602731244193386412733382310227218460515719690870158233704551781925484041856143166903905314990529802624172899892766276053132799851345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15079468144930359827660323989633029161368991029700097175886243267602701137831422221531087400570857568845229224857997865996683478651492157321533407041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33619005291143018606250722548886363974879391472594753755171674743393223283313193777270597618898806598215168221640582387999546010275197878138446090524634365476273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30432383601 : Int) * (631003306558771564901260466464365371962514556188644697326717578115169950307537564658701062674825410858939413989008027739963201 : Int) * (33619005291143018606250722548886363974879391472594753755171674743393223283313193777270597618898806598215168221640582387999546010275197878138446090524634365476273 : Int) = (19202934678695935514406226203859763196584293166479103949341208563390534485067091089410931381706630028961675146531637897651009210455866801 : Int) * 2229455639153 * 15079468144930359827660323989633029161368991029700097175886243267602701137831422221531087400570857568845229224857997865996683478651492157321533407041 := rfl
  have hBridge31 : (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogP6) = N3.frac (19202934678695935514406226203859763196584293166479103949341208563390534485067091089410931381706630028961675146531637897651009210455866801) (33619005291143018606250722548886363974879391472594753755171674743393223283313193777270597618898806598215168221640582387999546010275197878138446090524634365476273) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2229455639153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (30432383601 : Int) * (30432383601 : Int) * (4970472446951111746557409 : Int) = (926129971638413727201 : Int) * 2229455639153 * 2229455639153 := rfl
  have hBridge36 : (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogY) = N3.frac (926129971638413727201) (4970472446951111746557409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G032082P01LogY ^ 2) = (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogY) := pow_two q11EdgeS001G032082P01LogY
  have hBridge38 : (q11EdgeS001G032082P01LogY ^ 2) = N3.frac (926129971638413727201) (4970472446951111746557409) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4970472446951111746557409 - (926129971638413727201 : Int) * 1) * (4970472446951111746557409 : Int) = (4969546316979473332830208 : Int) * 1 * 4970472446951111746557409 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G032082P01LogY ^ 2)) = N3.frac (4969546316979473332830208) (4970472446951111746557409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33619005291143018606250722548886363974879391472594753755171674743393223283313193777270597618898806598215168221640582387999546010275197878138446090524634365476273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4970472446951111746557409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33612741184712673835832538143266734628672128191567411622895252742755371300750574076534631206057277666784738998459130333486188540168020096582829645260434624741376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4969546316979473332830208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (19202934678695935514406226203859763196584293166479103949341208563390534485067091089410931381706630028961675146531637897651009210455866801 : Int) * 4970472446951111746557409 * (33612741184712673835832538143266734628672128191567411622895252742755371300750574076534631206057277666784738998459130333486188540168020096582829645260434624741376 : Int) = (19202934678695935514406226203859763196584293166479103949341208563390534485067091089410931381706630028961675146531637897651009210455866801 : Int) * 33619005291143018606250722548886363974879391472594753755171674743393223283313193777270597618898806598215168221640582387999546010275197878138446090524634365476273 * (4969546316979473332830208 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogP6) / ((1 : Rat) - (q11EdgeS001G032082P01LogY ^ 2))) = N3.frac (19202934678695935514406226203859763196584293166479103949341208563390534485067091089410931381706630028961675146531637897651009210455866801) (33612741184712673835832538143266734628672128191567411622895252742755371300750574076534631206057277666784738998459130333486188540168020096582829645260434624741376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33612741184712673835832538143266734628672128191567411622895252742755371300750574076534631206057277666784738998459130333486188540168020096582829645260434624741376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16806370592356336917916269071633367314336064095783705811447626371377685650375287038267315603028638833392369499229565166743094270084010048291414822630217312370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (19202934678695935514406226203859763196584293166479103949341208563390534485067091089410931381706630028961675146531637897651009210455866801 : Int) * (16806370592356336917916269071633367314336064095783705811447626371377685650375287038267315603028638833392369499229565166743094270084010048291414822630217312370688 : Int) = (19202934678695935514406226203859763196584293166479103949341208563390534485067091089410931381706630028961675146531637897651009210455866801 : Int) * 1 * 33612741184712673835832538143266734628672128191567411622895252742755371300750574076534631206057277666784738998459130333486188540168020096582829645260434624741376 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogP6) / ((1 : Rat) - (q11EdgeS001G032082P01LogY ^ 2)))) = N3.frac (19202934678695935514406226203859763196584293166479103949341208563390534485067091089410931381706630028961675146531637897651009210455866801) (16806370592356336917916269071633367314336064095783705811447626371377685650375287038267315603028638833392369499229565166743094270084010048291414822630217312370688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G032082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G032082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G032082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G032082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((564972005689 : Int) * 1099511627776 - (1129944011377 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G032082P01LogUp - q11EdgeS001G032082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1129944011377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1129944011377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1129944011377 : Int) = (1 : Int) * 1099511627776 * (1129944011377 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G032082P01LogUp - q11EdgeS001G032082P01LogDown) / q11EdgeS001G032082P01LogDown) = N3.frac (1) (1129944011377) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2604041602731244193386412733382310227218460515719690870158233704551781925484041856143166903905314990529802624172899892766276053132799851345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16806370592356336917916269071633367314336064095783705811447626371377685650375287038267315603028638833392369499229565166743094270084010048291414822630217312370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6470452678057189713397763592578846416019384676876726737407336152980408975394485509732916507166025950856062257203382589196091293982343868592194706712633665262714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((71095485438195796999178310252740474590839680293414494287713878617509227018069019032168294961502412153707529566764327027337433398967856536 : Int) * 16806370592356336917916269071633367314336064095783705811447626371377685650375287038267315603028638833392369499229565166743094270084010048291414822630217312370688 - (19202934678695935514406226203859763196584293166479103949341208563390534485067091089410931381706630028961675146531637897651009210455866801 : Int) * 2604041602731244193386412733382310227218460515719690870158233704551781925484041856143166903905314990529802624172899892766276053132799851345) * (6470452678057189713397763592578846416019384676876726737407336152980408975394485509732916507166025950856062257203382589196091293982343868592194706712633665262714880 : Int) = (176656153906626850367633399306881647788564074565818534697383720657046551569680623050934805814004255843395994032219514020677032752820684841020508904206076586801359 : Int) * 2604041602731244193386412733382310227218460515719690870158233704551781925484041856143166903905314990529802624172899892766276053132799851345 * 16806370592356336917916269071633367314336064095783705811447626371377685650375287038267315603028638833392369499229565166743094270084010048291414822630217312370688 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogP6) / ((1 : Rat) - (q11EdgeS001G032082P01LogY ^ 2))))) = N3.frac (176656153906626850367633399306881647788564074565818534697383720657046551569680623050934805814004255843395994032219514020677032752820684841020508904206076586801359) (6470452678057189713397763592578846416019384676876726737407336152980408975394485509732916507166025950856062257203382589196091293982343868592194706712633665262714880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G032082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6470452678057189713397763592578846416019384676876726737407336152980408975394485509732916507166025950856062257203382589196091293982343868592194706712633665262714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (617070453458518000926758155115017549135149448096916841259702315614739320315788794492046023098566622815710283012712725562676553152307879313678236647857061888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((176656153906626850367633399306881647788564074565818534697383720657046551569680623050934805814004255843395994032219514020677032752820684841020508904206076586801359 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6470452678057189713397763592578846416019384676876726737407336152980408975394485509732916507166025950856062257203382589196091293982343868592194706712633665262714880) * (617070453458518000926758155115017549135149448096916841259702315614739320315788794492046023098566622815710283012712725562676553152307879313678236647857061888000000000000000000000 : Int) = (872288533724823375822691751984809385309906965786384481692671727032213230680954528925737411767483464469776808804210377085241539922572880863457495318344380757261406386287706007967 : Int) * 6470452678057189713397763592578846416019384676876726737407336152980408975394485509732916507166025950856062257203382589196091293982343868592194706712633665262714880 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogP6) / ((1 : Rat) - (q11EdgeS001G032082P01LogY ^ 2))))) + ((q11EdgeS001G032082P01LogK : Rat) * L2.lo)) = N3.frac (872288533724823375822691751984809385309906965786384481692671727032213230680954528925737411767483464469776808804210377085241539922572880863457495318344380757261406386287706007967) (617070453458518000926758155115017549135149448096916841259702315614739320315788794492046023098566622815710283012712725562676553152307879313678236647857061888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2604041602731244193386412733382310227218460515719690870158233704551781925484041856143166903905314990529802624172899892766276053132799851345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16806370592356336917916269071633367314336064095783705811447626371377685650375287038267315603028638833392369499229565166743094270084010048291414822630217312370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6470452678057189713397763592578846416019384676876726737407336152980408975394485509732916507166025950856062257203382589196091293982343868592194706712633665262714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((71095485438195796999178310252740474590839680293414494287713878617509227018069019032168294961502412153707529566764327027337433398967856536 : Int) * 16806370592356336917916269071633367314336064095783705811447626371377685650375287038267315603028638833392369499229565166743094270084010048291414822630217312370688 + (19202934678695935514406226203859763196584293166479103949341208563390534485067091089410931381706630028961675146531637897651009210455866801 : Int) * 2604041602731244193386412733382310227218460515719690870158233704551781925484041856143166903905314990529802624172899892766276053132799851345) * (6470452678057189713397763592578846416019384676876726737407336152980408975394485509732916507166025950856062257203382589196091293982343868592194706712633665262714880 : Int) = (176656153906626850367648185566584243658910167359995506715045090562784740479721615781528616525557757503534840449383428125799333242683514202201700181298127604238129 : Int) * 2604041602731244193386412733382310227218460515719690870158233704551781925484041856143166903905314990529802624172899892766276053132799851345 * 16806370592356336917916269071633367314336064095783705811447626371377685650375287038267315603028638833392369499229565166743094270084010048291414822630217312370688 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogP6) / ((1 : Rat) - (q11EdgeS001G032082P01LogY ^ 2))))) = N3.frac (176656153906626850367648185566584243658910167359995506715045090562784740479721615781528616525557757503534840449383428125799333242683514202201700181298127604238129) (6470452678057189713397763592578846416019384676876726737407336152980408975394485509732916507166025950856062257203382589196091293982343868592194706712633665262714880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6470452678057189713397763592578846416019384676876726737407336152980408975394485509732916507166025950856062257203382589196091293982343868592194706712633665262714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1129944011377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6470452678057189713397763592578846416019384676876726737407336152980408975394485509732916507166025950856062257203382589196091293982343868592194706712633665262714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((176656153906626850367648185566584243658910167359995506715045090562784740479721615781528616525557757503534840449383428125799333242683514202201700181298127604238129 : Int) * 1129944011377 + (1 : Int) * 6470452678057189713397763592578846416019384676876726737407336152980408975394485509732916507166025950856062257203382589196091293982343868592194706712633665262714880) * (6470452678057189713397763592578846416019384676876726737407336152980408975394485509732916507166025950856062257203382589196091293982343868592194706712633665262714880 : Int) = (176656153912353198410479094027632329255395282184100270599836574052351151286083128592269285321477137239160006562614302741688016296207002263597327038995631150155569 : Int) * 6470452678057189713397763592578846416019384676876726737407336152980408975394485509732916507166025950856062257203382589196091293982343868592194706712633665262714880 * 1129944011377 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogP6) / ((1 : Rat) - (q11EdgeS001G032082P01LogY ^ 2))))) + ((q11EdgeS001G032082P01LogUp - q11EdgeS001G032082P01LogDown) / q11EdgeS001G032082P01LogDown)) = N3.frac (176656153912353198410479094027632329255395282184100270599836574052351151286083128592269285321477137239160006562614302741688016296207002263597327038995631150155569) (6470452678057189713397763592578846416019384676876726737407336152980408975394485509732916507166025950856062257203382589196091293982343868592194706712633665262714880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G032082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6470452678057189713397763592578846416019384676876726737407336152980408975394485509732916507166025950856062257203382589196091293982343868592194706712633665262714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (617070453458518000926758155115017549135149448096916841259702315614739320315788794492046023098566622815710283012712725562676553152307879313678236647857061888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((176656153912353198410479094027632329255395282184100270599836574052351151286083128592269285321477137239160006562614302741688016296207002263597327038995631150155569 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6470452678057189713397763592578846416019384676876726737407336152980408975394485509732916507166025950856062257203382589196091293982343868592194706712633665262714880) * (617070453458518000926758155115017549135149448096916841259702315614739320315788794492046023098566622815710283012712725562676553152307879313678236647857061888000000000000000000000 : Int) = (872288533725369482929452406441602699375232391392486416958641158217845750707277578265727579142882276994117423651844391274267715236311997780206400569156362177829739002466720912993 : Int) * 6470452678057189713397763592578846416019384676876726737407336152980408975394485509732916507166025950856062257203382589196091293982343868592194706712633665262714880 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogP6) / ((1 : Rat) - (q11EdgeS001G032082P01LogY ^ 2))))) + ((q11EdgeS001G032082P01LogUp - q11EdgeS001G032082P01LogDown) / q11EdgeS001G032082P01LogDown)) + ((q11EdgeS001G032082P01LogK : Rat) * L2.hi)) = N3.frac (872288533725369482929452406441602699375232391392486416958641158217845750707277578265727579142882276994117423651844391274267715236311997780206400569156362177829739002466720912993) (617070453458518000926758155115017549135149448096916841259702315614739320315788794492046023098566622815710283012712725562676553152307879313678236647857061888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (617070453458518000926758155115017549135149448096916841259702315614739320315788794492046023098566622815710283012712725562676553152307879313678236647857061888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1554265611374 : Int) * 617070453458518000926758155115017549135149448096916841259702315614739320315788794492046023098566622815710283012712725562676553152307879313678236647857061888000000000000000000000 ≤ (872288533724823375822691751984809385309906965786384481692671727032213230680954528925737411767483464469776808804210377085241539922572880863457495318344380757261406386287706007967 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 585928950491148827023969771895648271695606278747434471415594517683409604338462362167943372597759444919568780441344825314184263622359068660920757443545753618237478676730994491392 rfl
  have hInt114 : (872288533724823375822691751984809385309906965786384481692671727032213230680954528925737411767483464469776808804210377085241539922572880863457495318344380757261406386287706007967 : Int) * 1099511627776 < ((1554265611374 : Int)+1) * 617070453458518000926758155115017549135149448096916841259702315614739320315788794492046023098566622815710283012712725562676553152307879313678236647857061888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31141502967369173902788383219369277439543169349482369844107797931329715977326432324102650500807177896141502571367900248492289529948810652757479204311308269762521323269005508607 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogP6) / ((1 : Rat) - (q11EdgeS001G032082P01LogY ^ 2))))) + ((q11EdgeS001G032082P01LogK : Rat) * L2.lo))) = N3.frac (1554265611374) 1099511627776 := root129_rdn_cert (1554265611374 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (617070453458518000926758155115017549135149448096916841259702315614739320315788794492046023098566622815710283012712725562676553152307879313678236647857061888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1554265611376 : Int)-1) * 617070453458518000926758155115017549135149448096916841259702315614739320315788794492046023098566622815710283012712725562676553152307879313678236647857061888000000000000000000000 < (872288533725369482929452406441602699375232391392486416958641158217845750707277578265727579142882276994117423651844391274267715236311997780206400569156362177829739002466720912993 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 569309610927079822317097425940185429885587073120346411727521920372044631863224950435335365314397874294607660709882675232351648609418279533517758248644933583418790314034298093567 rfl
  have hInt118 : (872288533725369482929452406441602699375232391392486416958641158217845750707277578265727579142882276994117423651844391274267715236311997780206400569156362177829739002466720912993 : Int) * 1099511627776 ≤ (1554265611376 : Int) * 617070453458518000926758155115017549135149448096916841259702315614739320315788794492046023098566622815710283012712725562676553152307879313678236647857061888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47760842531438178609660729174832119249562374976570429532180395242694688452563844056710657784168748521102622302830050330324904542889599780160478399212128304581209685965701906432 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogP6) / ((1 : Rat) - (q11EdgeS001G032082P01LogY ^ 2))))) + ((q11EdgeS001G032082P01LogUp - q11EdgeS001G032082P01LogDown) / q11EdgeS001G032082P01LogDown)) + ((q11EdgeS001G032082P01LogK : Rat) * L2.hi))) = N3.frac (1554265611376) 1099511627776 := root129_rup_cert (1554265611376 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G032082P01LogPositive.lo = N3.frac (777132805687) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G032082P01LogPositive.hi = N3.frac (97141600711) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1554265611374 : Int) * 549755813888 = (777132805687 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogP6) / ((1 : Rat) - (q11EdgeS001G032082P01LogY ^ 2))))) + ((q11EdgeS001G032082P01LogK : Rat) * L2.lo))) = q11EdgeS001G032082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1554265611376 : Int) * 68719476736 = (97141600711 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G032082P01LogY * q11EdgeS001G032082P01LogP6) / ((1 : Rat) - (q11EdgeS001G032082P01LogY ^ 2))))) + ((q11EdgeS001G032082P01LogUp - q11EdgeS001G032082P01LogDown) / q11EdgeS001G032082P01LogDown)) + ((q11EdgeS001G032082P01LogK : Rat) * L2.hi))) = q11EdgeS001G032082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G032082P01LogValue : QI := ⟨((777132805687 : Rat) / 549755813888), ((97141600711 : Rat) / 68719476736)⟩
theorem q11EdgeS001G032082P01LogValue_exact : logI q11EdgeS001G032082P01LogArgument = q11EdgeS001G032082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G032082P01LogArgument q11EdgeS001G032082P01LogK q11EdgeS001G032082P01LogPositive q11EdgeS001G032082P01LogValue q11EdgeS001G032082P01LogK_exact q11EdgeS001G032082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P01LogArgument = N3.frac (25851412080162570738134694775159160825814929) (6288791278676932540869458699515336506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6288791278676932540869458699515336506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6288791278676932540869458699515336506249999 rfl
  have hInt7 : (0 : Int) * 6288791278676932540869458699515336506250000 < (25851412080162570738134694775159160825814929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25851412080162570738134694775159160825814928 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G032082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082P01LogPositive.lo = N3.frac (777132805687) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G032082P01LogPositive.hi = N3.frac (97141600711) (68719476736) := rfl
  have hBridge11 : q11EdgeS001G032082P01LogValue.lo = N3.frac (777132805687) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G032082P01LogValue.hi = N3.frac (97141600711) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (777132805687 : Int) * 549755813888 = (777132805687 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G032082P01LogPositive.lo = q11EdgeS001G032082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97141600711 : Int) * 68719476736 = (97141600711 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS001G032082P01LogPositive.hi = q11EdgeS001G032082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G032082P01AtanMagnitude : Rat := ((724918809565240371761 : Rat) / 45525354575000000000)
def q11EdgeS001G032082P01AtanReduced : Rat := ((45525354575000000000 : Rat) / 724918809565240371761)
def q11EdgeS001G032082P01AtanRatio : Rat := ((45525354575000000000 : Rat) / 724918809565240371761)
def q11EdgeS001G032082P01AtanDown : Rat := ((69050017813 : Rat) / 1099511627776)
def q11EdgeS001G032082P01AtanUp : Rat := ((34525008907 : Rat) / 549755813888)
def q11EdgeS001G032082P01AtanIndex : Nat := 0
theorem q11EdgeS001G032082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G032082P01AtanArgument = q11EdgeS001G032082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G032082P01AtanArgument = N3.frac (724918809565240371761) (45525354575000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (45525354575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45525354574999999999 rfl
  have hInt5 : (0 : Int) * 45525354575000000000 ≤ (724918809565240371761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 724918809565240371761 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G032082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G032082P01AtanMagnitude = N3.frac (724918809565240371761) (45525354575000000000) := rfl
  have hInt8 : (45525354575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45525354575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (724918809565240371761 : Int) * 45525354575000000000 = (724918809565240371761 : Int) * 45525354575000000000 := rfl
  have hBridge11 : q11EdgeS001G032082P01AtanArgument = q11EdgeS001G032082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G032082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G032082P01AtanMagnitude = q11EdgeS001G032082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G032082P01AtanMagnitude = N3.frac (724918809565240371761) (45525354575000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (45525354575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45525354574999999999 rfl
  have hInt5 : (1 : Int) * 45525354575000000000 < (724918809565240371761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 679393454990240371760 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G032082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (45525354575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (724918809565240371761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (724918809565240371761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 45525354575000000000 * (724918809565240371761 : Int) = (45525354575000000000 : Int) * 1 * (724918809565240371761 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G032082P01AtanMagnitude) = N3.frac (45525354575000000000) (724918809565240371761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G032082P01AtanReduced = N3.frac (45525354575000000000) (724918809565240371761) := rfl
  have hInt14 : (724918809565240371761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (724918809565240371761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (45525354575000000000 : Int) * 724918809565240371761 = (45525354575000000000 : Int) * 724918809565240371761 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G032082P01AtanMagnitude) = q11EdgeS001G032082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G032082P01AtanIndex_exact : atIdx q11EdgeS001G032082P01AtanReduced = q11EdgeS001G032082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G032082P01AtanReduced = N3.frac (45525354575000000000) (724918809565240371761) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (724918809565240371761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 724918809565240371760 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (45525354575000000000 : Int) * 8 < (1 : Int) * 724918809565240371761 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360715972965240371760 rfl
  have hBridge13 : q11EdgeS001G032082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G032082P01AtanIndex]
theorem q11EdgeS001G032082P01AtanRatio_exact : (q11EdgeS001G032082P01AtanReduced - (q11EdgeS001G032082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G032082P01AtanReduced * ((q11EdgeS001G032082P01AtanIndex : Rat) / 4)) = q11EdgeS001G032082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G032082P01AtanReduced = N3.frac (45525354575000000000) (724918809565240371761) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G032082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G032082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G032082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G032082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (724918809565240371761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (724918809565240371761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((45525354575000000000 : Int) * 1 - (0 : Int) * 724918809565240371761) * (724918809565240371761 : Int) = (45525354575000000000 : Int) * 724918809565240371761 * 1 := rfl
  have hBridge16 : (q11EdgeS001G032082P01AtanReduced - ((q11EdgeS001G032082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (45525354575000000000) (724918809565240371761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (724918809565240371761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45525354575000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 724918809565240371761 * 1 := rfl
  have hBridge22 : (q11EdgeS001G032082P01AtanReduced * ((q11EdgeS001G032082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G032082P01AtanReduced * ((q11EdgeS001G032082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (724918809565240371761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (724918809565240371761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (45525354575000000000 : Int) * 1 * (724918809565240371761 : Int) = (45525354575000000000 : Int) * 724918809565240371761 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082P01AtanReduced - ((q11EdgeS001G032082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082P01AtanReduced * ((q11EdgeS001G032082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (45525354575000000000) (724918809565240371761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G032082P01AtanRatio = N3.frac (45525354575000000000) (724918809565240371761) := rfl
  have hInt35 : (724918809565240371761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (724918809565240371761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (45525354575000000000 : Int) * 724918809565240371761 = (45525354575000000000 : Int) * 724918809565240371761 := rfl
  have hBridge38 : ((q11EdgeS001G032082P01AtanReduced - ((q11EdgeS001G032082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082P01AtanReduced * ((q11EdgeS001G032082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G032082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G032082P01AtanDown_exact : rdn q11EdgeS001G032082P01AtanRatio = q11EdgeS001G032082P01AtanDown := by
  have hBridge1 : q11EdgeS001G032082P01AtanRatio = N3.frac (45525354575000000000) (724918809565240371761) := rfl
  have hInt2 : 0 < (724918809565240371761 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (69050017813 : Int) * 724918809565240371761 ≤ (45525354575000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 379216219476207821307 rfl
  have hInt4 : (45525354575000000000 : Int) * 1099511627776 < ((69050017813 : Int)+1) * 724918809565240371761 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345702590089032550453 rfl
  have hBridge5 : (rdn q11EdgeS001G032082P01AtanRatio) = N3.frac (69050017813) 1099511627776 := root129_rdn_cert (69050017813 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082P01AtanDown = N3.frac (69050017813) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (69050017813 : Int) * 1099511627776 = (69050017813 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G032082P01AtanRatio) = q11EdgeS001G032082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G032082P01AtanUp_exact : rup q11EdgeS001G032082P01AtanRatio = q11EdgeS001G032082P01AtanUp := by
  have hBridge1 : q11EdgeS001G032082P01AtanRatio = N3.frac (45525354575000000000) (724918809565240371761) := rfl
  have hInt2 : 0 < (724918809565240371761 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((69050017814 : Int)-1) * 724918809565240371761 < (45525354575000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 379216219476207821306 rfl
  have hInt4 : (45525354575000000000 : Int) * 1099511627776 ≤ (69050017814 : Int) * 724918809565240371761 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 345702590089032550454 rfl
  have hBridge5 : (rup q11EdgeS001G032082P01AtanRatio) = N3.frac (69050017814) 1099511627776 := root129_rup_cert (69050017814 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082P01AtanUp = N3.frac (34525008907) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (69050017814 : Int) * 549755813888 = (34525008907 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G032082P01AtanRatio) = q11EdgeS001G032082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G032082P01AtanH0 : Rat := ((1276537264653540562896881436454685877587829790667082000560132985193332941498166582728018845091339222488093721936134092744859 : Rat) / (495 * 2 ^ 400))
def q11EdgeS001G032082P01AtanH1 : Rat := ((351606211439198253340665033787449912702427598945921309145958200584959686011203883698001575831910669 : Rat) / (495 * 2 ^ 320))
def q11EdgeS001G032082P01AtanH2 : Rat := ((174426607647012168137250356604055969708154721620449151186731763783751246859 : Rat) / (495 * 2 ^ 240))
def q11EdgeS001G032082P01AtanH3 : Rat := ((144246262926883047815897428028895444997640750683279 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G032082P01AtanH4 : Rat := ((13255272871121140366041215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G032082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082P01AtanP1 : Rat := ((4767904959975617302969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G032082P01AtanP2 : Rat := ((22732917707360092835776030168394505536214961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G032082P01AtanP3 : Rat := ((108388391091639725292667783426563037601498893037931978407447519209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G032082P01AtanP4 : Rat := ((516785547489606059454283185452900516363828865966604939571056157155991149905094400231521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G032082P01AtanP5 : Rat := ((2463984375119407653883693165996268658251485154822668188735342888937360571971981465317440903079860167200685849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G032082P01AtanP6 : Rat := ((11748043323434245760706369537998884076191948787074740736769622240488195207710787465151896762011761971522536109594211713568423985681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G032082P01AtanH6_exact : hsum (-q11EdgeS001G032082P01AtanDown ^ 2) 6 0 = q11EdgeS001G032082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G032082P01AtanDown = N3.frac (69050017813) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69050017813 : Int) * (69050017813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4767904959975617302969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanDown) = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P01AtanDown ^ 2) = (q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanDown) := pow_two q11EdgeS001G032082P01AtanDown
  have hBridge8 : (q11EdgeS001G032082P01AtanDown ^ 2) = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P01AtanDown ^ 2)) = N3.frac (-4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G032082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G032082P01AtanH5_exact : hsum (-q11EdgeS001G032082P01AtanDown ^ 2) 5 1 = q11EdgeS001G032082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G032082P01AtanDown = N3.frac (69050017813) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69050017813 : Int) * (69050017813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4767904959975617302969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanDown) = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P01AtanDown ^ 2) = (q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanDown) := pow_two q11EdgeS001G032082P01AtanDown
  have hBridge8 : (q11EdgeS001G032082P01AtanDown ^ 2) = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P01AtanDown ^ 2)) = N3.frac (-4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4767904959975617302969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P01AtanDown ^ 2)) * q11EdgeS001G032082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082P01AtanDown ^ 2)) * q11EdgeS001G032082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082P01AtanDown ^ 2)) * q11EdgeS001G032082P01AtanH6)) = q11EdgeS001G032082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P01AtanDown ^ 2) 5 0 q11EdgeS001G032082P01AtanH6 q11EdgeS001G032082P01AtanH5 q11EdgeS001G032082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bfb0670dabf7ce55 : q11EdgeS001G032082P01AtanH4 = N3.frac (13255272871121140366041215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G032082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P01AtanH4_exact : hsum (-q11EdgeS001G032082P01AtanDown ^ 2) 4 2 = q11EdgeS001G032082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G032082P01AtanDown = N3.frac (69050017813) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69050017813 : Int) * (69050017813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4767904959975617302969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanDown) = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P01AtanDown ^ 2) = (q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanDown) := pow_two q11EdgeS001G032082P01AtanDown
  have hBridge8 : (q11EdgeS001G032082P01AtanDown ^ 2) = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P01AtanDown ^ 2)) = N3.frac (-4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P01AtanH4 = N3.frac (13255272871121140366041215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bfb0670dabf7ce55
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4767904959975617302969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4767904959975617302969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P01AtanDown ^ 2)) * q11EdgeS001G032082P01AtanH5) = N3.frac (-4767904959975617302969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4767904959975617302969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13255272871121140366041215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082P01AtanDown ^ 2)) * q11EdgeS001G032082P01AtanH5)) = N3.frac (13255272871121140366041215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13255272871121140366041215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13255272871121140366041215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082P01AtanDown ^ 2)) * q11EdgeS001G032082P01AtanH5)) = q11EdgeS001G032082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P01AtanDown ^ 2) 4 1 q11EdgeS001G032082P01AtanH5 q11EdgeS001G032082P01AtanH4 q11EdgeS001G032082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d6a410698b81414a : q11EdgeS001G032082P01AtanH3 = N3.frac (144246262926883047815897428028895444997640750683279) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G032082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P01AtanH3_exact : hsum (-q11EdgeS001G032082P01AtanDown ^ 2) 3 3 = q11EdgeS001G032082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G032082P01AtanDown = N3.frac (69050017813) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69050017813 : Int) * (69050017813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4767904959975617302969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanDown) = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P01AtanDown ^ 2) = (q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanDown) := pow_two q11EdgeS001G032082P01AtanDown
  have hBridge8 : (q11EdgeS001G032082P01AtanDown ^ 2) = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P01AtanDown ^ 2)) = N3.frac (-4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P01AtanH3 = N3.frac (144246262926883047815897428028895444997640750683279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d6a410698b81414a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P01AtanH4 = N3.frac (13255272871121140366041215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bfb0670dabf7ce55
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4767904959975617302969 : Int) * (13255272871121140366041215 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-63199881268048726609624344288081992613795867335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P01AtanDown ^ 2)) * q11EdgeS001G032082P01AtanH4) = N3.frac (-63199881268048726609624344288081992613795867335) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-63199881268048726609624344288081992613795867335 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144246262926883047815897428028895444997640750683279 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082P01AtanDown ^ 2)) * q11EdgeS001G032082P01AtanH4)) = N3.frac (144246262926883047815897428028895444997640750683279) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144246262926883047815897428028895444997640750683279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144246262926883047815897428028895444997640750683279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082P01AtanDown ^ 2)) * q11EdgeS001G032082P01AtanH4)) = q11EdgeS001G032082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P01AtanDown ^ 2) 3 2 q11EdgeS001G032082P01AtanH4 q11EdgeS001G032082P01AtanH3 q11EdgeS001G032082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8e76e8f07d54f3d2 : q11EdgeS001G032082P01AtanH2 = N3.frac (174426607647012168137250356604055969708154721620449151186731763783751246859) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G032082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P01AtanH2_exact : hsum (-q11EdgeS001G032082P01AtanDown ^ 2) 2 4 = q11EdgeS001G032082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G032082P01AtanDown = N3.frac (69050017813) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69050017813 : Int) * (69050017813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4767904959975617302969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanDown) = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P01AtanDown ^ 2) = (q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanDown) := pow_two q11EdgeS001G032082P01AtanDown
  have hBridge8 : (q11EdgeS001G032082P01AtanDown ^ 2) = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P01AtanDown ^ 2)) = N3.frac (-4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P01AtanH2 = N3.frac (174426607647012168137250356604055969708154721620449151186731763783751246859) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8e76e8f07d54f3d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P01AtanH3 = N3.frac (144246262926883047815897428028895444997640750683279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d6a410698b81414a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4767904959975617302969 : Int) * (144246262926883047815897428028895444997640750683279 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-98250353209576098299219193898592671753236834047425133461450028843622193 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P01AtanDown ^ 2)) * q11EdgeS001G032082P01AtanH3) = N3.frac (-98250353209576098299219193898592671753236834047425133461450028843622193) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-98250353209576098299219193898592671753236834047425133461450028843622193 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174426607647012168137250356604055969708154721620449151186731763783751246859 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082P01AtanDown ^ 2)) * q11EdgeS001G032082P01AtanH3)) = N3.frac (174426607647012168137250356604055969708154721620449151186731763783751246859) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174426607647012168137250356604055969708154721620449151186731763783751246859 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174426607647012168137250356604055969708154721620449151186731763783751246859 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082P01AtanDown ^ 2)) * q11EdgeS001G032082P01AtanH3)) = q11EdgeS001G032082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P01AtanDown ^ 2) 2 3 q11EdgeS001G032082P01AtanH3 q11EdgeS001G032082P01AtanH2 q11EdgeS001G032082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a4199cb7f4233f7d : q11EdgeS001G032082P01AtanH1 = N3.frac (351606211439198253340665033787449912702427598945921309145958200584959686011203883698001575831910669) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G032082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P01AtanH1_exact : hsum (-q11EdgeS001G032082P01AtanDown ^ 2) 1 5 = q11EdgeS001G032082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G032082P01AtanDown = N3.frac (69050017813) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69050017813 : Int) * (69050017813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4767904959975617302969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanDown) = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P01AtanDown ^ 2) = (q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanDown) := pow_two q11EdgeS001G032082P01AtanDown
  have hBridge8 : (q11EdgeS001G032082P01AtanDown ^ 2) = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P01AtanDown ^ 2)) = N3.frac (-4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P01AtanH1 = N3.frac (351606211439198253340665033787449912702427598945921309145958200584959686011203883698001575831910669) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a4199cb7f4233f7d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P01AtanH2 = N3.frac (174426607647012168137250356604055969708154721620449151186731763783751246859) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8e76e8f07d54f3d2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4767904959975617302969 : Int) * (174426607647012168137250356604055969708154721620449151186731763783751246859 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-831649487751910254513547730526186207018647242926397895303664705706568742601807055787168512624371 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P01AtanDown ^ 2)) * q11EdgeS001G032082P01AtanH2) = N3.frac (-831649487751910254513547730526186207018647242926397895303664705706568742601807055787168512624371) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-831649487751910254513547730526186207018647242926397895303664705706568742601807055787168512624371 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351606211439198253340665033787449912702427598945921309145958200584959686011203883698001575831910669 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082P01AtanDown ^ 2)) * q11EdgeS001G032082P01AtanH2)) = N3.frac (351606211439198253340665033787449912702427598945921309145958200584959686011203883698001575831910669) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351606211439198253340665033787449912702427598945921309145958200584959686011203883698001575831910669 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351606211439198253340665033787449912702427598945921309145958200584959686011203883698001575831910669 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082P01AtanDown ^ 2)) * q11EdgeS001G032082P01AtanH2)) = q11EdgeS001G032082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P01AtanDown ^ 2) 1 4 q11EdgeS001G032082P01AtanH2 q11EdgeS001G032082P01AtanH1 q11EdgeS001G032082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a3981ae3f625a851 : q11EdgeS001G032082P01AtanH0 = N3.frac (1276537264653540562896881436454685877587829790667082000560132985193332941498166582728018845091339222488093721936134092744859) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G032082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P01AtanH0_exact : hsum (-q11EdgeS001G032082P01AtanDown ^ 2) 0 6 = q11EdgeS001G032082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G032082P01AtanDown = N3.frac (69050017813) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69050017813 : Int) * (69050017813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4767904959975617302969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanDown) = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P01AtanDown ^ 2) = (q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanDown) := pow_two q11EdgeS001G032082P01AtanDown
  have hBridge8 : (q11EdgeS001G032082P01AtanDown ^ 2) = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P01AtanDown ^ 2)) = N3.frac (-4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P01AtanH0 = N3.frac (1276537264653540562896881436454685877587829790667082000560132985193332941498166582728018845091339222488093721936134092744859) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a3981ae3f625a851
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P01AtanH1 = N3.frac (351606211439198253340665033787449912702427598945921309145958200584959686011203883698001575831910669) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a4199cb7f4233f7d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4767904959975617302969 : Int) * (351606211439198253340665033787449912702427598945921309145958200584959686011203883698001575831910669 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1676424999479188982798553686805000205374576783383638291043396294287631400169808613655604782329004072678348190375916476261 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P01AtanDown ^ 2)) * q11EdgeS001G032082P01AtanH1) = N3.frac (-1676424999479188982798553686805000205374576783383638291043396294287631400169808613655604782329004072678348190375916476261) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1676424999479188982798553686805000205374576783383638291043396294287631400169808613655604782329004072678348190375916476261 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1276537264653540562896881436454685877587829790667082000560132985193332941498166582728018845091339222488093721936134092744859 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082P01AtanDown ^ 2)) * q11EdgeS001G032082P01AtanH1)) = N3.frac (1276537264653540562896881436454685877587829790667082000560132985193332941498166582728018845091339222488093721936134092744859) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1276537264653540562896881436454685877587829790667082000560132985193332941498166582728018845091339222488093721936134092744859 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1276537264653540562896881436454685877587829790667082000560132985193332941498166582728018845091339222488093721936134092744859 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082P01AtanDown ^ 2)) * q11EdgeS001G032082P01AtanH1)) = q11EdgeS001G032082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P01AtanDown ^ 2) 0 5 q11EdgeS001G032082P01AtanH1 q11EdgeS001G032082P01AtanH0 q11EdgeS001G032082P01AtanH1_exact hBridge33
theorem q11EdgeS001G032082P01AtanP0_exact : (q11EdgeS001G032082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G032082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G032082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fe5b3e5eb11e04d6 : q11EdgeS001G032082P01AtanP1 = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G032082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P01AtanP1_exact : (q11EdgeS001G032082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G032082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G032082P01AtanP1 = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fe5b3e5eb11e04d6
  have hBridge2 : q11EdgeS001G032082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082P01AtanDown = N3.frac (69050017813) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69050017813 : Int) * (69050017813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4767904959975617302969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanDown) = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P01AtanDown ^ 2) = (q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanDown) := pow_two q11EdgeS001G032082P01AtanDown
  have hBridge10 : (q11EdgeS001G032082P01AtanDown ^ 2) = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4767904959975617302969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4767904959975617302969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P01AtanP0 * (q11EdgeS001G032082P01AtanDown ^ 2)) = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4767904959975617302969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4767904959975617302969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P01AtanP0 * (q11EdgeS001G032082P01AtanDown ^ 2)) = q11EdgeS001G032082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P01AtanDown ^ 2) 0 q11EdgeS001G032082P01AtanP0 q11EdgeS001G032082P01AtanP1 q11EdgeS001G032082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_345d4ba8330b6a3c : q11EdgeS001G032082P01AtanP2 = N3.frac (22732917707360092835776030168394505536214961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G032082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P01AtanP2_exact : (q11EdgeS001G032082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G032082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G032082P01AtanP2 = N3.frac (22732917707360092835776030168394505536214961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_345d4ba8330b6a3c
  have hBridge2 : q11EdgeS001G032082P01AtanP1 = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fe5b3e5eb11e04d6
  have hBridge3 : q11EdgeS001G032082P01AtanDown = N3.frac (69050017813) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69050017813 : Int) * (69050017813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4767904959975617302969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanDown) = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P01AtanDown ^ 2) = (q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanDown) := pow_two q11EdgeS001G032082P01AtanDown
  have hBridge10 : (q11EdgeS001G032082P01AtanDown ^ 2) = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4767904959975617302969 : Int) * (4767904959975617302969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (22732917707360092835776030168394505536214961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P01AtanP1 * (q11EdgeS001G032082P01AtanDown ^ 2)) = N3.frac (22732917707360092835776030168394505536214961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22732917707360092835776030168394505536214961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (22732917707360092835776030168394505536214961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P01AtanP1 * (q11EdgeS001G032082P01AtanDown ^ 2)) = q11EdgeS001G032082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P01AtanDown ^ 2) 1 q11EdgeS001G032082P01AtanP1 q11EdgeS001G032082P01AtanP2 q11EdgeS001G032082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4635f90cd67cd926 : q11EdgeS001G032082P01AtanP3 = N3.frac (108388391091639725292667783426563037601498893037931978407447519209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G032082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P01AtanP3_exact : (q11EdgeS001G032082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G032082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G032082P01AtanP3 = N3.frac (108388391091639725292667783426563037601498893037931978407447519209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4635f90cd67cd926
  have hBridge2 : q11EdgeS001G032082P01AtanP2 = N3.frac (22732917707360092835776030168394505536214961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_345d4ba8330b6a3c
  have hBridge3 : q11EdgeS001G032082P01AtanDown = N3.frac (69050017813) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69050017813 : Int) * (69050017813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4767904959975617302969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanDown) = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P01AtanDown ^ 2) = (q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanDown) := pow_two q11EdgeS001G032082P01AtanDown
  have hBridge10 : (q11EdgeS001G032082P01AtanDown ^ 2) = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22732917707360092835776030168394505536214961 : Int) * (4767904959975617302969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (108388391091639725292667783426563037601498893037931978407447519209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P01AtanP2 * (q11EdgeS001G032082P01AtanDown ^ 2)) = N3.frac (108388391091639725292667783426563037601498893037931978407447519209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108388391091639725292667783426563037601498893037931978407447519209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (108388391091639725292667783426563037601498893037931978407447519209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P01AtanP2 * (q11EdgeS001G032082P01AtanDown ^ 2)) = q11EdgeS001G032082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P01AtanDown ^ 2) 2 q11EdgeS001G032082P01AtanP2 q11EdgeS001G032082P01AtanP3 q11EdgeS001G032082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_28cbe1dd4cedf2da : q11EdgeS001G032082P01AtanP4 = N3.frac (516785547489606059454283185452900516363828865966604939571056157155991149905094400231521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G032082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P01AtanP4_exact : (q11EdgeS001G032082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G032082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G032082P01AtanP4 = N3.frac (516785547489606059454283185452900516363828865966604939571056157155991149905094400231521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_28cbe1dd4cedf2da
  have hBridge2 : q11EdgeS001G032082P01AtanP3 = N3.frac (108388391091639725292667783426563037601498893037931978407447519209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4635f90cd67cd926
  have hBridge3 : q11EdgeS001G032082P01AtanDown = N3.frac (69050017813) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69050017813 : Int) * (69050017813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4767904959975617302969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanDown) = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P01AtanDown ^ 2) = (q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanDown) := pow_two q11EdgeS001G032082P01AtanDown
  have hBridge10 : (q11EdgeS001G032082P01AtanDown ^ 2) = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108388391091639725292667783426563037601498893037931978407447519209 : Int) * (4767904959975617302969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (516785547489606059454283185452900516363828865966604939571056157155991149905094400231521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P01AtanP3 * (q11EdgeS001G032082P01AtanDown ^ 2)) = N3.frac (516785547489606059454283185452900516363828865966604939571056157155991149905094400231521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (516785547489606059454283185452900516363828865966604939571056157155991149905094400231521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (516785547489606059454283185452900516363828865966604939571056157155991149905094400231521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P01AtanP3 * (q11EdgeS001G032082P01AtanDown ^ 2)) = q11EdgeS001G032082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P01AtanDown ^ 2) 3 q11EdgeS001G032082P01AtanP3 q11EdgeS001G032082P01AtanP4 q11EdgeS001G032082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ccc24fb6a33f8edc : q11EdgeS001G032082P01AtanP5 = N3.frac (2463984375119407653883693165996268658251485154822668188735342888937360571971981465317440903079860167200685849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G032082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P01AtanP5_exact : (q11EdgeS001G032082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G032082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G032082P01AtanP5 = N3.frac (2463984375119407653883693165996268658251485154822668188735342888937360571971981465317440903079860167200685849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ccc24fb6a33f8edc
  have hBridge2 : q11EdgeS001G032082P01AtanP4 = N3.frac (516785547489606059454283185452900516363828865966604939571056157155991149905094400231521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_28cbe1dd4cedf2da
  have hBridge3 : q11EdgeS001G032082P01AtanDown = N3.frac (69050017813) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69050017813 : Int) * (69050017813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4767904959975617302969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanDown) = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P01AtanDown ^ 2) = (q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanDown) := pow_two q11EdgeS001G032082P01AtanDown
  have hBridge10 : (q11EdgeS001G032082P01AtanDown ^ 2) = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (516785547489606059454283185452900516363828865966604939571056157155991149905094400231521 : Int) * (4767904959975617302969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2463984375119407653883693165996268658251485154822668188735342888937360571971981465317440903079860167200685849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P01AtanP4 * (q11EdgeS001G032082P01AtanDown ^ 2)) = N3.frac (2463984375119407653883693165996268658251485154822668188735342888937360571971981465317440903079860167200685849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2463984375119407653883693165996268658251485154822668188735342888937360571971981465317440903079860167200685849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2463984375119407653883693165996268658251485154822668188735342888937360571971981465317440903079860167200685849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P01AtanP4 * (q11EdgeS001G032082P01AtanDown ^ 2)) = q11EdgeS001G032082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P01AtanDown ^ 2) 4 q11EdgeS001G032082P01AtanP4 q11EdgeS001G032082P01AtanP5 q11EdgeS001G032082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_78b151bbe6e9b512 : q11EdgeS001G032082P01AtanP6 = N3.frac (11748043323434245760706369537998884076191948787074740736769622240488195207710787465151896762011761971522536109594211713568423985681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G032082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P01AtanP6_exact : (q11EdgeS001G032082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G032082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G032082P01AtanP6 = N3.frac (11748043323434245760706369537998884076191948787074740736769622240488195207710787465151896762011761971522536109594211713568423985681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_78b151bbe6e9b512
  have hBridge2 : q11EdgeS001G032082P01AtanP5 = N3.frac (2463984375119407653883693165996268658251485154822668188735342888937360571971981465317440903079860167200685849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ccc24fb6a33f8edc
  have hBridge3 : q11EdgeS001G032082P01AtanDown = N3.frac (69050017813) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69050017813 : Int) * (69050017813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4767904959975617302969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanDown) = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P01AtanDown ^ 2) = (q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanDown) := pow_two q11EdgeS001G032082P01AtanDown
  have hBridge10 : (q11EdgeS001G032082P01AtanDown ^ 2) = N3.frac (4767904959975617302969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2463984375119407653883693165996268658251485154822668188735342888937360571971981465317440903079860167200685849 : Int) * (4767904959975617302969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11748043323434245760706369537998884076191948787074740736769622240488195207710787465151896762011761971522536109594211713568423985681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P01AtanP5 * (q11EdgeS001G032082P01AtanDown ^ 2)) = N3.frac (11748043323434245760706369537998884076191948787074740736769622240488195207710787465151896762011761971522536109594211713568423985681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11748043323434245760706369537998884076191948787074740736769622240488195207710787465151896762011761971522536109594211713568423985681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11748043323434245760706369537998884076191948787074740736769622240488195207710787465151896762011761971522536109594211713568423985681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P01AtanP5 * (q11EdgeS001G032082P01AtanDown ^ 2)) = q11EdgeS001G032082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P01AtanDown ^ 2) 5 q11EdgeS001G032082P01AtanP5 q11EdgeS001G032082P01AtanP6 q11EdgeS001G032082P01AtanP5_exact hBridge19
def q11EdgeS001G032082P01AtanSeries : QI := ⟨((1385288719093678652786985692368414125629549590974073248107612927596199344632928335797924409565005863998615357000500397450796268922113730960021434932628811841461 : Rat) / (6435 * 2 ^ 520)), ((1385288719113767907798843845897440913687875156921256053980013842099624135604285788098170020895078360557461213807607874408208447972324572040518360601986655420491 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G032082P01AtanShifted : QI := ⟨((1385288719093678652786985692368414125629549590974073248107612927596199344632928335797924409565005863998615357000500397450796268922113730960021434932628811841461 : Rat) / (6435 * 2 ^ 520)), ((1385288719113767907798843845897440913687875156921256053980013842099624135604285788098170020895078360557461213807607874408208447972324572040518360601986655420491 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G032082P01AtanPositive : QI := ⟨((635331228225777666729086327138747607988404528276078485341146456895646485196341859774371626052551330214426062170633569287941921676888516051298860614908967287223138623729562401 : Rat) / (122737884521484375 * 2 ^ 520)), ((635331228226160838862003647121016474944125370543160789709265180858325017162455730074662554650821408650273679034384954540143181928119161982240807133831835731405816554182544607 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS001G032082P01AtanValue : QI := ⟨((829074685021 : Rat) / 549755813888), ((414537342511 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_4ecda20e3e93d8d5 : q11EdgeS001G032082P01AtanSeries.lo = N3.frac (1385288719093678652786985692368414125629549590974073248107612927596199344632928335797924409565005863998615357000500397450796268922113730960021434932628811841461) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fab13b883d16235f : q11EdgeS001G032082P01AtanSeries.hi = N3.frac (1385288719113767907798843845897440913687875156921256053980013842099624135604285788098170020895078360557461213807607874408208447972324572040518360601986655420491) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P01AtanSeries_exact : atser q11EdgeS001G032082P01AtanRatio = q11EdgeS001G032082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G032082P01AtanRatio q11EdgeS001G032082P01AtanDown q11EdgeS001G032082P01AtanUp q11EdgeS001G032082P01AtanH0 q11EdgeS001G032082P01AtanP6 q11EdgeS001G032082P01AtanSeries
    q11EdgeS001G032082P01AtanDown_exact q11EdgeS001G032082P01AtanUp_exact q11EdgeS001G032082P01AtanH0_exact q11EdgeS001G032082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P01AtanDown = N3.frac (69050017813) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G032082P01AtanUp = N3.frac (34525008907) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G032082P01AtanH0 = N3.frac (1276537264653540562896881436454685877587829790667082000560132985193332941498166582728018845091339222488093721936134092744859) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a3981ae3f625a851
  have hBridge7 : q11EdgeS001G032082P01AtanP6 = N3.frac (11748043323434245760706369537998884076191948787074740736769622240488195207710787465151896762011761971522536109594211713568423985681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_78b151bbe6e9b512
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (69050017813 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69050017813 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G032082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (69050017813 : Int) * (1276537264653540562896881436454685877587829790667082000560132985193332941498166582728018845091339222488093721936134092744859 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (88144920863285271141547710069345087414759184517574073291408858605248504859288089444211039387756660924828441680103527952389108014173367 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanH0) = N3.frac (88144920863285271141547710069345087414759184517574073291408858605248504859288089444211039387756660924828441680103527952389108014173367) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (69050017813 : Int) * (11748043323434245760706369537998884076191948787074740736769622240488195207710787465151896762011761971522536109594211713568423985681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (811202600751030390110994552061383525835176112954694592036299159782990848908651109420995588167649185849147117098416039023592930005609506935653 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanP6) = N3.frac (811202600751030390110994552061383525835176112954694592036299159782990848908651109420995588167649185849147117098416039023592930005609506935653) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (811202600751030390110994552061383525835176112954694592036299159782990848908651109420995588167649185849147117098416039023592930005609506935653 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (811202600751030390110994552061383525835176112954694592036299159782990848908651109420995588167649185849147117098416039023592930005609506935653 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanP6) / (13 : Rat)) = N3.frac (811202600751030390110994552061383525835176112954694592036299159782990848908651109420995588167649185849147117098416039023592930005609506935653) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((88144920863285271141547710069345087414759184517574073291408858605248504859288089444211039387756660924828441680103527952389108014173367 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (811202600751030390110994552061383525835176112954694592036299159782990848908651109420995588167649185849147117098416039023592930005609506935653 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1385288719093678652786985692368414125629549590974073248107612927596199344632928335797924409565005863998615357000500397450796268922113730960021434932628811841461 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanH0) - ((q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanP6) / (13 : Rat))) = N3.frac (1385288719093678652786985692368414125629549590974073248107612927596199344632928335797924409565005863998615357000500397450796268922113730960021434932628811841461) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((88144920863285271141547710069345087414759184517574073291408858605248504859288089444211039387756660924828441680103527952389108014173367 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (811202600751030390110994552061383525835176112954694592036299159782990848908651109420995588167649185849147117098416039023592930005609506935653 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1385288719093679455877560435888500335514156131743763824931964752743845460569096520958864829129604190784247642973194388106442196353992364317022140486040678137931 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanH0) + ((q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanP6) / (13 : Rat))) = N3.frac (1385288719093679455877560435888500335514156131743763824931964752743845460569096520958864829129604190784247642973194388106442196353992364317022140486040678137931) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((34525008907 : Int) * 1099511627776 - (69050017813 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G032082P01AtanUp - q11EdgeS001G032082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1385288719093679455877560435888500335514156131743763824931964752743845460569096520958864829129604190784247642973194388106442196353992364317022140486040678137931 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1385288719113767907798843845897440913687875156921256053980013842099624135604285788098170020895078360557461213807607874408208447972324572040518360601986655420491 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanH0) + ((q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G032082P01AtanUp - q11EdgeS001G032082P01AtanDown)) = N3.frac (1385288719113767907798843845897440913687875156921256053980013842099624135604285788098170020895078360557461213807607874408208447972324572040518360601986655420491) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G032082P01AtanSeries.lo = N3.frac (1385288719093678652786985692368414125629549590974073248107612927596199344632928335797924409565005863998615357000500397450796268922113730960021434932628811841461) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ecda20e3e93d8d5
  have hBridge52 : q11EdgeS001G032082P01AtanSeries.hi = N3.frac (1385288719113767907798843845897440913687875156921256053980013842099624135604285788098170020895078360557461213807607874408208447972324572040518360601986655420491) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fab13b883d16235f
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1385288719093678652786985692368414125629549590974073248107612927596199344632928335797924409565005863998615357000500397450796268922113730960021434932628811841461 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1385288719093678652786985692368414125629549590974073248107612927596199344632928335797924409565005863998615357000500397450796268922113730960021434932628811841461 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanH0) - ((q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanP6) / (13 : Rat))) = q11EdgeS001G032082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1385288719113767907798843845897440913687875156921256053980013842099624135604285788098170020895078360557461213807607874408208447972324572040518360601986655420491 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1385288719113767907798843845897440913687875156921256053980013842099624135604285788098170020895078360557461213807607874408208447972324572040518360601986655420491 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanH0) + ((q11EdgeS001G032082P01AtanDown * q11EdgeS001G032082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G032082P01AtanUp - q11EdgeS001G032082P01AtanDown)) = q11EdgeS001G032082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_931f42e7520fb7e4 : q11EdgeS001G032082P01AtanShifted.lo = N3.frac (1385288719093678652786985692368414125629549590974073248107612927596199344632928335797924409565005863998615357000500397450796268922113730960021434932628811841461) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_915978df277ce549 : q11EdgeS001G032082P01AtanShifted.hi = N3.frac (1385288719113767907798843845897440913687875156921256053980013842099624135604285788098170020895078360557461213807607874408208447972324572040518360601986655420491) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P01AtanShifted_exact : atanS q11EdgeS001G032082P01AtanReduced = q11EdgeS001G032082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G032082P01AtanReduced q11EdgeS001G032082P01AtanRatio q11EdgeS001G032082P01AtanIndex q11EdgeS001G032082P01AtanSeries q11EdgeS001G032082P01AtanShifted
    q11EdgeS001G032082P01AtanIndex_exact q11EdgeS001G032082P01AtanRatio_exact q11EdgeS001G032082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P01AtanSeries.lo = N3.frac (1385288719093678652786985692368414125629549590974073248107612927596199344632928335797924409565005863998615357000500397450796268922113730960021434932628811841461) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ecda20e3e93d8d5
  have hBridge5 : q11EdgeS001G032082P01AtanSeries.hi = N3.frac (1385288719113767907798843845897440913687875156921256053980013842099624135604285788098170020895078360557461213807607874408208447972324572040518360601986655420491) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fab13b883d16235f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1385288719093678652786985692368414125629549590974073248107612927596199344632928335797924409565005863998615357000500397450796268922113730960021434932628811841461 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1385288719093678652786985692368414125629549590974073248107612927596199344632928335797924409565005863998615357000500397450796268922113730960021434932628811841461 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G032082P01AtanSeries.lo) = N3.frac (1385288719093678652786985692368414125629549590974073248107612927596199344632928335797924409565005863998615357000500397450796268922113730960021434932628811841461) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1385288719113767907798843845897440913687875156921256053980013842099624135604285788098170020895078360557461213807607874408208447972324572040518360601986655420491 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1385288719113767907798843845897440913687875156921256053980013842099624135604285788098170020895078360557461213807607874408208447972324572040518360601986655420491 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G032082P01AtanSeries.hi) = N3.frac (1385288719113767907798843845897440913687875156921256053980013842099624135604285788098170020895078360557461213807607874408208447972324572040518360601986655420491) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G032082P01AtanShifted.lo = N3.frac (1385288719093678652786985692368414125629549590974073248107612927596199344632928335797924409565005863998615357000500397450796268922113730960021434932628811841461) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_931f42e7520fb7e4
  have hBridge17 : q11EdgeS001G032082P01AtanShifted.hi = N3.frac (1385288719113767907798843845897440913687875156921256053980013842099624135604285788098170020895078360557461213807607874408208447972324572040518360601986655420491) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_915978df277ce549
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1385288719093678652786985692368414125629549590974073248107612927596199344632928335797924409565005863998615357000500397450796268922113730960021434932628811841461 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1385288719093678652786985692368414125629549590974073248107612927596199344632928335797924409565005863998615357000500397450796268922113730960021434932628811841461 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G032082P01AtanSeries.lo) = q11EdgeS001G032082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1385288719113767907798843845897440913687875156921256053980013842099624135604285788098170020895078360557461213807607874408208447972324572040518360601986655420491 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1385288719113767907798843845897440913687875156921256053980013842099624135604285788098170020895078360557461213807607874408208447972324572040518360601986655420491 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G032082P01AtanSeries.hi) = q11EdgeS001G032082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G032082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_674694ec7fd54895 : q11EdgeS001G032082P01AtanPositive.lo = N3.frac (635331228225777666729086327138747607988404528276078485341146456895646485196341859774371626052551330214426062170633569287941921676888516051298860614908967287223138623729562401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_616a39c8b851da94 : q11EdgeS001G032082P01AtanPositive.hi = N3.frac (635331228226160838862003647121016474944125370543160789709265180858325017162455730074662554650821408650273679034384954540143181928119161982240807133831835731405816554182544607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P01AtanPositive_exact : atanP q11EdgeS001G032082P01AtanMagnitude = q11EdgeS001G032082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G032082P01AtanMagnitude q11EdgeS001G032082P01AtanReduced q11EdgeS001G032082P01AtanShifted q11EdgeS001G032082P01AtanPositive
    q11EdgeS001G032082P01AtanReduced_exact q11EdgeS001G032082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P01AtanMagnitude = N3.frac (724918809565240371761) (45525354575000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45525354575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45525354574999999999 rfl
  have hInt7 : (1 : Int) * 45525354575000000000 < (724918809565240371761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 679393454990240371760 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G032082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G032082P01AtanShifted.lo = N3.frac (1385288719093678652786985692368414125629549590974073248107612927596199344632928335797924409565005863998615357000500397450796268922113730960021434932628811841461) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_931f42e7520fb7e4
  have hBridge24 : q11EdgeS001G032082P01AtanShifted.hi = N3.frac (1385288719113767907798843845897440913687875156921256053980013842099624135604285788098170020895078360557461213807607874408208447972324572040518360601986655420491) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_915978df277ce549
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1385288719113767907798843845897440913687875156921256053980013842099624135604285788098170020895078360557461213807607874408208447972324572040518360601986655420491 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (635331228225777666729086327138747607988404528276078485341146456895646485196341859774371626052551330214426062170633569287941921676888516051298860614908967287223138623729562401 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082P01AtanShifted.hi) = N3.frac (635331228225777666729086327138747607988404528276078485341146456895646485196341859774371626052551330214426062170633569287941921676888516051298860614908967287223138623729562401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1385288719093678652786985692368414125629549590974073248107612927596199344632928335797924409565005863998615357000500397450796268922113730960021434932628811841461 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (635331228226160838862003647121016474944125370543160789709265180858325017162455730074662554650821408650273679034384954540143181928119161982240807133831835731405816554182544607 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082P01AtanShifted.lo) = N3.frac (635331228226160838862003647121016474944125370543160789709265180858325017162455730074662554650821408650273679034384954540143181928119161982240807133831835731405816554182544607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G032082P01AtanPositive.lo = N3.frac (635331228225777666729086327138747607988404528276078485341146456895646485196341859774371626052551330214426062170633569287941921676888516051298860614908967287223138623729562401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_674694ec7fd54895
  have hBridge46 : q11EdgeS001G032082P01AtanPositive.hi = N3.frac (635331228226160838862003647121016474944125370543160789709265180858325017162455730074662554650821408650273679034384954540143181928119161982240807133831835731405816554182544607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_616a39c8b851da94
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (635331228225777666729086327138747607988404528276078485341146456895646485196341859774371626052551330214426062170633569287941921676888516051298860614908967287223138623729562401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (635331228225777666729086327138747607988404528276078485341146456895646485196341859774371626052551330214426062170633569287941921676888516051298860614908967287223138623729562401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082P01AtanShifted.hi) = q11EdgeS001G032082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (635331228226160838862003647121016474944125370543160789709265180858325017162455730074662554650821408650273679034384954540143181928119161982240807133831835731405816554182544607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (635331228226160838862003647121016474944125370543160789709265180858325017162455730074662554650821408650273679034384954540143181928119161982240807133831835731405816554182544607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082P01AtanShifted.lo) = q11EdgeS001G032082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G032082P01AtanValue_exact : atanI q11EdgeS001G032082P01AtanArgument = q11EdgeS001G032082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G032082P01AtanArgument q11EdgeS001G032082P01AtanMagnitude q11EdgeS001G032082P01AtanPositive q11EdgeS001G032082P01AtanValue
    q11EdgeS001G032082P01AtanMagnitude_exact q11EdgeS001G032082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P01AtanArgument = N3.frac (724918809565240371761) (45525354575000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45525354575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45525354574999999999 rfl
  have hInt7 : (0 : Int) * 45525354575000000000 ≤ (724918809565240371761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 724918809565240371761 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G032082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082P01AtanPositive.lo = N3.frac (635331228225777666729086327138747607988404528276078485341146456895646485196341859774371626052551330214426062170633569287941921676888516051298860614908967287223138623729562401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_674694ec7fd54895
  have hBridge10 : q11EdgeS001G032082P01AtanPositive.hi = N3.frac (635331228226160838862003647121016474944125370543160789709265180858325017162455730074662554650821408650273679034384954540143181928119161982240807133831835731405816554182544607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_616a39c8b851da94
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1658149370042 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (635331228225777666729086327138747607988404528276078485341146456895646485196341859774371626052551330214426062170633569287941921676888516051298860614908967287223138623729562401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 179542529105019624038369094971141625382548597694198968514352592367919599191582427986530329701321749488087221884654302137592280804958371599503453917691044708587535535676850176 rfl
  have hInt13 : (635331228225777666729086327138747607988404528276078485341146456895646485196341859774371626052551330214426062170633569287941921676888516051298860614908967287223138623729562401 : Int) * 1099511627776 < ((1658149370042 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 241742842131213834632328419010570385507733233631543469892147006706052820405699187226946531181022115537231894362562679001293980112497078486459927583061646491412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS001G032082P01AtanPositive.lo) = N3.frac (1658149370042) 1099511627776 := root129_rdn_cert (1658149370042 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1658149370044 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (635331228226160838862003647121016474944125370543160789709265180858325017162455730074662554650821408650273679034384954540143181928119161982240807133831835731405816554182544607 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 179559373451110490695564945161230611021673384323749833136542748365858386438521642223577387492987092616441714060125266987920234633393423492359941671339162723696921888300204031 rfl
  have hInt17 : (635331228226160838862003647121016474944125370543160789709265180858325017162455730074662554650821408650273679034384954540143181928119161982240807133831835731405816554182544607 : Int) * 1099511627776 ≤ (1658149370044 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 241725997785122967975132568820481399868608447001992605269956850708114033158759972989899473389356772408877402187091714150966026284062026593603439829413528476303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS001G032082P01AtanPositive.hi) = N3.frac (1658149370044) 1099511627776 := root129_rup_cert (1658149370044 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G032082P01AtanValue.lo = N3.frac (829074685021) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G032082P01AtanValue.hi = N3.frac (414537342511) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1658149370042 : Int) * 549755813888 = (829074685021 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G032082P01AtanPositive.lo) = q11EdgeS001G032082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1658149370044 : Int) * 274877906944 = (414537342511 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G032082P01AtanPositive.hi) = q11EdgeS001G032082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G032082P01 : EV := ⟨⟨((-441621410205 : Rat) / 1099511627776), ((-220810705101 : Rat) / 549755813888)⟩, ⟨((777132805687 : Rat) / 1099511627776), ((97141600711 : Rat) / 137438953472)⟩, ⟨((829074685021 : Rat) / 549755813888), ((414537342511 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G032082P01AtU_exact : edge q11EdgeS001G032082P01U q11EdgeS001G032082Y = q11EdgeS001G032082P01 := by
  refine q11Edge082_exact q11EdgeS001G032082P01U q11EdgeS001G032082Y q11EdgeS001G032082P01LogArgument q11EdgeS001G032082P01AtanArgument q11EdgeS001G032082P01LogValue q11EdgeS001G032082P01AtanValue q11EdgeS001G032082P01
    q11EdgeS001G032082P01LogArgument_exact q11EdgeS001G032082P01AtanArgument_exact q11EdgeS001G032082P01LogValue_exact q11EdgeS001G032082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P01U = N3.frac (5074431666956682602327) (2507746254842569302500) := rfl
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
  have hInt18 : (0 : Int) * 2507746254842569302500 ≤ (5074431666956682602327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5074431666956682602327 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G032082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003098501937027721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003098501937027720 rfl
  have hInt22 : (0 : Int) * 1003098501937027721 ≤ (127470992810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127470992810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G032082P01LogValue.lo = N3.frac (777132805687) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G032082P01LogValue.hi = N3.frac (97141600711) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (777132805687 : Int) * (1099511627776 : Int) = (777132805687 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P01LogValue.lo) = N3.frac (777132805687) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (97141600711 : Int) * (137438953472 : Int) = (97141600711 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P01LogValue.hi) = N3.frac (97141600711) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G032082P01AtanValue.lo = N3.frac (829074685021) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G032082P01AtanValue.hi = N3.frac (414537342511) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((777132805687 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-322378822089 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P01LogValue.lo) - (1 : Rat)) = N3.frac (-322378822089) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2507746254842569302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2757296166711121096409863946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5074431666956682602327 : Int) * (-322378822089 : Int) * (2757296166711121096409863946240000 : Int) = (-1635889303564616080725217470401103 : Int) * 2507746254842569302500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P01LogValue.lo) - (1 : Rat))) = N3.frac (-1635889303564616080725217470401103) (2757296166711121096409863946240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4308275260486126713140412416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (127470992810000000 : Int) * (829074685021 : Int) * (4308275260486126713140412416 : Int) = (825648228228632075773515625 : Int) * 1003098501937027721 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G032082Y * q11EdgeS001G032082P01AtanValue.lo) = N3.frac (825648228228632075773515625) (4308275260486126713140412416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2757296166711121096409863946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4308275260486126713140412416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2757296166711121096409863946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1635889303564616080725217470401103 : Int) * 4308275260486126713140412416 + (825648228228632075773515625 : Int) * 2757296166711121096409863946240000) * (2757296166711121096409863946240000 : Int) = (-1107474437498291552230167470401103 : Int) * 2757296166711121096409863946240000 * 4308275260486126713140412416 := rfl
  have hBridge57 : ((q11EdgeS001G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P01AtanValue.lo)) = N3.frac (-1107474437498291552230167470401103) (2757296166711121096409863946240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((97141600711 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-40297352761 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P01LogValue.hi) - (1 : Rat)) = N3.frac (-40297352761) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2507746254842569302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344662020838890137051232993280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5074431666956682602327 : Int) * (-40297352761 : Int) * (344662020838890137051232993280000 : Int) = (-204486162944942706132282598474847 : Int) * 2507746254842569302500 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS001G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P01LogValue.hi) - (1 : Rat))) = N3.frac (-204486162944942706132282598474847) (344662020838890137051232993280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2154137630243063356570206208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (127470992810000000 : Int) * (414537342511 : Int) * (2154137630243063356570206208 : Int) = (412824114114813971452421875 : Int) * 1003098501937027721 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G032082Y * q11EdgeS001G032082P01AtanValue.hi) = N3.frac (412824114114813971452421875) (2154137630243063356570206208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344662020838890137051232993280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2154137630243063356570206208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344662020838890137051232993280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-204486162944942706132282598474847 : Int) * 2154137630243063356570206208 + (412824114114813971452421875 : Int) * 344662020838890137051232993280000) * (344662020838890137051232993280000 : Int) = (-138434304686572470699895098474847 : Int) * 344662020838890137051232993280000 * 2154137630243063356570206208 := rfl
  have hBridge77 : ((q11EdgeS001G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P01AtanValue.hi)) = N3.frac (-138434304686572470699895098474847) (344662020838890137051232993280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2757296166711121096409863946240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-441621410205 : Int) * 2757296166711121096409863946240000 ≤ (-1107474437498291552230167470401103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1749557641428720216894048223363072 rfl
  have hInt80 : (-1107474437498291552230167470401103 : Int) * 1099511627776 < ((-441621410205 : Int)+1) * 2757296166711121096409863946240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007738525282400879515815722876927 rfl
  have hBridge81 : (rdn ((q11EdgeS001G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P01AtanValue.lo))) = N3.frac (-441621410205) 1099511627776 := root129_rdn_cert (-441621410205 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344662020838890137051232993280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-441621410202 : Int)-1) * 344662020838890137051232993280000 < (-138434304686572470699895098474847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314392640521728835711582473289727 rfl
  have hInt84 : (-138434304686572470699895098474847 : Int) * 1099511627776 ≤ (-441621410202 : Int) * 344662020838890137051232993280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30269380317161301339650519990272 rfl
  have hBridge85 : (rup ((q11EdgeS001G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P01AtanValue.hi))) = N3.frac (-441621410202) 1099511627776 := root129_rup_cert (-441621410202 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G032082P01.g.lo = N3.frac (-441621410205) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-441621410205 : Int) * 1099511627776 = (-441621410205 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P01AtanValue.lo))) = q11EdgeS001G032082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G032082P01.g.hi = N3.frac (-220810705101) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-441621410202 : Int) * 549755813888 = (-220810705101 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P01AtanValue.hi))) = q11EdgeS001G032082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G032082P01.l.lo = N3.frac (777132805687) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (777132805687 : Int) * 1099511627776 = (777132805687 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P01LogValue.lo) = q11EdgeS001G032082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G032082P01.l.hi = N3.frac (97141600711) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (97141600711 : Int) * 137438953472 = (97141600711 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P01LogValue.hi) = q11EdgeS001G032082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G032082P01.a.lo = N3.frac (829074685021) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (829074685021 : Int) * 549755813888 = (829074685021 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G032082P01AtanValue.lo = q11EdgeS001G032082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G032082P01.a.hi = N3.frac (414537342511) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (414537342511 : Int) * 274877906944 = (414537342511 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G032082P01AtanValue.hi = q11EdgeS001G032082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G032082P01_exact : edge (q11EdgeS001G032082X - pinnedEdge 1) q11EdgeS001G032082Y = q11EdgeS001G032082P01 := by
  rw [q11EdgeS001G032082P01U_exact]
  exact q11EdgeS001G032082P01AtU_exact

end Li2Lean.P0.Q11Data
end
