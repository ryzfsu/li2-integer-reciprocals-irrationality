/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G012.Coordinates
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
def q11EdgeS003G012082P05U : Rat := ((3796090268913487646173 : Rat) / 2531613081434366322500)
def q11EdgeS003G012082P05LogArgument : Rat := ((14824756730614576031541190168438688041545929 : Rat) / 6409064794089607489162403347122174006250000)
def q11EdgeS003G012082P05AtanArgument : Rat := ((3796090268913487646173 : Rat) / 643782106675000000000)
theorem q11EdgeS003G012082P05U_exact : q11EdgeS003G012082X - pinnedEdge 5 = q11EdgeS003G012082P05U := by
  have hBridge1 : q11EdgeS003G012082X = N3.frac (12022503430337116356721) (5063226162868732645000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2531613081434366322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12022503430337116356721 : Int) * 32 - (28 : Int) * 5063226162868732645000) * (2531613081434366322500 : Int) = (3796090268913487646173 : Int) * 5063226162868732645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G012082X - pinnedEdge 5) = N3.frac (3796090268913487646173) (2531613081434366322500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G012082P05U = N3.frac (3796090268913487646173) (2531613081434366322500) := rfl
  have hInt9 : (2531613081434366322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2531613081434366322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3796090268913487646173 : Int) * 2531613081434366322500 = (3796090268913487646173 : Int) * 2531613081434366322500 := rfl
  have hBridge12 : (q11EdgeS003G012082X - pinnedEdge 5) = q11EdgeS003G012082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G012082P05LogArgument_exact : q11EdgeS003G012082P05U ^ 2 + q11EdgeS003G012082Y ^ 2 = q11EdgeS003G012082P05LogArgument := by
  have hBridge1 : q11EdgeS003G012082P05U = N3.frac (3796090268913487646173) (2531613081434366322500) := rfl
  have hInt2 : (2531613081434366322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2531613081434366322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6409064794089607489162403347122174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3796090268913487646173 : Int) * (3796090268913487646173 : Int) * (6409064794089607489162403347122174006250000 : Int) = (14410301329739674951985565168438688041545929 : Int) * 2531613081434366322500 * 2531613081434366322500 := rfl
  have hBridge6 : (q11EdgeS003G012082P05U * q11EdgeS003G012082P05U) = N3.frac (14410301329739674951985565168438688041545929) (6409064794089607489162403347122174006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P05U ^ 2) = (q11EdgeS003G012082P05U * q11EdgeS003G012082P05U) := pow_two q11EdgeS003G012082P05U
  have hBridge8 : (q11EdgeS003G012082P05U ^ 2) = N3.frac (14410301329739674951985565168438688041545929) (6409064794089607489162403347122174006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
  have hInt10 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1025450367054337198265984535539547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (257512842670000000 : Int) * (257512842670000000 : Int) * (1025450367054337198265984535539547841 : Int) = (66312864139984172728900000000000000 : Int) * 1012645232573746529 * 1012645232573746529 := rfl
  have hBridge14 : (q11EdgeS003G012082Y * q11EdgeS003G012082Y) = N3.frac (66312864139984172728900000000000000) (1025450367054337198265984535539547841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G012082Y ^ 2) = (q11EdgeS003G012082Y * q11EdgeS003G012082Y) := pow_two q11EdgeS003G012082Y
  have hBridge16 : (q11EdgeS003G012082Y ^ 2) = N3.frac (66312864139984172728900000000000000) (1025450367054337198265984535539547841) := hBridge15.trans hBridge14
  have hInt17 : (6409064794089607489162403347122174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1025450367054337198265984535539547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6409064794089607489162403347122174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14410301329739674951985565168438688041545929 : Int) * 1025450367054337198265984535539547841 + (66312864139984172728900000000000000 : Int) * 6409064794089607489162403347122174006250000) * (6409064794089607489162403347122174006250000 : Int) = (14824756730614576031541190168438688041545929 : Int) * 6409064794089607489162403347122174006250000 * 1025450367054337198265984535539547841 := rfl
  have hBridge21 : ((q11EdgeS003G012082P05U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = N3.frac (14824756730614576031541190168438688041545929) (6409064794089607489162403347122174006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G012082P05LogArgument = N3.frac (14824756730614576031541190168438688041545929) (6409064794089607489162403347122174006250000) := rfl
  have hInt23 : (6409064794089607489162403347122174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6409064794089607489162403347122174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14824756730614576031541190168438688041545929 : Int) * 6409064794089607489162403347122174006250000 = (14824756730614576031541190168438688041545929 : Int) * 6409064794089607489162403347122174006250000 := rfl
  have hBridge26 : ((q11EdgeS003G012082P05U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = q11EdgeS003G012082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G012082P05AtanArgument_exact : q11EdgeS003G012082P05U / q11EdgeS003G012082Y = q11EdgeS003G012082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G012082P05U = N3.frac (3796090268913487646173) (2531613081434366322500) := rfl
  have hBridge2 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
  have hInt3 : (2531613081434366322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (643782106675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (257512842670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3796090268913487646173 : Int) * 1012645232573746529 * (643782106675000000000 : Int) = (3796090268913487646173 : Int) * 2531613081434366322500 * (257512842670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G012082P05U / q11EdgeS003G012082Y) = N3.frac (3796090268913487646173) (643782106675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G012082P05AtanArgument = N3.frac (3796090268913487646173) (643782106675000000000) := rfl
  have hInt10 : (643782106675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (643782106675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3796090268913487646173 : Int) * 643782106675000000000 = (3796090268913487646173 : Int) * 643782106675000000000 := rfl
  have hBridge13 : (q11EdgeS003G012082P05U / q11EdgeS003G012082Y) = q11EdgeS003G012082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G012082P05LogK : Int := 1
def q11EdgeS003G012082P05LogDown : Rat := ((79477237163 : Rat) / 68719476736)
def q11EdgeS003G012082P05LogUp : Rat := ((1271635794609 : Rat) / 1099511627776)
def q11EdgeS003G012082P05LogY : Rat := ((10757760427 : Rat) / 148196713899)
theorem q11EdgeS003G012082P05LogK_exact : logRed q11EdgeS003G012082P05LogArgument = q11EdgeS003G012082P05LogK := by
  have hBridge1 : q11EdgeS003G012082P05LogArgument = N3.frac (14824756730614576031541190168438688041545929) (6409064794089607489162403347122174006250000) := rfl
  have hInt2 : (6409064794089607489162403347122174006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1797009473630852427724090542596569269777831 : Int) * 14824756730614576031541190168438688041545929 + (4156648301286415298000196410057050532666818 : Int) * 6409064794089607489162403347122174006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G012082P05LogArgument.num = (14824756730614576031541190168438688041545929 : Int) ∧ q11EdgeS003G012082P05LogArgument.den = (6409064794089607489162403347122174006250000 : Nat) := N3.canonical hInt2 (-1797009473630852427724090542596569269777831) (4156648301286415298000196410057050532666818) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14824756730614576031541190168438688041545929 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14824756730614576031541190168438688041545929 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14824756730614576031541190168438688041545929 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6409064794089607489162403347122174006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6409064794089607489162403347122174006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6409064794089607489162403347122174006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6409064794089607489162403347122174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12818129588179214978324806694244348012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14824756730614576031541190168438688041545929 : Int) * 1 * (12818129588179214978324806694244348012500000 : Int) = (14824756730614576031541190168438688041545929 : Int) * 6409064794089607489162403347122174006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G012082P05LogArgument / pow2z (1 : Int)) = N3.frac (14824756730614576031541190168438688041545929) (12818129588179214978324806694244348012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12818129588179214978324806694244348012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12818129588179214978324806694244348012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14824756730614576031541190168438688041545929 : Int) * 3 ≤ (4 : Int) * 12818129588179214978324806694244348012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6798248160873131818675656271661327925362213 rfl
  have hBridge42 : (q11EdgeS003G012082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12818129588179214978324806694244348012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12818129588179214978324806694244348012499999 rfl
  have hInt45 : (2 : Int) * 12818129588179214978324806694244348012500000 ≤ (14824756730614576031541190168438688041545929 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18838011015485298137973957116827368099637787 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G012082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G012082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G012082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14824756730614576031541190168438688041545929 : Int) - (Nat.log2 6409064794089607489162403347122174006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G012082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G012082P05LogDown_exact : rdn (q11EdgeS003G012082P05LogArgument / pow2z q11EdgeS003G012082P05LogK) = q11EdgeS003G012082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G012082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G012082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P05LogArgument = N3.frac (14824756730614576031541190168438688041545929) (6409064794089607489162403347122174006250000) := rfl
  have hInt10 : (6409064794089607489162403347122174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12818129588179214978324806694244348012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14824756730614576031541190168438688041545929 : Int) * 1 * (12818129588179214978324806694244348012500000 : Int) = (14824756730614576031541190168438688041545929 : Int) * 6409064794089607489162403347122174006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P05LogArgument / pow2z q11EdgeS003G012082P05LogK) = N3.frac (14824756730614576031541190168438688041545929) (12818129588179214978324806694244348012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12818129588179214978324806694244348012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1271635794608 : Int) * 12818129588179214978324806694244348012500000 ≤ (14824756730614576031541190168438688041545929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8652582440247262738980324025706893656123904 rfl
  have hInt18 : (14824756730614576031541190168438688041545929 : Int) * 1099511627776 < ((1271635794608 : Int)+1) * 12818129588179214978324806694244348012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4165547147931952239344482668537454356376095 rfl
  have hBridge19 : (rdn (q11EdgeS003G012082P05LogArgument / pow2z q11EdgeS003G012082P05LogK)) = N3.frac (1271635794608) 1099511627776 := root129_rdn_cert (1271635794608 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082P05LogDown = N3.frac (79477237163) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1271635794608 : Int) * 68719476736 = (79477237163 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G012082P05LogArgument / pow2z q11EdgeS003G012082P05LogK)) = q11EdgeS003G012082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082P05LogUp_exact : rup (q11EdgeS003G012082P05LogArgument / pow2z q11EdgeS003G012082P05LogK) = q11EdgeS003G012082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G012082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G012082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P05LogArgument = N3.frac (14824756730614576031541190168438688041545929) (6409064794089607489162403347122174006250000) := rfl
  have hInt10 : (6409064794089607489162403347122174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12818129588179214978324806694244348012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14824756730614576031541190168438688041545929 : Int) * 1 * (12818129588179214978324806694244348012500000 : Int) = (14824756730614576031541190168438688041545929 : Int) * 6409064794089607489162403347122174006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P05LogArgument / pow2z q11EdgeS003G012082P05LogK) = N3.frac (14824756730614576031541190168438688041545929) (12818129588179214978324806694244348012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12818129588179214978324806694244348012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1271635794609 : Int)-1) * 12818129588179214978324806694244348012500000 < (14824756730614576031541190168438688041545929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8652582440247262738980324025706893656123903 rfl
  have hInt18 : (14824756730614576031541190168438688041545929 : Int) * 1099511627776 ≤ (1271635794609 : Int) * 12818129588179214978324806694244348012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4165547147931952239344482668537454356376096 rfl
  have hBridge19 : (rup (q11EdgeS003G012082P05LogArgument / pow2z q11EdgeS003G012082P05LogK)) = N3.frac (1271635794609) 1099511627776 := root129_rup_cert (1271635794609 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082P05LogUp = N3.frac (1271635794609) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1271635794609 : Int) * 1099511627776 = (1271635794609 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G012082P05LogArgument / pow2z q11EdgeS003G012082P05LogK)) = q11EdgeS003G012082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082P05LogY_exact : logCoordinate q11EdgeS003G012082P05LogDown = q11EdgeS003G012082P05LogY := by
  have hBridge1 : q11EdgeS003G012082P05LogDown = N3.frac (79477237163) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((79477237163 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (10757760427 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS003G012082P05LogDown - (1 : Rat)) = N3.frac (10757760427) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((79477237163 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (148196713899 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS003G012082P05LogDown + (1 : Rat)) = N3.frac (148196713899) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10757760427 : Int) * 68719476736 * (148196713899 : Int) = (10757760427 : Int) * 68719476736 * (148196713899 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G012082P05LogDown - (1 : Rat)) / (q11EdgeS003G012082P05LogDown + (1 : Rat))) = N3.frac (10757760427) (148196713899) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G012082P05LogDown = ((q11EdgeS003G012082P05LogDown - (1 : Rat)) / (q11EdgeS003G012082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G012082P05LogDown = N3.frac (10757760427) (148196713899) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G012082P05LogY = N3.frac (10757760427) (148196713899) := rfl
  have hInt23 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10757760427 : Int) * 148196713899 = (10757760427 : Int) * 148196713899 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G012082P05LogDown = q11EdgeS003G012082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G012082P05LogH0 : Rat := ((656885677913003453921075794500862758554160827268226979446630970192197088791308191828092614881645017749264938221924 : Rat) / 655730239893608259435431854459202917440639500232492397426409906705560395315915977620777658198612948316843904911795)
def q11EdgeS003G012082P05LogH1 : Rat := ((9983961944836452935414555870794859773450874757813299301960716572734057887007115550809318201 : Rat) / 29857130388150347345289086878407960026990864739680670336411083548642830077961871356361662795)
def q11EdgeS003G012082P05LogH2 : Rat := ((272922405366107301354601568292167919534813507839146927475642084202784 : Rat) / 1359474034870875742972969088149740331548333256528602712375348026213795)
def q11EdgeS003G012082P05LogH3 : Rat := ((1775863883204398765380735197368446964682556845 : Rat) / 12380088960066958381498825778670922645947712959)
def q11EdgeS003G012082P05LogH4 : Rat := ((8986166325915748244636 : Rat) / 80528308705027552534737)
def q11EdgeS003G012082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082P05LogP1 : Rat := ((115729409404727222329 : Rat) / 21962266010462059782201)
def q11EdgeS003G012082P05LogP2 : Rat := ((13393296201166965656497671616147796184241 : Rat) / 482341128314297079798655549818347635556404401)
def q11EdgeS003G012082P05LogP3 : Rat := ((1549998259343629615077626164520499892714147896351685053117289 : Rat) / 10593304167825005789399759128439535051025973427495605550976737866601)
def q11EdgeS003G012082P05LogP4 : Rat := ((179380383132193473386763349974245316249807633740113350241913548118988199616746081 : Rat) / 232652964063509200093161715935646441768759984984524703920086365314099974633469127452168801)
def q11EdgeS003G012082P05LogP5 : Rat := ((20759585798682443754111820216226890621343554350254588300722919661923556543571027270010352716426442649 : Rat) / 5109586284885259164431936528253529226810177923889551148777220052251119963500643981460605128820360636235147311001)
def q11EdgeS003G012082P05LogP6 : Rat := ((2402494603968281691340402722077642330095469944927220177787561662167940419402898520493455473265978737733998385376390709521 : Rat) / 112218093192058638422975820160732749438648233137341354930428857374428847603636036257236748802320006484813549539373247331152272871293201)
theorem q11EdgeS003G012082P05LogH6_exact : hsum (q11EdgeS003G012082P05LogY ^ 2) 6 0 = q11EdgeS003G012082P05LogH6 := by
  have hBridge1 : q11EdgeS003G012082P05LogY = N3.frac (10757760427) (148196713899) := rfl
  have hInt2 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10757760427 : Int) * (10757760427 : Int) * (21962266010462059782201 : Int) = (115729409404727222329 : Int) * 148196713899 * 148196713899 := rfl
  have hBridge6 : (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogY) = N3.frac (115729409404727222329) (21962266010462059782201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P05LogY ^ 2) = (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogY) := pow_two q11EdgeS003G012082P05LogY
  have hBridge8 : (q11EdgeS003G012082P05LogY ^ 2) = N3.frac (115729409404727222329) (21962266010462059782201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G012082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G012082P05LogH5_exact : hsum (q11EdgeS003G012082P05LogY ^ 2) 5 1 = q11EdgeS003G012082P05LogH5 := by
  have hBridge1 : q11EdgeS003G012082P05LogY = N3.frac (10757760427) (148196713899) := rfl
  have hInt2 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10757760427 : Int) * (10757760427 : Int) * (21962266010462059782201 : Int) = (115729409404727222329 : Int) * 148196713899 * 148196713899 := rfl
  have hBridge6 : (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogY) = N3.frac (115729409404727222329) (21962266010462059782201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P05LogY ^ 2) = (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogY) := pow_two q11EdgeS003G012082P05LogY
  have hBridge8 : (q11EdgeS003G012082P05LogY ^ 2) = N3.frac (115729409404727222329) (21962266010462059782201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (115729409404727222329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 21962266010462059782201 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G012082P05LogY ^ 2) * q11EdgeS003G012082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082P05LogY ^ 2) * q11EdgeS003G012082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082P05LogY ^ 2) * q11EdgeS003G012082P05LogH6)) = q11EdgeS003G012082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P05LogY ^ 2) 5 0 q11EdgeS003G012082P05LogH6 q11EdgeS003G012082P05LogH5 q11EdgeS003G012082P05LogH6_exact hBridge32
theorem q11EdgeS003G012082P05LogH4_exact : hsum (q11EdgeS003G012082P05LogY ^ 2) 4 2 = q11EdgeS003G012082P05LogH4 := by
  have hBridge1 : q11EdgeS003G012082P05LogY = N3.frac (10757760427) (148196713899) := rfl
  have hInt2 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10757760427 : Int) * (10757760427 : Int) * (21962266010462059782201 : Int) = (115729409404727222329 : Int) * 148196713899 * 148196713899 := rfl
  have hBridge6 : (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogY) = N3.frac (115729409404727222329) (21962266010462059782201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P05LogY ^ 2) = (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogY) := pow_two q11EdgeS003G012082P05LogY
  have hBridge8 : (q11EdgeS003G012082P05LogY ^ 2) = N3.frac (115729409404727222329) (21962266010462059782201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P05LogH4 = N3.frac (8986166325915748244636) (80528308705027552534737) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (241584926115082657604211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (115729409404727222329 : Int) * (1 : Int) * (241584926115082657604211 : Int) = (115729409404727222329 : Int) * 21962266010462059782201 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G012082P05LogY ^ 2) * q11EdgeS003G012082P05LogH5) = N3.frac (115729409404727222329) (241584926115082657604211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (241584926115082657604211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (80528308705027552534737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 241584926115082657604211 + (115729409404727222329 : Int) * 9) * (80528308705027552534737 : Int) = (8986166325915748244636 : Int) * 9 * 241584926115082657604211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082P05LogY ^ 2) * q11EdgeS003G012082P05LogH5)) = N3.frac (8986166325915748244636) (80528308705027552534737) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (80528308705027552534737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (80528308705027552534737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8986166325915748244636 : Int) * 80528308705027552534737 = (8986166325915748244636 : Int) * 80528308705027552534737 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082P05LogY ^ 2) * q11EdgeS003G012082P05LogH5)) = q11EdgeS003G012082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P05LogY ^ 2) 4 1 q11EdgeS003G012082P05LogH5 q11EdgeS003G012082P05LogH4 q11EdgeS003G012082P05LogH5_exact hBridge32
theorem q11EdgeS003G012082P05LogH3_exact : hsum (q11EdgeS003G012082P05LogY ^ 2) 3 3 = q11EdgeS003G012082P05LogH3 := by
  have hBridge1 : q11EdgeS003G012082P05LogY = N3.frac (10757760427) (148196713899) := rfl
  have hInt2 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10757760427 : Int) * (10757760427 : Int) * (21962266010462059782201 : Int) = (115729409404727222329 : Int) * 148196713899 * 148196713899 := rfl
  have hBridge6 : (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogY) = N3.frac (115729409404727222329) (21962266010462059782201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P05LogY ^ 2) = (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogY) := pow_two q11EdgeS003G012082P05LogY
  have hBridge8 : (q11EdgeS003G012082P05LogY ^ 2) = N3.frac (115729409404727222329) (21962266010462059782201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P05LogH3 = N3.frac (1775863883204398765380735197368446964682556845) (12380088960066958381498825778670922645947712959) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P05LogH4 = N3.frac (8986166325915748244636) (80528308705027552534737) := rfl
  have hInt19 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80528308705027552534737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1768584137152422625928403682667274663706816137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (115729409404727222329 : Int) * (8986166325915748244636 : Int) * (1768584137152422625928403682667274663706816137 : Int) = (1039963721710877064618787814453185853677244 : Int) * 21962266010462059782201 * 80528308705027552534737 := rfl
  have hBridge23 : ((q11EdgeS003G012082P05LogY ^ 2) * q11EdgeS003G012082P05LogH4) = N3.frac (1039963721710877064618787814453185853677244) (1768584137152422625928403682667274663706816137) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1768584137152422625928403682667274663706816137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12380088960066958381498825778670922645947712959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1768584137152422625928403682667274663706816137 + (1039963721710877064618787814453185853677244 : Int) * 7) * (12380088960066958381498825778670922645947712959 : Int) = (1775863883204398765380735197368446964682556845 : Int) * 7 * 1768584137152422625928403682667274663706816137 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082P05LogY ^ 2) * q11EdgeS003G012082P05LogH4)) = N3.frac (1775863883204398765380735197368446964682556845) (12380088960066958381498825778670922645947712959) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12380088960066958381498825778670922645947712959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12380088960066958381498825778670922645947712959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1775863883204398765380735197368446964682556845 : Int) * 12380088960066958381498825778670922645947712959 = (1775863883204398765380735197368446964682556845 : Int) * 12380088960066958381498825778670922645947712959 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082P05LogY ^ 2) * q11EdgeS003G012082P05LogH4)) = q11EdgeS003G012082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P05LogY ^ 2) 3 2 q11EdgeS003G012082P05LogH4 q11EdgeS003G012082P05LogH3 q11EdgeS003G012082P05LogH4_exact hBridge32
theorem q11EdgeS003G012082P05LogH2_exact : hsum (q11EdgeS003G012082P05LogY ^ 2) 2 4 = q11EdgeS003G012082P05LogH2 := by
  have hBridge1 : q11EdgeS003G012082P05LogY = N3.frac (10757760427) (148196713899) := rfl
  have hInt2 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10757760427 : Int) * (10757760427 : Int) * (21962266010462059782201 : Int) = (115729409404727222329 : Int) * 148196713899 * 148196713899 := rfl
  have hBridge6 : (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogY) = N3.frac (115729409404727222329) (21962266010462059782201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P05LogY ^ 2) = (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogY) := pow_two q11EdgeS003G012082P05LogY
  have hBridge8 : (q11EdgeS003G012082P05LogY ^ 2) = N3.frac (115729409404727222329) (21962266010462059782201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P05LogH2 = N3.frac (272922405366107301354601568292167919534813507839146927475642084202784) (1359474034870875742972969088149740331548333256528602712375348026213795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P05LogH3 = N3.frac (1775863883204398765380735197368446964682556845) (12380088960066958381498825778670922645947712959) := rfl
  have hInt19 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12380088960066958381498825778670922645947712959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (271894806974175148594593817629948066309666651305720542475069605242759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (115729409404727222329 : Int) * (1775863883204398765380735197368446964682556845 : Int) * (271894806974175148594593817629948066309666651305720542475069605242759 : Int) = (205519678386430552001550132443970645029371306685277000114495792005 : Int) * 21962266010462059782201 * 12380088960066958381498825778670922645947712959 := rfl
  have hBridge23 : ((q11EdgeS003G012082P05LogY ^ 2) * q11EdgeS003G012082P05LogH3) = N3.frac (205519678386430552001550132443970645029371306685277000114495792005) (271894806974175148594593817629948066309666651305720542475069605242759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (271894806974175148594593817629948066309666651305720542475069605242759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1359474034870875742972969088149740331548333256528602712375348026213795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 271894806974175148594593817629948066309666651305720542475069605242759 + (205519678386430552001550132443970645029371306685277000114495792005 : Int) * 5) * (1359474034870875742972969088149740331548333256528602712375348026213795 : Int) = (272922405366107301354601568292167919534813507839146927475642084202784 : Int) * 5 * 271894806974175148594593817629948066309666651305720542475069605242759 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082P05LogY ^ 2) * q11EdgeS003G012082P05LogH3)) = N3.frac (272922405366107301354601568292167919534813507839146927475642084202784) (1359474034870875742972969088149740331548333256528602712375348026213795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1359474034870875742972969088149740331548333256528602712375348026213795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1359474034870875742972969088149740331548333256528602712375348026213795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272922405366107301354601568292167919534813507839146927475642084202784 : Int) * 1359474034870875742972969088149740331548333256528602712375348026213795 = (272922405366107301354601568292167919534813507839146927475642084202784 : Int) * 1359474034870875742972969088149740331548333256528602712375348026213795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082P05LogY ^ 2) * q11EdgeS003G012082P05LogH3)) = q11EdgeS003G012082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P05LogY ^ 2) 2 3 q11EdgeS003G012082P05LogH3 q11EdgeS003G012082P05LogH2 q11EdgeS003G012082P05LogH3_exact hBridge32
theorem q11EdgeS003G012082P05LogH1_exact : hsum (q11EdgeS003G012082P05LogY ^ 2) 1 5 = q11EdgeS003G012082P05LogH1 := by
  have hBridge1 : q11EdgeS003G012082P05LogY = N3.frac (10757760427) (148196713899) := rfl
  have hInt2 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10757760427 : Int) * (10757760427 : Int) * (21962266010462059782201 : Int) = (115729409404727222329 : Int) * 148196713899 * 148196713899 := rfl
  have hBridge6 : (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogY) = N3.frac (115729409404727222329) (21962266010462059782201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P05LogY ^ 2) = (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogY) := pow_two q11EdgeS003G012082P05LogY
  have hBridge8 : (q11EdgeS003G012082P05LogY ^ 2) = N3.frac (115729409404727222329) (21962266010462059782201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P05LogH1 = N3.frac (9983961944836452935414555870794859773450874757813299301960716572734057887007115550809318201) (29857130388150347345289086878407960026990864739680670336411083548642830077961871356361662795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P05LogH2 = N3.frac (272922405366107301354601568292167919534813507839146927475642084202784) (1359474034870875742972969088149740331548333256528602712375348026213795) := rfl
  have hInt19 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1359474034870875742972969088149740331548333256528602712375348026213795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29857130388150347345289086878407960026990864739680670336411083548642830077961871356361662795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (115729409404727222329 : Int) * (272922405366107301354601568292167919534813507839146927475642084202784 : Int) * (29857130388150347345289086878407960026990864739680670336411083548642830077961871356361662795 : Int) = (31585148786337153651526911325539764453919844586409189823688723186447861019825098688763936 : Int) * 21962266010462059782201 * 1359474034870875742972969088149740331548333256528602712375348026213795 := rfl
  have hBridge23 : ((q11EdgeS003G012082P05LogY ^ 2) * q11EdgeS003G012082P05LogH2) = N3.frac (31585148786337153651526911325539764453919844586409189823688723186447861019825098688763936) (29857130388150347345289086878407960026990864739680670336411083548642830077961871356361662795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29857130388150347345289086878407960026990864739680670336411083548642830077961871356361662795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29857130388150347345289086878407960026990864739680670336411083548642830077961871356361662795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29857130388150347345289086878407960026990864739680670336411083548642830077961871356361662795 + (31585148786337153651526911325539764453919844586409189823688723186447861019825098688763936 : Int) * 3) * (29857130388150347345289086878407960026990864739680670336411083548642830077961871356361662795 : Int) = (9983961944836452935414555870794859773450874757813299301960716572734057887007115550809318201 : Int) * 3 * 29857130388150347345289086878407960026990864739680670336411083548642830077961871356361662795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082P05LogY ^ 2) * q11EdgeS003G012082P05LogH2)) = N3.frac (9983961944836452935414555870794859773450874757813299301960716572734057887007115550809318201) (29857130388150347345289086878407960026990864739680670336411083548642830077961871356361662795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29857130388150347345289086878407960026990864739680670336411083548642830077961871356361662795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29857130388150347345289086878407960026990864739680670336411083548642830077961871356361662795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9983961944836452935414555870794859773450874757813299301960716572734057887007115550809318201 : Int) * 29857130388150347345289086878407960026990864739680670336411083548642830077961871356361662795 = (9983961944836452935414555870794859773450874757813299301960716572734057887007115550809318201 : Int) * 29857130388150347345289086878407960026990864739680670336411083548642830077961871356361662795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082P05LogY ^ 2) * q11EdgeS003G012082P05LogH2)) = q11EdgeS003G012082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P05LogY ^ 2) 1 4 q11EdgeS003G012082P05LogH2 q11EdgeS003G012082P05LogH1 q11EdgeS003G012082P05LogH2_exact hBridge32
theorem q11EdgeS003G012082P05LogH0_exact : hsum (q11EdgeS003G012082P05LogY ^ 2) 0 6 = q11EdgeS003G012082P05LogH0 := by
  have hBridge1 : q11EdgeS003G012082P05LogY = N3.frac (10757760427) (148196713899) := rfl
  have hInt2 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10757760427 : Int) * (10757760427 : Int) * (21962266010462059782201 : Int) = (115729409404727222329 : Int) * 148196713899 * 148196713899 := rfl
  have hBridge6 : (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogY) = N3.frac (115729409404727222329) (21962266010462059782201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P05LogY ^ 2) = (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogY) := pow_two q11EdgeS003G012082P05LogY
  have hBridge8 : (q11EdgeS003G012082P05LogY ^ 2) = N3.frac (115729409404727222329) (21962266010462059782201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P05LogH0 = N3.frac (656885677913003453921075794500862758554160827268226979446630970192197088791308191828092614881645017749264938221924) (655730239893608259435431854459202917440639500232492397426409906705560395315915977620777658198612948316843904911795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P05LogH1 = N3.frac (9983961944836452935414555870794859773450874757813299301960716572734057887007115550809318201) (29857130388150347345289086878407960026990864739680670336411083548642830077961871356361662795) := rfl
  have hInt19 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29857130388150347345289086878407960026990864739680670336411083548642830077961871356361662795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (655730239893608259435431854459202917440639500232492397426409906705560395315915977620777658198612948316843904911795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (115729409404727222329 : Int) * (9983961944836452935414555870794859773450874757813299301960716572734057887007115550809318201 : Int) * (655730239893608259435431854459202917440639500232492397426409906705560395315915977620777658198612948316843904911795 : Int) = (1155438019395194485643940041659841113521327035734582020221063486636693475392214207314956683032069432421033310129 : Int) * 21962266010462059782201 * 29857130388150347345289086878407960026990864739680670336411083548642830077961871356361662795 := rfl
  have hBridge23 : ((q11EdgeS003G012082P05LogY ^ 2) * q11EdgeS003G012082P05LogH1) = N3.frac (1155438019395194485643940041659841113521327035734582020221063486636693475392214207314956683032069432421033310129) (655730239893608259435431854459202917440639500232492397426409906705560395315915977620777658198612948316843904911795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (655730239893608259435431854459202917440639500232492397426409906705560395315915977620777658198612948316843904911795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (655730239893608259435431854459202917440639500232492397426409906705560395315915977620777658198612948316843904911795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 655730239893608259435431854459202917440639500232492397426409906705560395315915977620777658198612948316843904911795 + (1155438019395194485643940041659841113521327035734582020221063486636693475392214207314956683032069432421033310129 : Int) * 1) * (655730239893608259435431854459202917440639500232492397426409906705560395315915977620777658198612948316843904911795 : Int) = (656885677913003453921075794500862758554160827268226979446630970192197088791308191828092614881645017749264938221924 : Int) * 1 * 655730239893608259435431854459202917440639500232492397426409906705560395315915977620777658198612948316843904911795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082P05LogY ^ 2) * q11EdgeS003G012082P05LogH1)) = N3.frac (656885677913003453921075794500862758554160827268226979446630970192197088791308191828092614881645017749264938221924) (655730239893608259435431854459202917440639500232492397426409906705560395315915977620777658198612948316843904911795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (655730239893608259435431854459202917440639500232492397426409906705560395315915977620777658198612948316843904911795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (655730239893608259435431854459202917440639500232492397426409906705560395315915977620777658198612948316843904911795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (656885677913003453921075794500862758554160827268226979446630970192197088791308191828092614881645017749264938221924 : Int) * 655730239893608259435431854459202917440639500232492397426409906705560395315915977620777658198612948316843904911795 = (656885677913003453921075794500862758554160827268226979446630970192197088791308191828092614881645017749264938221924 : Int) * 655730239893608259435431854459202917440639500232492397426409906705560395315915977620777658198612948316843904911795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082P05LogY ^ 2) * q11EdgeS003G012082P05LogH1)) = q11EdgeS003G012082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P05LogY ^ 2) 0 5 q11EdgeS003G012082P05LogH1 q11EdgeS003G012082P05LogH0 q11EdgeS003G012082P05LogH1_exact hBridge32
theorem q11EdgeS003G012082P05LogP0_exact : (q11EdgeS003G012082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G012082P05LogP0 := by
  have hBridge1 : q11EdgeS003G012082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G012082P05LogP1_exact : (q11EdgeS003G012082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G012082P05LogP1 := by
  have hBridge1 : q11EdgeS003G012082P05LogP1 = N3.frac (115729409404727222329) (21962266010462059782201) := rfl
  have hBridge2 : q11EdgeS003G012082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082P05LogY = N3.frac (10757760427) (148196713899) := rfl
  have hInt4 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10757760427 : Int) * (10757760427 : Int) * (21962266010462059782201 : Int) = (115729409404727222329 : Int) * 148196713899 * 148196713899 := rfl
  have hBridge8 : (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogY) = N3.frac (115729409404727222329) (21962266010462059782201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P05LogY ^ 2) = (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogY) := pow_two q11EdgeS003G012082P05LogY
  have hBridge10 : (q11EdgeS003G012082P05LogY ^ 2) = N3.frac (115729409404727222329) (21962266010462059782201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (115729409404727222329 : Int) * (21962266010462059782201 : Int) = (115729409404727222329 : Int) * 1 * 21962266010462059782201 := rfl
  have hBridge15 : (q11EdgeS003G012082P05LogP0 * (q11EdgeS003G012082P05LogY ^ 2)) = N3.frac (115729409404727222329) (21962266010462059782201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (115729409404727222329 : Int) * 21962266010462059782201 = (115729409404727222329 : Int) * 21962266010462059782201 := rfl
  have hBridge19 : (q11EdgeS003G012082P05LogP0 * (q11EdgeS003G012082P05LogY ^ 2)) = q11EdgeS003G012082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P05LogY ^ 2) 0 q11EdgeS003G012082P05LogP0 q11EdgeS003G012082P05LogP1 q11EdgeS003G012082P05LogP0_exact hBridge19
theorem q11EdgeS003G012082P05LogP2_exact : (q11EdgeS003G012082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G012082P05LogP2 := by
  have hBridge1 : q11EdgeS003G012082P05LogP2 = N3.frac (13393296201166965656497671616147796184241) (482341128314297079798655549818347635556404401) := rfl
  have hBridge2 : q11EdgeS003G012082P05LogP1 = N3.frac (115729409404727222329) (21962266010462059782201) := rfl
  have hBridge3 : q11EdgeS003G012082P05LogY = N3.frac (10757760427) (148196713899) := rfl
  have hInt4 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10757760427 : Int) * (10757760427 : Int) * (21962266010462059782201 : Int) = (115729409404727222329 : Int) * 148196713899 * 148196713899 := rfl
  have hBridge8 : (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogY) = N3.frac (115729409404727222329) (21962266010462059782201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P05LogY ^ 2) = (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogY) := pow_two q11EdgeS003G012082P05LogY
  have hBridge10 : (q11EdgeS003G012082P05LogY ^ 2) = N3.frac (115729409404727222329) (21962266010462059782201) := hBridge9.trans hBridge8
  have hInt11 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (482341128314297079798655549818347635556404401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (115729409404727222329 : Int) * (115729409404727222329 : Int) * (482341128314297079798655549818347635556404401 : Int) = (13393296201166965656497671616147796184241 : Int) * 21962266010462059782201 * 21962266010462059782201 := rfl
  have hBridge15 : (q11EdgeS003G012082P05LogP1 * (q11EdgeS003G012082P05LogY ^ 2)) = N3.frac (13393296201166965656497671616147796184241) (482341128314297079798655549818347635556404401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (482341128314297079798655549818347635556404401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (482341128314297079798655549818347635556404401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13393296201166965656497671616147796184241 : Int) * 482341128314297079798655549818347635556404401 = (13393296201166965656497671616147796184241 : Int) * 482341128314297079798655549818347635556404401 := rfl
  have hBridge19 : (q11EdgeS003G012082P05LogP1 * (q11EdgeS003G012082P05LogY ^ 2)) = q11EdgeS003G012082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P05LogY ^ 2) 1 q11EdgeS003G012082P05LogP1 q11EdgeS003G012082P05LogP2 q11EdgeS003G012082P05LogP1_exact hBridge19
theorem q11EdgeS003G012082P05LogP3_exact : (q11EdgeS003G012082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G012082P05LogP3 := by
  have hBridge1 : q11EdgeS003G012082P05LogP3 = N3.frac (1549998259343629615077626164520499892714147896351685053117289) (10593304167825005789399759128439535051025973427495605550976737866601) := rfl
  have hBridge2 : q11EdgeS003G012082P05LogP2 = N3.frac (13393296201166965656497671616147796184241) (482341128314297079798655549818347635556404401) := rfl
  have hBridge3 : q11EdgeS003G012082P05LogY = N3.frac (10757760427) (148196713899) := rfl
  have hInt4 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10757760427 : Int) * (10757760427 : Int) * (21962266010462059782201 : Int) = (115729409404727222329 : Int) * 148196713899 * 148196713899 := rfl
  have hBridge8 : (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogY) = N3.frac (115729409404727222329) (21962266010462059782201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P05LogY ^ 2) = (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogY) := pow_two q11EdgeS003G012082P05LogY
  have hBridge10 : (q11EdgeS003G012082P05LogY ^ 2) = N3.frac (115729409404727222329) (21962266010462059782201) := hBridge9.trans hBridge8
  have hInt11 : (482341128314297079798655549818347635556404401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10593304167825005789399759128439535051025973427495605550976737866601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13393296201166965656497671616147796184241 : Int) * (115729409404727222329 : Int) * (10593304167825005789399759128439535051025973427495605550976737866601 : Int) = (1549998259343629615077626164520499892714147896351685053117289 : Int) * 482341128314297079798655549818347635556404401 * 21962266010462059782201 := rfl
  have hBridge15 : (q11EdgeS003G012082P05LogP2 * (q11EdgeS003G012082P05LogY ^ 2)) = N3.frac (1549998259343629615077626164520499892714147896351685053117289) (10593304167825005789399759128439535051025973427495605550976737866601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10593304167825005789399759128439535051025973427495605550976737866601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10593304167825005789399759128439535051025973427495605550976737866601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1549998259343629615077626164520499892714147896351685053117289 : Int) * 10593304167825005789399759128439535051025973427495605550976737866601 = (1549998259343629615077626164520499892714147896351685053117289 : Int) * 10593304167825005789399759128439535051025973427495605550976737866601 := rfl
  have hBridge19 : (q11EdgeS003G012082P05LogP2 * (q11EdgeS003G012082P05LogY ^ 2)) = q11EdgeS003G012082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P05LogY ^ 2) 2 q11EdgeS003G012082P05LogP2 q11EdgeS003G012082P05LogP3 q11EdgeS003G012082P05LogP2_exact hBridge19
theorem q11EdgeS003G012082P05LogP4_exact : (q11EdgeS003G012082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G012082P05LogP4 := by
  have hBridge1 : q11EdgeS003G012082P05LogP4 = N3.frac (179380383132193473386763349974245316249807633740113350241913548118988199616746081) (232652964063509200093161715935646441768759984984524703920086365314099974633469127452168801) := rfl
  have hBridge2 : q11EdgeS003G012082P05LogP3 = N3.frac (1549998259343629615077626164520499892714147896351685053117289) (10593304167825005789399759128439535051025973427495605550976737866601) := rfl
  have hBridge3 : q11EdgeS003G012082P05LogY = N3.frac (10757760427) (148196713899) := rfl
  have hInt4 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10757760427 : Int) * (10757760427 : Int) * (21962266010462059782201 : Int) = (115729409404727222329 : Int) * 148196713899 * 148196713899 := rfl
  have hBridge8 : (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogY) = N3.frac (115729409404727222329) (21962266010462059782201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P05LogY ^ 2) = (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogY) := pow_two q11EdgeS003G012082P05LogY
  have hBridge10 : (q11EdgeS003G012082P05LogY ^ 2) = N3.frac (115729409404727222329) (21962266010462059782201) := hBridge9.trans hBridge8
  have hInt11 : (10593304167825005789399759128439535051025973427495605550976737866601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (232652964063509200093161715935646441768759984984524703920086365314099974633469127452168801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1549998259343629615077626164520499892714147896351685053117289 : Int) * (115729409404727222329 : Int) * (232652964063509200093161715935646441768759984984524703920086365314099974633469127452168801 : Int) = (179380383132193473386763349974245316249807633740113350241913548118988199616746081 : Int) * 10593304167825005789399759128439535051025973427495605550976737866601 * 21962266010462059782201 := rfl
  have hBridge15 : (q11EdgeS003G012082P05LogP3 * (q11EdgeS003G012082P05LogY ^ 2)) = N3.frac (179380383132193473386763349974245316249807633740113350241913548118988199616746081) (232652964063509200093161715935646441768759984984524703920086365314099974633469127452168801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (232652964063509200093161715935646441768759984984524703920086365314099974633469127452168801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (232652964063509200093161715935646441768759984984524703920086365314099974633469127452168801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (179380383132193473386763349974245316249807633740113350241913548118988199616746081 : Int) * 232652964063509200093161715935646441768759984984524703920086365314099974633469127452168801 = (179380383132193473386763349974245316249807633740113350241913548118988199616746081 : Int) * 232652964063509200093161715935646441768759984984524703920086365314099974633469127452168801 := rfl
  have hBridge19 : (q11EdgeS003G012082P05LogP3 * (q11EdgeS003G012082P05LogY ^ 2)) = q11EdgeS003G012082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P05LogY ^ 2) 3 q11EdgeS003G012082P05LogP3 q11EdgeS003G012082P05LogP4 q11EdgeS003G012082P05LogP3_exact hBridge19
theorem q11EdgeS003G012082P05LogP5_exact : (q11EdgeS003G012082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G012082P05LogP5 := by
  have hBridge1 : q11EdgeS003G012082P05LogP5 = N3.frac (20759585798682443754111820216226890621343554350254588300722919661923556543571027270010352716426442649) (5109586284885259164431936528253529226810177923889551148777220052251119963500643981460605128820360636235147311001) := rfl
  have hBridge2 : q11EdgeS003G012082P05LogP4 = N3.frac (179380383132193473386763349974245316249807633740113350241913548118988199616746081) (232652964063509200093161715935646441768759984984524703920086365314099974633469127452168801) := rfl
  have hBridge3 : q11EdgeS003G012082P05LogY = N3.frac (10757760427) (148196713899) := rfl
  have hInt4 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10757760427 : Int) * (10757760427 : Int) * (21962266010462059782201 : Int) = (115729409404727222329 : Int) * 148196713899 * 148196713899 := rfl
  have hBridge8 : (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogY) = N3.frac (115729409404727222329) (21962266010462059782201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P05LogY ^ 2) = (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogY) := pow_two q11EdgeS003G012082P05LogY
  have hBridge10 : (q11EdgeS003G012082P05LogY ^ 2) = N3.frac (115729409404727222329) (21962266010462059782201) := hBridge9.trans hBridge8
  have hInt11 : (232652964063509200093161715935646441768759984984524703920086365314099974633469127452168801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5109586284885259164431936528253529226810177923889551148777220052251119963500643981460605128820360636235147311001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (179380383132193473386763349974245316249807633740113350241913548118988199616746081 : Int) * (115729409404727222329 : Int) * (5109586284885259164431936528253529226810177923889551148777220052251119963500643981460605128820360636235147311001 : Int) = (20759585798682443754111820216226890621343554350254588300722919661923556543571027270010352716426442649 : Int) * 232652964063509200093161715935646441768759984984524703920086365314099974633469127452168801 * 21962266010462059782201 := rfl
  have hBridge15 : (q11EdgeS003G012082P05LogP4 * (q11EdgeS003G012082P05LogY ^ 2)) = N3.frac (20759585798682443754111820216226890621343554350254588300722919661923556543571027270010352716426442649) (5109586284885259164431936528253529226810177923889551148777220052251119963500643981460605128820360636235147311001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5109586284885259164431936528253529226810177923889551148777220052251119963500643981460605128820360636235147311001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5109586284885259164431936528253529226810177923889551148777220052251119963500643981460605128820360636235147311001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20759585798682443754111820216226890621343554350254588300722919661923556543571027270010352716426442649 : Int) * 5109586284885259164431936528253529226810177923889551148777220052251119963500643981460605128820360636235147311001 = (20759585798682443754111820216226890621343554350254588300722919661923556543571027270010352716426442649 : Int) * 5109586284885259164431936528253529226810177923889551148777220052251119963500643981460605128820360636235147311001 := rfl
  have hBridge19 : (q11EdgeS003G012082P05LogP4 * (q11EdgeS003G012082P05LogY ^ 2)) = q11EdgeS003G012082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P05LogY ^ 2) 4 q11EdgeS003G012082P05LogP4 q11EdgeS003G012082P05LogP5 q11EdgeS003G012082P05LogP4_exact hBridge19
theorem q11EdgeS003G012082P05LogP6_exact : (q11EdgeS003G012082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G012082P05LogP6 := by
  have hBridge1 : q11EdgeS003G012082P05LogP6 = N3.frac (2402494603968281691340402722077642330095469944927220177787561662167940419402898520493455473265978737733998385376390709521) (112218093192058638422975820160732749438648233137341354930428857374428847603636036257236748802320006484813549539373247331152272871293201) := rfl
  have hBridge2 : q11EdgeS003G012082P05LogP5 = N3.frac (20759585798682443754111820216226890621343554350254588300722919661923556543571027270010352716426442649) (5109586284885259164431936528253529226810177923889551148777220052251119963500643981460605128820360636235147311001) := rfl
  have hBridge3 : q11EdgeS003G012082P05LogY = N3.frac (10757760427) (148196713899) := rfl
  have hInt4 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10757760427 : Int) * (10757760427 : Int) * (21962266010462059782201 : Int) = (115729409404727222329 : Int) * 148196713899 * 148196713899 := rfl
  have hBridge8 : (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogY) = N3.frac (115729409404727222329) (21962266010462059782201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P05LogY ^ 2) = (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogY) := pow_two q11EdgeS003G012082P05LogY
  have hBridge10 : (q11EdgeS003G012082P05LogY ^ 2) = N3.frac (115729409404727222329) (21962266010462059782201) := hBridge9.trans hBridge8
  have hInt11 : (5109586284885259164431936528253529226810177923889551148777220052251119963500643981460605128820360636235147311001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (112218093192058638422975820160732749438648233137341354930428857374428847603636036257236748802320006484813549539373247331152272871293201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20759585798682443754111820216226890621343554350254588300722919661923556543571027270010352716426442649 : Int) * (115729409404727222329 : Int) * (112218093192058638422975820160732749438648233137341354930428857374428847603636036257236748802320006484813549539373247331152272871293201 : Int) = (2402494603968281691340402722077642330095469944927220177787561662167940419402898520493455473265978737733998385376390709521 : Int) * 5109586284885259164431936528253529226810177923889551148777220052251119963500643981460605128820360636235147311001 * 21962266010462059782201 := rfl
  have hBridge15 : (q11EdgeS003G012082P05LogP5 * (q11EdgeS003G012082P05LogY ^ 2)) = N3.frac (2402494603968281691340402722077642330095469944927220177787561662167940419402898520493455473265978737733998385376390709521) (112218093192058638422975820160732749438648233137341354930428857374428847603636036257236748802320006484813549539373247331152272871293201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (112218093192058638422975820160732749438648233137341354930428857374428847603636036257236748802320006484813549539373247331152272871293201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (112218093192058638422975820160732749438648233137341354930428857374428847603636036257236748802320006484813549539373247331152272871293201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2402494603968281691340402722077642330095469944927220177787561662167940419402898520493455473265978737733998385376390709521 : Int) * 112218093192058638422975820160732749438648233137341354930428857374428847603636036257236748802320006484813549539373247331152272871293201 = (2402494603968281691340402722077642330095469944927220177787561662167940419402898520493455473265978737733998385376390709521 : Int) * 112218093192058638422975820160732749438648233137341354930428857374428847603636036257236748802320006484813549539373247331152272871293201 := rfl
  have hBridge19 : (q11EdgeS003G012082P05LogP5 * (q11EdgeS003G012082P05LogY ^ 2)) = q11EdgeS003G012082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P05LogY ^ 2) 5 q11EdgeS003G012082P05LogP5 q11EdgeS003G012082P05LogP6 q11EdgeS003G012082P05LogP5_exact hBridge19
def q11EdgeS003G012082P05LogPositive : QI := ⟨((922034148611 : Rat) / 1099511627776), ((922034148613 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G012082P05LogPositive_exact : logPos q11EdgeS003G012082P05LogArgument q11EdgeS003G012082P05LogK = q11EdgeS003G012082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G012082P05LogArgument q11EdgeS003G012082P05LogK q11EdgeS003G012082P05LogDown q11EdgeS003G012082P05LogUp q11EdgeS003G012082P05LogY q11EdgeS003G012082P05LogH0 q11EdgeS003G012082P05LogP6 q11EdgeS003G012082P05LogPositive
    q11EdgeS003G012082P05LogDown_exact q11EdgeS003G012082P05LogUp_exact q11EdgeS003G012082P05LogY_exact q11EdgeS003G012082P05LogH0_exact q11EdgeS003G012082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P05LogDown = N3.frac (79477237163) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G012082P05LogUp = N3.frac (1271635794609) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G012082P05LogY = N3.frac (10757760427) (148196713899) := rfl
  have hBridge7 : q11EdgeS003G012082P05LogH0 = N3.frac (656885677913003453921075794500862758554160827268226979446630970192197088791308191828092614881645017749264938221924) (655730239893608259435431854459202917440639500232492397426409906705560395315915977620777658198612948316843904911795) := rfl
  have hBridge8 : q11EdgeS003G012082P05LogP6 = N3.frac (2402494603968281691340402722077642330095469944927220177787561662167940419402898520493455473265978737733998385376390709521) (112218093192058638422975820160732749438648233137341354930428857374428847603636036257236748802320006484813549539373247331152272871293201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (79477237163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79477237162 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G012082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (148196713899 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148196713898 rfl
  have hInt15 : (0 : Int) * 148196713899 ≤ (10757760427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10757760427 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G012082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (655730239893608259435431854459202917440639500232492397426409906705560395315915977620777658198612948316843904911795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97177066756435699422336061798801502123536569331553019805094272850743215537098139856589273329951054820348189778855244445538705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10757760427 : Int) * (656885677913003453921075794500862758554160827268226979446630970192197088791308191828092614881645017749264938221924 : Int) * (97177066756435699422336061798801502123536569331553019805094272850743215537098139856589273329951054820348189778855244445538705 : Int) = (7066618750915576505306467163348965601332007083779714713944709009606234425983740527609179519264712060604754960742413751001548 : Int) * 148196713899 * 655730239893608259435431854459202917440639500232492397426409906705560395315915977620777658198612948316843904911795 := rfl
  have hBridge21 : (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogH0) = N3.frac (7066618750915576505306467163348965601332007083779714713944709009606234425983740527609179519264712060604754960742413751001548) (97177066756435699422336061798801502123536569331553019805094272850743215537098139856589273329951054820348189778855244445538705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (97177066756435699422336061798801502123536569331553019805094272850743215537098139856589273329951054820348189778855244445538705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97177066756435699422336061798801502123536569331553019805094272850743215537098139856589273329951054820348189778855244445538705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (7066618750915576505306467163348965601332007083779714713944709009606234425983740527609179519264712060604754960742413751001548 : Int) * (97177066756435699422336061798801502123536569331553019805094272850743215537098139856589273329951054820348189778855244445538705 : Int) = (14133237501831153010612934326697931202664014167559429427889418019212468851967481055218359038529424121209509921484827502003096 : Int) * 1 * 97177066756435699422336061798801502123536569331553019805094272850743215537098139856589273329951054820348189778855244445538705 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogH0)) = N3.frac (14133237501831153010612934326697931202664014167559429427889418019212468851967481055218359038529424121209509921484827502003096) (97177066756435699422336061798801502123536569331553019805094272850743215537098139856589273329951054820348189778855244445538705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (112218093192058638422975820160732749438648233137341354930428857374428847603636036257236748802320006484813549539373247331152272871293201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (16630352651074833697201236168554987462759005059556427950125778425691708246848321417340105230566348908473738289445160370509338692710617758740900699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10757760427 : Int) * (2402494603968281691340402722077642330095469944927220177787561662167940419402898520493455473265978737733998385376390709521 : Int) * (16630352651074833697201236168554987462759005059556427950125778425691708246848321417340105230566348908473738289445160370509338692710617758740900699 : Int) = (25845461376651017942290412989809939880161117705505918623718935262092612471946284672861343802787302510218219482684031474975465925467 : Int) * 148196713899 * 112218093192058638422975820160732749438648233137341354930428857374428847603636036257236748802320006484813549539373247331152272871293201 := rfl
  have hBridge31 : (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogP6) = N3.frac (25845461376651017942290412989809939880161117705505918623718935262092612471946284672861343802787302510218219482684031474975465925467) (16630352651074833697201236168554987462759005059556427950125778425691708246848321417340105230566348908473738289445160370509338692710617758740900699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (148196713899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (10757760427 : Int) * (10757760427 : Int) * (21962266010462059782201 : Int) = (115729409404727222329 : Int) * 148196713899 * 148196713899 := rfl
  have hBridge36 : (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogY) = N3.frac (115729409404727222329) (21962266010462059782201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G012082P05LogY ^ 2) = (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogY) := pow_two q11EdgeS003G012082P05LogY
  have hBridge38 : (q11EdgeS003G012082P05LogY ^ 2) = N3.frac (115729409404727222329) (21962266010462059782201) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 21962266010462059782201 - (115729409404727222329 : Int) * 1) * (21962266010462059782201 : Int) = (21846536601057332559872 : Int) * 1 * 21962266010462059782201 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G012082P05LogY ^ 2)) = N3.frac (21846536601057332559872) (21962266010462059782201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (16630352651074833697201236168554987462759005059556427950125778425691708246848321417340105230566348908473738289445160370509338692710617758740900699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21962266010462059782201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (16542719576710630673229335233154526172619262581314974131264825926877612239889344871925763095329116384505428045941602808737503688465740895436668928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (21846536601057332559872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (25845461376651017942290412989809939880161117705505918623718935262092612471946284672861343802787302510218219482684031474975465925467 : Int) * 21962266010462059782201 * (16542719576710630673229335233154526172619262581314974131264825926877612239889344871925763095329116384505428045941602808737503688465740895436668928 : Int) = (25845461376651017942290412989809939880161117705505918623718935262092612471946284672861343802787302510218219482684031474975465925467 : Int) * 16630352651074833697201236168554987462759005059556427950125778425691708246848321417340105230566348908473738289445160370509338692710617758740900699 * (21846536601057332559872 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogP6) / ((1 : Rat) - (q11EdgeS003G012082P05LogY ^ 2))) = N3.frac (25845461376651017942290412989809939880161117705505918623718935262092612471946284672861343802787302510218219482684031474975465925467) (16542719576710630673229335233154526172619262581314974131264825926877612239889344871925763095329116384505428045941602808737503688465740895436668928) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16542719576710630673229335233154526172619262581314974131264825926877612239889344871925763095329116384505428045941602808737503688465740895436668928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8271359788355315336614667616577263086309631290657487065632412963438806119944672435962881547664558192252714022970801404368751844232870447718334464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (25845461376651017942290412989809939880161117705505918623718935262092612471946284672861343802787302510218219482684031474975465925467 : Int) * (8271359788355315336614667616577263086309631290657487065632412963438806119944672435962881547664558192252714022970801404368751844232870447718334464 : Int) = (25845461376651017942290412989809939880161117705505918623718935262092612471946284672861343802787302510218219482684031474975465925467 : Int) * 1 * 16542719576710630673229335233154526172619262581314974131264825926877612239889344871925763095329116384505428045941602808737503688465740895436668928 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogP6) / ((1 : Rat) - (q11EdgeS003G012082P05LogY ^ 2)))) = N3.frac (25845461376651017942290412989809939880161117705505918623718935262092612471946284672861343802787302510218219482684031474975465925467) (8271359788355315336614667616577263086309631290657487065632412963438806119944672435962881547664558192252714022970801404368751844232870447718334464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G012082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G012082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G012082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G012082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1271635794609 : Int) * 68719476736 - (79477237163 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS003G012082P05LogUp - q11EdgeS003G012082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1271635794608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (79477237163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1271635794608 : Int) = (1 : Int) * 1099511627776 * (79477237163 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G012082P05LogUp - q11EdgeS003G012082P05LogDown) / q11EdgeS003G012082P05LogDown) = N3.frac (1) (1271635794608) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (97177066756435699422336061798801502123536569331553019805094272850743215537098139856589273329951054820348189778855244445538705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (8271359788355315336614667616577263086309631290657487065632412963438806119944672435962881547664558192252714022970801404368751844232870447718334464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3184473518516796404596647032382246288229208046903132520268478990923940356178698887845709395850854904017294898843758540681969460029655122371558768640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((14133237501831153010612934326697931202664014167559429427889418019212468851967481055218359038529424121209509921484827502003096 : Int) * 8271359788355315336614667616577263086309631290657487065632412963438806119944672435962881547664558192252714022970801404368751844232870447718334464 - (25845461376651017942290412989809939880161117705505918623718935262092612471946284672861343802787302510218219482684031474975465925467 : Int) * 97177066756435699422336061798801502123536569331553019805094272850743215537098139856589273329951054820348189778855244445538705) * (3184473518516796404596647032382246288229208046903132520268478990923940356178698887845709395850854904017294898843758540681969460029655122371558768640 : Int) = (463143435562775624677838601610839325089022444222003478065519557468989994312816734721217815922882296763234776066914334237466183354704455497642740773 : Int) * 97177066756435699422336061798801502123536569331553019805094272850743215537098139856589273329951054820348189778855244445538705 * 8271359788355315336614667616577263086309631290657487065632412963438806119944672435962881547664558192252714022970801404368751844232870447718334464 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogP6) / ((1 : Rat) - (q11EdgeS003G012082P05LogY ^ 2))))) = N3.frac (463143435562775624677838601610839325089022444222003478065519557468989994312816734721217815922882296763234776066914334237466183354704455497642740773) (3184473518516796404596647032382246288229208046903132520268478990923940356178698887845709395850854904017294898843758540681969460029655122371558768640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G012082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3184473518516796404596647032382246288229208046903132520268478990923940356178698887845709395850854904017294898843758540681969460029655122371558768640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (303695060588531151256241515386795643637581638994515659357879542438882861726636780533381404481015673066834916958213666980931230547872078168064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((463143435562775624677838601610839325089022444222003478065519557468989994312816734721217815922882296763234776066914334237466183354704455497642740773 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3184473518516796404596647032382246288229208046903132520268478990923940356178698887845709395850854904017294898843758540681969460029655122371558768640) * (303695060588531151256241515386795643637581638994515659357879542438882861726636780533381404481015673066834916958213666980931230547872078168064000000000000000000000 : Int) = (254674174927759346467425706028501955553872767643568151712031307278199514309992519603151540303768692234760712780264554573487537672213019507531477446768751978561813 : Int) * 3184473518516796404596647032382246288229208046903132520268478990923940356178698887845709395850854904017294898843758540681969460029655122371558768640 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogP6) / ((1 : Rat) - (q11EdgeS003G012082P05LogY ^ 2))))) + ((q11EdgeS003G012082P05LogK : Rat) * L2.lo)) = N3.frac (254674174927759346467425706028501955553872767643568151712031307278199514309992519603151540303768692234760712780264554573487537672213019507531477446768751978561813) (303695060588531151256241515386795643637581638994515659357879542438882861726636780533381404481015673066834916958213666980931230547872078168064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (97177066756435699422336061798801502123536569331553019805094272850743215537098139856589273329951054820348189778855244445538705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8271359788355315336614667616577263086309631290657487065632412963438806119944672435962881547664558192252714022970801404368751844232870447718334464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3184473518516796404596647032382246288229208046903132520268478990923940356178698887845709395850854904017294898843758540681969460029655122371558768640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((14133237501831153010612934326697931202664014167559429427889418019212468851967481055218359038529424121209509921484827502003096 : Int) * 8271359788355315336614667616577263086309631290657487065632412963438806119944672435962881547664558192252714022970801404368751844232870447718334464 + (25845461376651017942290412989809939880161117705505918623718935262092612471946284672861343802787302510218219482684031474975465925467 : Int) * 97177066756435699422336061798801502123536569331553019805094272850743215537098139856589273329951054820348189778855244445538705) * (3184473518516796404596647032382246288229208046903132520268478990923940356178698887845709395850854904017294898843758540681969460029655122371558768640 : Int) = (463143435562795525683098622894654888707024597875711202126152797026330257892968546032821214562080399997962922289847202266467850058940186606405350363 : Int) * 97177066756435699422336061798801502123536569331553019805094272850743215537098139856589273329951054820348189778855244445538705 * 8271359788355315336614667616577263086309631290657487065632412963438806119944672435962881547664558192252714022970801404368751844232870447718334464 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogP6) / ((1 : Rat) - (q11EdgeS003G012082P05LogY ^ 2))))) = N3.frac (463143435562795525683098622894654888707024597875711202126152797026330257892968546032821214562080399997962922289847202266467850058940186606405350363) (3184473518516796404596647032382246288229208046903132520268478990923940356178698887845709395850854904017294898843758540681969460029655122371558768640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3184473518516796404596647032382246288229208046903132520268478990923940356178698887845709395850854904017294898843758540681969460029655122371558768640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1271635794608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3184473518516796404596647032382246288229208046903132520268478990923940356178698887845709395850854904017294898843758540681969460029655122371558768640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((463143435562795525683098622894654888707024597875711202126152797026330257892968546032821214562080399997962922289847202266467850058940186606405350363 : Int) * 1271635794608 + (1 : Int) * 3184473518516796404596647032382246288229208046903132520268478990923940356178698887845709395850854904017294898843758540681969460029655122371558768640) * (3184473518516796404596647032382246288229208046903132520268478990923940356178698887845709395850854904017294898843758540681969460029655122371558768640 : Int) = (463143435565299759624939223653929805571108322177408786828987137832047779069513602832975508074639310352302191076251794049065758542210232952868500443 : Int) * 3184473518516796404596647032382246288229208046903132520268478990923940356178698887845709395850854904017294898843758540681969460029655122371558768640 * 1271635794608 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogP6) / ((1 : Rat) - (q11EdgeS003G012082P05LogY ^ 2))))) + ((q11EdgeS003G012082P05LogUp - q11EdgeS003G012082P05LogDown) / q11EdgeS003G012082P05LogDown)) = N3.frac (463143435565299759624939223653929805571108322177408786828987137832047779069513602832975508074639310352302191076251794049065758542210232952868500443) (3184473518516796404596647032382246288229208046903132520268478990923940356178698887845709395850854904017294898843758540681969460029655122371558768640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G012082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3184473518516796404596647032382246288229208046903132520268478990923940356178698887845709395850854904017294898843758540681969460029655122371558768640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (303695060588531151256241515386795643637581638994515659357879542438882861726636780533381404481015673066834916958213666980931230547872078168064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((463143435565299759624939223653929805571108322177408786828987137832047779069513602832975508074639310352302191076251794049065758542210232952868500443 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3184473518516796404596647032382246288229208046903132520268478990923940356178698887845709395850854904017294898843758540681969460029655122371558768640) * (303695060588531151256241515386795643637581638994515659357879542438882861726636780533381404481015673066834916958213666980931230547872078168064000000000000000000000 : Int) = (254674174928000066734748732262328333125616019919777749781384104634801316876231432862913506294592029072234880070493237541209178267300980322570895584321934115323627 : Int) * 3184473518516796404596647032382246288229208046903132520268478990923940356178698887845709395850854904017294898843758540681969460029655122371558768640 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogP6) / ((1 : Rat) - (q11EdgeS003G012082P05LogY ^ 2))))) + ((q11EdgeS003G012082P05LogUp - q11EdgeS003G012082P05LogDown) / q11EdgeS003G012082P05LogDown)) + ((q11EdgeS003G012082P05LogK : Rat) * L2.hi)) = N3.frac (254674174928000066734748732262328333125616019919777749781384104634801316876231432862913506294592029072234880070493237541209178267300980322570895584321934115323627) (303695060588531151256241515386795643637581638994515659357879542438882861726636780533381404481015673066834916958213666980931230547872078168064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (303695060588531151256241515386795643637581638994515659357879542438882861726636780533381404481015673066834916958213666980931230547872078168064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (922034148611 : Int) * 303695060588531151256241515386795643637581638994515659357879542438882861726636780533381404481015673066834916958213666980931230547872078168064000000000000000000000 ≤ (254674174927759346467425706028501955553872767643568151712031307278199514309992519603151540303768692234760712780264554573487537672213019507531477446768751978561813 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 218065603196884656287663769016504859263638191337505001996782143393699331710357873405677877702266480829262708823658029077272331515845848895838879400519667063717888 rfl
  have hInt114 : (254674174927759346467425706028501955553872767643568151712031307278199514309992519603151540303768692234760712780264554573487537672213019507531477446768751978561813 : Int) * 1099511627776 < ((922034148611 : Int)+1) * 303695060588531151256241515386795643637581638994515659357879542438882861726636780533381404481015673066834916958213666980931230547872078168064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85629457391646494968577746370290784373943447657010657361097399045183530016278907127703526778749192237572208134555637903658899032026229272225120599480332936282111 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogP6) / ((1 : Rat) - (q11EdgeS003G012082P05LogY ^ 2))))) + ((q11EdgeS003G012082P05LogK : Rat) * L2.lo))) = N3.frac (922034148611) 1099511627776 := root129_rdn_cert (922034148611 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (303695060588531151256241515386795643637581638994515659357879542438882861726636780533381404481015673066834916958213666980931230547872078168064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((922034148613 : Int)-1) * 303695060588531151256241515386795643637581638994515659357879542438882861726636780533381404481015673066834916958213666980931230547872078168064000000000000000000000 < (254674174928000066734748732262328333125616019919777749781384104634801316876231432862913506294592029072234880070493237541209178267300980322570895584321934115323627 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179045275571367941392213450502710747785488884931790503015220480415938050337870641736416237840416441391902020989711878862746206612468068752772444360107627802263551 rfl
  have hInt118 : (254674174928000066734748732262328333125616019919777749781384104634801316876231432862913506294592029072234880070493237541209178267300980322570895584321934115323627 : Int) * 1099511627776 ≤ (922034148613 : Int) * 303695060588531151256241515386795643637581638994515659357879542438882861726636780533381404481015673066834916958213666980931230547872078168064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124649785017163209864028064884084895852092754062725156342659062022944811388766138796965166640599231674932895968501788118185023935404009415291555639892372197736448 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogP6) / ((1 : Rat) - (q11EdgeS003G012082P05LogY ^ 2))))) + ((q11EdgeS003G012082P05LogUp - q11EdgeS003G012082P05LogDown) / q11EdgeS003G012082P05LogDown)) + ((q11EdgeS003G012082P05LogK : Rat) * L2.hi))) = N3.frac (922034148613) 1099511627776 := root129_rup_cert (922034148613 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G012082P05LogPositive.lo = N3.frac (922034148611) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G012082P05LogPositive.hi = N3.frac (922034148613) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (922034148611 : Int) * 1099511627776 = (922034148611 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogP6) / ((1 : Rat) - (q11EdgeS003G012082P05LogY ^ 2))))) + ((q11EdgeS003G012082P05LogK : Rat) * L2.lo))) = q11EdgeS003G012082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (922034148613 : Int) * 1099511627776 = (922034148613 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082P05LogY * q11EdgeS003G012082P05LogP6) / ((1 : Rat) - (q11EdgeS003G012082P05LogY ^ 2))))) + ((q11EdgeS003G012082P05LogUp - q11EdgeS003G012082P05LogDown) / q11EdgeS003G012082P05LogDown)) + ((q11EdgeS003G012082P05LogK : Rat) * L2.hi))) = q11EdgeS003G012082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G012082P05LogValue : QI := ⟨((922034148611 : Rat) / 1099511627776), ((922034148613 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G012082P05LogValue_exact : logI q11EdgeS003G012082P05LogArgument = q11EdgeS003G012082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G012082P05LogArgument q11EdgeS003G012082P05LogK q11EdgeS003G012082P05LogPositive q11EdgeS003G012082P05LogValue q11EdgeS003G012082P05LogK_exact q11EdgeS003G012082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P05LogArgument = N3.frac (14824756730614576031541190168438688041545929) (6409064794089607489162403347122174006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6409064794089607489162403347122174006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6409064794089607489162403347122174006249999 rfl
  have hInt7 : (0 : Int) * 6409064794089607489162403347122174006250000 < (14824756730614576031541190168438688041545929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14824756730614576031541190168438688041545928 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G012082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082P05LogPositive.lo = N3.frac (922034148611) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G012082P05LogPositive.hi = N3.frac (922034148613) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G012082P05LogValue.lo = N3.frac (922034148611) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G012082P05LogValue.hi = N3.frac (922034148613) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (922034148611 : Int) * 1099511627776 = (922034148611 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G012082P05LogPositive.lo = q11EdgeS003G012082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (922034148613 : Int) * 1099511627776 = (922034148613 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G012082P05LogPositive.hi = q11EdgeS003G012082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G012082P05AtanMagnitude : Rat := ((3796090268913487646173 : Rat) / 643782106675000000000)
def q11EdgeS003G012082P05AtanReduced : Rat := ((643782106675000000000 : Rat) / 3796090268913487646173)
def q11EdgeS003G012082P05AtanRatio : Rat := ((-1220961842213487646173 : Rat) / 15828143182328950584692)
def q11EdgeS003G012082P05AtanDown : Rat := ((-42407429827 : Rat) / 549755813888)
def q11EdgeS003G012082P05AtanUp : Rat := ((-84814859653 : Rat) / 1099511627776)
def q11EdgeS003G012082P05AtanIndex : Nat := 1
theorem q11EdgeS003G012082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G012082P05AtanArgument = q11EdgeS003G012082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G012082P05AtanArgument = N3.frac (3796090268913487646173) (643782106675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (643782106675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643782106674999999999 rfl
  have hInt5 : (0 : Int) * 643782106675000000000 ≤ (3796090268913487646173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3796090268913487646173 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G012082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G012082P05AtanMagnitude = N3.frac (3796090268913487646173) (643782106675000000000) := rfl
  have hInt8 : (643782106675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (643782106675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3796090268913487646173 : Int) * 643782106675000000000 = (3796090268913487646173 : Int) * 643782106675000000000 := rfl
  have hBridge11 : q11EdgeS003G012082P05AtanArgument = q11EdgeS003G012082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G012082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G012082P05AtanMagnitude = q11EdgeS003G012082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G012082P05AtanMagnitude = N3.frac (3796090268913487646173) (643782106675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (643782106675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643782106674999999999 rfl
  have hInt5 : (1 : Int) * 643782106675000000000 < (3796090268913487646173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3152308162238487646172 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G012082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (643782106675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3796090268913487646173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3796090268913487646173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 643782106675000000000 * (3796090268913487646173 : Int) = (643782106675000000000 : Int) * 1 * (3796090268913487646173 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G012082P05AtanMagnitude) = N3.frac (643782106675000000000) (3796090268913487646173) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G012082P05AtanReduced = N3.frac (643782106675000000000) (3796090268913487646173) := rfl
  have hInt14 : (3796090268913487646173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3796090268913487646173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (643782106675000000000 : Int) * 3796090268913487646173 = (643782106675000000000 : Int) * 3796090268913487646173 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G012082P05AtanMagnitude) = q11EdgeS003G012082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G012082P05AtanIndex_exact : atIdx q11EdgeS003G012082P05AtanReduced = q11EdgeS003G012082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G012082P05AtanReduced = N3.frac (643782106675000000000) (3796090268913487646173) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3796090268913487646173 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3796090268913487646172 rfl
  have hInt12 : (1 : Int) * 3796090268913487646173 ≤ (643782106675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1354166584486512353827 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G012082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3796090268913487646173 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3796090268913487646172 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (643782106675000000000 : Int) * 8 < (3 : Int) * 3796090268913487646173 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6238013953340462938518 rfl
  have hBridge25 : q11EdgeS003G012082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G012082P05AtanIndex]
theorem q11EdgeS003G012082P05AtanRatio_exact : (q11EdgeS003G012082P05AtanReduced - (q11EdgeS003G012082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G012082P05AtanReduced * ((q11EdgeS003G012082P05AtanIndex : Rat) / 4)) = q11EdgeS003G012082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G012082P05AtanReduced = N3.frac (643782106675000000000) (3796090268913487646173) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G012082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G012082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G012082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G012082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3796090268913487646173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15184361075653950584692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((643782106675000000000 : Int) * 4 - (1 : Int) * 3796090268913487646173) * (15184361075653950584692 : Int) = (-1220961842213487646173 : Int) * 3796090268913487646173 * 4 := rfl
  have hBridge16 : (q11EdgeS003G012082P05AtanReduced - ((q11EdgeS003G012082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1220961842213487646173) (15184361075653950584692) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3796090268913487646173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3796090268913487646173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (643782106675000000000 : Int) * (1 : Int) * (3796090268913487646173 : Int) = (160945526668750000000 : Int) * 3796090268913487646173 * 4 := rfl
  have hBridge22 : (q11EdgeS003G012082P05AtanReduced * ((q11EdgeS003G012082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (160945526668750000000) (3796090268913487646173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3796090268913487646173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3796090268913487646173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3796090268913487646173 + (160945526668750000000 : Int) * 1) * (3796090268913487646173 : Int) = (3957035795582237646173 : Int) * 1 * 3796090268913487646173 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G012082P05AtanReduced * ((q11EdgeS003G012082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3957035795582237646173) (3796090268913487646173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15184361075653950584692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3796090268913487646173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15828143182328950584692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3957035795582237646173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1220961842213487646173 : Int) * 3796090268913487646173 * (15828143182328950584692 : Int) = (-1220961842213487646173 : Int) * 15184361075653950584692 * (3957035795582237646173 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G012082P05AtanReduced - ((q11EdgeS003G012082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082P05AtanReduced * ((q11EdgeS003G012082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1220961842213487646173) (15828143182328950584692) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G012082P05AtanRatio = N3.frac (-1220961842213487646173) (15828143182328950584692) := rfl
  have hInt35 : (15828143182328950584692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15828143182328950584692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1220961842213487646173 : Int) * 15828143182328950584692 = (-1220961842213487646173 : Int) * 15828143182328950584692 := rfl
  have hBridge38 : ((q11EdgeS003G012082P05AtanReduced - ((q11EdgeS003G012082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082P05AtanReduced * ((q11EdgeS003G012082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G012082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G012082P05AtanDown_exact : rdn q11EdgeS003G012082P05AtanRatio = q11EdgeS003G012082P05AtanDown := by
  have hBridge1 : q11EdgeS003G012082P05AtanRatio = N3.frac (-1220961842213487646173) (15828143182328950584692) := rfl
  have hInt2 : 0 < (15828143182328950584692 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-84814859654 : Int) * 15828143182328950584692 ≤ (-1220961842213487646173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8111403956011253915320 rfl
  have hInt4 : (-1220961842213487646173 : Int) * 1099511627776 < ((-84814859654 : Int)+1) * 15828143182328950584692 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7716739226317696669371 rfl
  have hBridge5 : (rdn q11EdgeS003G012082P05AtanRatio) = N3.frac (-84814859654) 1099511627776 := root129_rdn_cert (-84814859654 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082P05AtanDown = N3.frac (-42407429827) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-84814859654 : Int) * 549755813888 = (-42407429827 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G012082P05AtanRatio) = q11EdgeS003G012082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G012082P05AtanUp_exact : rup q11EdgeS003G012082P05AtanRatio = q11EdgeS003G012082P05AtanUp := by
  have hBridge1 : q11EdgeS003G012082P05AtanRatio = N3.frac (-1220961842213487646173) (15828143182328950584692) := rfl
  have hInt2 : 0 < (15828143182328950584692 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-84814859653 : Int)-1) * 15828143182328950584692 < (-1220961842213487646173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8111403956011253915319 rfl
  have hInt4 : (-1220961842213487646173 : Int) * 1099511627776 ≤ (-84814859653 : Int) * 15828143182328950584692 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7716739226317696669372 rfl
  have hBridge5 : (rup q11EdgeS003G012082P05AtanRatio) = N3.frac (-84814859653) 1099511627776 := root129_rup_cert (-84814859653 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082P05AtanUp = N3.frac (-84814859653) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-84814859653 : Int) * 1099511627776 = (-84814859653 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G012082P05AtanRatio) = q11EdgeS003G012082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G012082P05AtanH0 : Rat := ((1245788495938993530899217428917376402339175083994958416063454371326309034935285352435997563931939749748641469493457583051 : Rat) / (495 * 2 ^ 390))
def q11EdgeS003G012082P05AtanH1 : Rat := ((1371816023990900184079582130048421827876476647935563268061619262942346400642882756399514459745101 : Rat) / (495 * 2 ^ 312))
def q11EdgeS003G012082P05AtanH2 : Rat := ((2721528684274405767302788210159515336438514915932375619239568110128716891 : Rat) / (495 * 2 ^ 234))
def q11EdgeS003G012082P05AtanH3 : Rat := ((9001393321575119795067440194078657012320618093295 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G012082P05AtanH4 : Rat := ((3308360492999442867192623 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G012082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082P05AtanP1 : Rat := ((1798390104531929249929 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G012082P05AtanP2 : Rat := ((3234206968078363414483861332162028546505041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G012082P05AtanP3 : Rat := ((5816365807400341947768495585028724755692764089151776553547392089 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G012082P05AtanP4 : Rat := ((10460094712366640026326093712777959908258762203552174482634107415831760234055838411681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G012082P05AtanP5 : Rat := ((18811330823186922177610632239682089290519848795080381268627982021469344927682548303947280012652701042020649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G012082P05AtanP6 : Rat := ((33830111205495831681377189020326144410784836194370708498101130158385009392927976345169931180013600109930508220115416533099783921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G012082P05AtanH6_exact : hsum (-q11EdgeS003G012082P05AtanDown ^ 2) 6 0 = q11EdgeS003G012082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G012082P05AtanDown = N3.frac (-42407429827) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42407429827 : Int) * (-42407429827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1798390104531929249929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanDown) = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P05AtanDown ^ 2) = (q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanDown) := pow_two q11EdgeS003G012082P05AtanDown
  have hBridge8 : (q11EdgeS003G012082P05AtanDown ^ 2) = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P05AtanDown ^ 2)) = N3.frac (-1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G012082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G012082P05AtanH5_exact : hsum (-q11EdgeS003G012082P05AtanDown ^ 2) 5 1 = q11EdgeS003G012082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G012082P05AtanDown = N3.frac (-42407429827) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42407429827 : Int) * (-42407429827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1798390104531929249929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanDown) = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P05AtanDown ^ 2) = (q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanDown) := pow_two q11EdgeS003G012082P05AtanDown
  have hBridge8 : (q11EdgeS003G012082P05AtanDown ^ 2) = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P05AtanDown ^ 2)) = N3.frac (-1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1798390104531929249929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P05AtanDown ^ 2)) * q11EdgeS003G012082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082P05AtanDown ^ 2)) * q11EdgeS003G012082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082P05AtanDown ^ 2)) * q11EdgeS003G012082P05AtanH6)) = q11EdgeS003G012082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P05AtanDown ^ 2) 5 0 q11EdgeS003G012082P05AtanH6 q11EdgeS003G012082P05AtanH5 q11EdgeS003G012082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d5582139aaf79db6 : q11EdgeS003G012082P05AtanH4 = N3.frac (3308360492999442867192623) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G012082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P05AtanH4_exact : hsum (-q11EdgeS003G012082P05AtanDown ^ 2) 4 2 = q11EdgeS003G012082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G012082P05AtanDown = N3.frac (-42407429827) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42407429827 : Int) * (-42407429827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1798390104531929249929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanDown) = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P05AtanDown ^ 2) = (q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanDown) := pow_two q11EdgeS003G012082P05AtanDown
  have hBridge8 : (q11EdgeS003G012082P05AtanDown ^ 2) = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P05AtanDown ^ 2)) = N3.frac (-1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P05AtanH4 = N3.frac (3308360492999442867192623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d5582139aaf79db6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1798390104531929249929 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1798390104531929249929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P05AtanDown ^ 2)) * q11EdgeS003G012082P05AtanH5) = N3.frac (-1798390104531929249929) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1798390104531929249929 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3308360492999442867192623 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082P05AtanDown ^ 2)) * q11EdgeS003G012082P05AtanH5)) = N3.frac (3308360492999442867192623) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3308360492999442867192623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3308360492999442867192623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082P05AtanDown ^ 2)) * q11EdgeS003G012082P05AtanH5)) = q11EdgeS003G012082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P05AtanDown ^ 2) 4 1 q11EdgeS003G012082P05AtanH5 q11EdgeS003G012082P05AtanH4 q11EdgeS003G012082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_895dac4a3e2d4df8 : q11EdgeS003G012082P05AtanH3 = N3.frac (9001393321575119795067440194078657012320618093295) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G012082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P05AtanH3_exact : hsum (-q11EdgeS003G012082P05AtanDown ^ 2) 3 3 = q11EdgeS003G012082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G012082P05AtanDown = N3.frac (-42407429827) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42407429827 : Int) * (-42407429827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1798390104531929249929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanDown) = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P05AtanDown ^ 2) = (q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanDown) := pow_two q11EdgeS003G012082P05AtanDown
  have hBridge8 : (q11EdgeS003G012082P05AtanDown ^ 2) = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P05AtanDown ^ 2)) = N3.frac (-1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P05AtanH3 = N3.frac (9001393321575119795067440194078657012320618093295) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_895dac4a3e2d4df8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P05AtanH4 = N3.frac (3308360492999442867192623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d5582139aaf79db6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1798390104531929249929 : Int) * (3308360492999442867192623 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5949722772834573045408529764763453114352073767 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P05AtanDown ^ 2)) * q11EdgeS003G012082P05AtanH4) = N3.frac (-5949722772834573045408529764763453114352073767) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5949722772834573045408529764763453114352073767 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9001393321575119795067440194078657012320618093295 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082P05AtanDown ^ 2)) * q11EdgeS003G012082P05AtanH4)) = N3.frac (9001393321575119795067440194078657012320618093295) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9001393321575119795067440194078657012320618093295 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9001393321575119795067440194078657012320618093295 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082P05AtanDown ^ 2)) * q11EdgeS003G012082P05AtanH4)) = q11EdgeS003G012082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P05AtanDown ^ 2) 3 2 q11EdgeS003G012082P05AtanH4 q11EdgeS003G012082P05AtanH3 q11EdgeS003G012082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0e427f2eb942a829 : q11EdgeS003G012082P05AtanH2 = N3.frac (2721528684274405767302788210159515336438514915932375619239568110128716891) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G012082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P05AtanH2_exact : hsum (-q11EdgeS003G012082P05AtanDown ^ 2) 2 4 = q11EdgeS003G012082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G012082P05AtanDown = N3.frac (-42407429827) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42407429827 : Int) * (-42407429827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1798390104531929249929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanDown) = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P05AtanDown ^ 2) = (q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanDown) := pow_two q11EdgeS003G012082P05AtanDown
  have hBridge8 : (q11EdgeS003G012082P05AtanDown ^ 2) = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P05AtanDown ^ 2)) = N3.frac (-1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P05AtanH2 = N3.frac (2721528684274405767302788210159515336438514915932375619239568110128716891) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0e427f2eb942a829
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P05AtanH3 = N3.frac (9001393321575119795067440194078657012320618093295) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_895dac4a3e2d4df8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1798390104531929249929 : Int) * (9001393321575119795067440194078657012320618093295 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-2312573810931498504275022260437348546424847409419491320958296499160865 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P05AtanDown ^ 2)) * q11EdgeS003G012082P05AtanH3) = N3.frac (-2312573810931498504275022260437348546424847409419491320958296499160865) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-2312573810931498504275022260437348546424847409419491320958296499160865 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2721528684274405767302788210159515336438514915932375619239568110128716891 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082P05AtanDown ^ 2)) * q11EdgeS003G012082P05AtanH3)) = N3.frac (2721528684274405767302788210159515336438514915932375619239568110128716891) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2721528684274405767302788210159515336438514915932375619239568110128716891 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2721528684274405767302788210159515336438514915932375619239568110128716891 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082P05AtanDown ^ 2)) * q11EdgeS003G012082P05AtanH3)) = q11EdgeS003G012082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P05AtanDown ^ 2) 2 3 q11EdgeS003G012082P05AtanH3 q11EdgeS003G012082P05AtanH2 q11EdgeS003G012082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ac88cfcaa0c6dfb1 : q11EdgeS003G012082P05AtanH1 = N3.frac (1371816023990900184079582130048421827876476647935563268061619262942346400642882756399514459745101) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G012082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P05AtanH1_exact : hsum (-q11EdgeS003G012082P05AtanDown ^ 2) 1 5 = q11EdgeS003G012082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G012082P05AtanDown = N3.frac (-42407429827) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42407429827 : Int) * (-42407429827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1798390104531929249929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanDown) = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P05AtanDown ^ 2) = (q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanDown) := pow_two q11EdgeS003G012082P05AtanDown
  have hBridge8 : (q11EdgeS003G012082P05AtanDown ^ 2) = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P05AtanDown ^ 2)) = N3.frac (-1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P05AtanH1 = N3.frac (1371816023990900184079582130048421827876476647935563268061619262942346400642882756399514459745101) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ac88cfcaa0c6dfb1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P05AtanH2 = N3.frac (2721528684274405767302788210159515336438514915932375619239568110128716891) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0e427f2eb942a829
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1798390104531929249929 : Int) * (2721528684274405767302788210159515336438514915932375619239568110128716891 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-4894370254998892464084204006172308488547751239623087568309898349318656989170723107472822850739 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P05AtanDown ^ 2)) * q11EdgeS003G012082P05AtanH2) = N3.frac (-4894370254998892464084204006172308488547751239623087568309898349318656989170723107472822850739) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-4894370254998892464084204006172308488547751239623087568309898349318656989170723107472822850739 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1371816023990900184079582130048421827876476647935563268061619262942346400642882756399514459745101 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082P05AtanDown ^ 2)) * q11EdgeS003G012082P05AtanH2)) = N3.frac (1371816023990900184079582130048421827876476647935563268061619262942346400642882756399514459745101) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1371816023990900184079582130048421827876476647935563268061619262942346400642882756399514459745101 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1371816023990900184079582130048421827876476647935563268061619262942346400642882756399514459745101 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082P05AtanDown ^ 2)) * q11EdgeS003G012082P05AtanH2)) = q11EdgeS003G012082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P05AtanDown ^ 2) 1 4 q11EdgeS003G012082P05AtanH2 q11EdgeS003G012082P05AtanH1 q11EdgeS003G012082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3930e4caf4ee2d53 : q11EdgeS003G012082P05AtanH0 = N3.frac (1245788495938993530899217428917376402339175083994958416063454371326309034935285352435997563931939749748641469493457583051) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G012082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P05AtanH0_exact : hsum (-q11EdgeS003G012082P05AtanDown ^ 2) 0 6 = q11EdgeS003G012082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G012082P05AtanDown = N3.frac (-42407429827) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42407429827 : Int) * (-42407429827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1798390104531929249929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanDown) = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P05AtanDown ^ 2) = (q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanDown) := pow_two q11EdgeS003G012082P05AtanDown
  have hBridge8 : (q11EdgeS003G012082P05AtanDown ^ 2) = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P05AtanDown ^ 2)) = N3.frac (-1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P05AtanH0 = N3.frac (1245788495938993530899217428917376402339175083994958416063454371326309034935285352435997563931939749748641469493457583051) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3930e4caf4ee2d53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P05AtanH1 = N3.frac (1371816023990900184079582130048421827876476647935563268061619262942346400642882756399514459745101) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ac88cfcaa0c6dfb1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1798390104531929249929 : Int) * (1371816023990900184079582130048421827876476647935563268061619262942346400642882756399514459745101 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-2467060362783570545782561455173283005751056093386934377147563720195430785746279733606391022814377752112505239462347829 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P05AtanDown ^ 2)) * q11EdgeS003G012082P05AtanH1) = N3.frac (-2467060362783570545782561455173283005751056093386934377147563720195430785746279733606391022814377752112505239462347829) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-2467060362783570545782561455173283005751056093386934377147563720195430785746279733606391022814377752112505239462347829 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1245788495938993530899217428917376402339175083994958416063454371326309034935285352435997563931939749748641469493457583051 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082P05AtanDown ^ 2)) * q11EdgeS003G012082P05AtanH1)) = N3.frac (1245788495938993530899217428917376402339175083994958416063454371326309034935285352435997563931939749748641469493457583051) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1245788495938993530899217428917376402339175083994958416063454371326309034935285352435997563931939749748641469493457583051 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1245788495938993530899217428917376402339175083994958416063454371326309034935285352435997563931939749748641469493457583051 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082P05AtanDown ^ 2)) * q11EdgeS003G012082P05AtanH1)) = q11EdgeS003G012082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P05AtanDown ^ 2) 0 5 q11EdgeS003G012082P05AtanH1 q11EdgeS003G012082P05AtanH0 q11EdgeS003G012082P05AtanH1_exact hBridge33
theorem q11EdgeS003G012082P05AtanP0_exact : (q11EdgeS003G012082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G012082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G012082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5cdf2f6049275094 : q11EdgeS003G012082P05AtanP1 = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G012082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P05AtanP1_exact : (q11EdgeS003G012082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G012082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G012082P05AtanP1 = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5cdf2f6049275094
  have hBridge2 : q11EdgeS003G012082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082P05AtanDown = N3.frac (-42407429827) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42407429827 : Int) * (-42407429827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1798390104531929249929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanDown) = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P05AtanDown ^ 2) = (q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanDown) := pow_two q11EdgeS003G012082P05AtanDown
  have hBridge10 : (q11EdgeS003G012082P05AtanDown ^ 2) = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1798390104531929249929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1798390104531929249929 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P05AtanP0 * (q11EdgeS003G012082P05AtanDown ^ 2)) = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1798390104531929249929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1798390104531929249929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P05AtanP0 * (q11EdgeS003G012082P05AtanDown ^ 2)) = q11EdgeS003G012082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P05AtanDown ^ 2) 0 q11EdgeS003G012082P05AtanP0 q11EdgeS003G012082P05AtanP1 q11EdgeS003G012082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_97195b40a1080558 : q11EdgeS003G012082P05AtanP2 = N3.frac (3234206968078363414483861332162028546505041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G012082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P05AtanP2_exact : (q11EdgeS003G012082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G012082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G012082P05AtanP2 = N3.frac (3234206968078363414483861332162028546505041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_97195b40a1080558
  have hBridge2 : q11EdgeS003G012082P05AtanP1 = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5cdf2f6049275094
  have hBridge3 : q11EdgeS003G012082P05AtanDown = N3.frac (-42407429827) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42407429827 : Int) * (-42407429827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1798390104531929249929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanDown) = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P05AtanDown ^ 2) = (q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanDown) := pow_two q11EdgeS003G012082P05AtanDown
  have hBridge10 : (q11EdgeS003G012082P05AtanDown ^ 2) = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1798390104531929249929 : Int) * (1798390104531929249929 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3234206968078363414483861332162028546505041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P05AtanP1 * (q11EdgeS003G012082P05AtanDown ^ 2)) = N3.frac (3234206968078363414483861332162028546505041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3234206968078363414483861332162028546505041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3234206968078363414483861332162028546505041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P05AtanP1 * (q11EdgeS003G012082P05AtanDown ^ 2)) = q11EdgeS003G012082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P05AtanDown ^ 2) 1 q11EdgeS003G012082P05AtanP1 q11EdgeS003G012082P05AtanP2 q11EdgeS003G012082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_aabf37c9f335896a : q11EdgeS003G012082P05AtanP3 = N3.frac (5816365807400341947768495585028724755692764089151776553547392089) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G012082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P05AtanP3_exact : (q11EdgeS003G012082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G012082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G012082P05AtanP3 = N3.frac (5816365807400341947768495585028724755692764089151776553547392089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_aabf37c9f335896a
  have hBridge2 : q11EdgeS003G012082P05AtanP2 = N3.frac (3234206968078363414483861332162028546505041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_97195b40a1080558
  have hBridge3 : q11EdgeS003G012082P05AtanDown = N3.frac (-42407429827) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42407429827 : Int) * (-42407429827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1798390104531929249929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanDown) = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P05AtanDown ^ 2) = (q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanDown) := pow_two q11EdgeS003G012082P05AtanDown
  have hBridge10 : (q11EdgeS003G012082P05AtanDown ^ 2) = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3234206968078363414483861332162028546505041 : Int) * (1798390104531929249929 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5816365807400341947768495585028724755692764089151776553547392089 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P05AtanP2 * (q11EdgeS003G012082P05AtanDown ^ 2)) = N3.frac (5816365807400341947768495585028724755692764089151776553547392089) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5816365807400341947768495585028724755692764089151776553547392089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5816365807400341947768495585028724755692764089151776553547392089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P05AtanP2 * (q11EdgeS003G012082P05AtanDown ^ 2)) = q11EdgeS003G012082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P05AtanDown ^ 2) 2 q11EdgeS003G012082P05AtanP2 q11EdgeS003G012082P05AtanP3 q11EdgeS003G012082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b656a5f9ee39b002 : q11EdgeS003G012082P05AtanP4 = N3.frac (10460094712366640026326093712777959908258762203552174482634107415831760234055838411681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G012082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P05AtanP4_exact : (q11EdgeS003G012082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G012082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G012082P05AtanP4 = N3.frac (10460094712366640026326093712777959908258762203552174482634107415831760234055838411681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b656a5f9ee39b002
  have hBridge2 : q11EdgeS003G012082P05AtanP3 = N3.frac (5816365807400341947768495585028724755692764089151776553547392089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_aabf37c9f335896a
  have hBridge3 : q11EdgeS003G012082P05AtanDown = N3.frac (-42407429827) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42407429827 : Int) * (-42407429827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1798390104531929249929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanDown) = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P05AtanDown ^ 2) = (q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanDown) := pow_two q11EdgeS003G012082P05AtanDown
  have hBridge10 : (q11EdgeS003G012082P05AtanDown ^ 2) = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5816365807400341947768495585028724755692764089151776553547392089 : Int) * (1798390104531929249929 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (10460094712366640026326093712777959908258762203552174482634107415831760234055838411681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P05AtanP3 * (q11EdgeS003G012082P05AtanDown ^ 2)) = N3.frac (10460094712366640026326093712777959908258762203552174482634107415831760234055838411681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10460094712366640026326093712777959908258762203552174482634107415831760234055838411681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (10460094712366640026326093712777959908258762203552174482634107415831760234055838411681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P05AtanP3 * (q11EdgeS003G012082P05AtanDown ^ 2)) = q11EdgeS003G012082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P05AtanDown ^ 2) 3 q11EdgeS003G012082P05AtanP3 q11EdgeS003G012082P05AtanP4 q11EdgeS003G012082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e68b7dd23d4d3f67 : q11EdgeS003G012082P05AtanP5 = N3.frac (18811330823186922177610632239682089290519848795080381268627982021469344927682548303947280012652701042020649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G012082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P05AtanP5_exact : (q11EdgeS003G012082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G012082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G012082P05AtanP5 = N3.frac (18811330823186922177610632239682089290519848795080381268627982021469344927682548303947280012652701042020649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e68b7dd23d4d3f67
  have hBridge2 : q11EdgeS003G012082P05AtanP4 = N3.frac (10460094712366640026326093712777959908258762203552174482634107415831760234055838411681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b656a5f9ee39b002
  have hBridge3 : q11EdgeS003G012082P05AtanDown = N3.frac (-42407429827) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42407429827 : Int) * (-42407429827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1798390104531929249929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanDown) = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P05AtanDown ^ 2) = (q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanDown) := pow_two q11EdgeS003G012082P05AtanDown
  have hBridge10 : (q11EdgeS003G012082P05AtanDown ^ 2) = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10460094712366640026326093712777959908258762203552174482634107415831760234055838411681 : Int) * (1798390104531929249929 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (18811330823186922177610632239682089290519848795080381268627982021469344927682548303947280012652701042020649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P05AtanP4 * (q11EdgeS003G012082P05AtanDown ^ 2)) = N3.frac (18811330823186922177610632239682089290519848795080381268627982021469344927682548303947280012652701042020649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18811330823186922177610632239682089290519848795080381268627982021469344927682548303947280012652701042020649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (18811330823186922177610632239682089290519848795080381268627982021469344927682548303947280012652701042020649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P05AtanP4 * (q11EdgeS003G012082P05AtanDown ^ 2)) = q11EdgeS003G012082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P05AtanDown ^ 2) 4 q11EdgeS003G012082P05AtanP4 q11EdgeS003G012082P05AtanP5 q11EdgeS003G012082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b735d4beeb5a9aab : q11EdgeS003G012082P05AtanP6 = N3.frac (33830111205495831681377189020326144410784836194370708498101130158385009392927976345169931180013600109930508220115416533099783921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G012082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P05AtanP6_exact : (q11EdgeS003G012082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G012082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G012082P05AtanP6 = N3.frac (33830111205495831681377189020326144410784836194370708498101130158385009392927976345169931180013600109930508220115416533099783921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b735d4beeb5a9aab
  have hBridge2 : q11EdgeS003G012082P05AtanP5 = N3.frac (18811330823186922177610632239682089290519848795080381268627982021469344927682548303947280012652701042020649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e68b7dd23d4d3f67
  have hBridge3 : q11EdgeS003G012082P05AtanDown = N3.frac (-42407429827) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42407429827 : Int) * (-42407429827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1798390104531929249929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanDown) = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P05AtanDown ^ 2) = (q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanDown) := pow_two q11EdgeS003G012082P05AtanDown
  have hBridge10 : (q11EdgeS003G012082P05AtanDown ^ 2) = N3.frac (1798390104531929249929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18811330823186922177610632239682089290519848795080381268627982021469344927682548303947280012652701042020649 : Int) * (1798390104531929249929 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (33830111205495831681377189020326144410784836194370708498101130158385009392927976345169931180013600109930508220115416533099783921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P05AtanP5 * (q11EdgeS003G012082P05AtanDown ^ 2)) = N3.frac (33830111205495831681377189020326144410784836194370708498101130158385009392927976345169931180013600109930508220115416533099783921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33830111205495831681377189020326144410784836194370708498101130158385009392927976345169931180013600109930508220115416533099783921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (33830111205495831681377189020326144410784836194370708498101130158385009392927976345169931180013600109930508220115416533099783921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P05AtanP5 * (q11EdgeS003G012082P05AtanDown ^ 2)) = q11EdgeS003G012082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P05AtanDown ^ 2) 5 q11EdgeS003G012082P05AtanP5 q11EdgeS003G012082P05AtanP6 q11EdgeS003G012082P05AtanP5_exact hBridge19
def q11EdgeS003G012082P05AtanSeries : QI := ⟨((-207572244939007111301843344570597751441449697610082894495882036938786240907480539395273531221391442368356126573998054372117449862218894302193535657001966909 : Rat) / (6435 * 2 ^ 507)), ((-207572244936553487396584736505590565953352699903583753841724227704888387443821495364307900893970930072772854075409262502708315143930947354909113991172104899 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS003G012082P05AtanShifted : QI := ⟨((43196266948631152958387443479548264043438235850760073855006129075840960970336816236103479426022275794208838815117212256923185503415386986578058292391405968111912689477971 : Rat) / (613689422607421875 * 2 ^ 507)), ((43196266948865148768958261504835031407852634605401135103170631856265780599554177581309976360747628746242432595432877820671852210096860175537386543807926255730581368067757 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS003G012082P05AtanPositive : QI := ⟨((360706024109667512537769009488911453959917887400945240418030929365006142429615424340575590528550071998154135938290843831292245436731615260551895194100397965521597059180883 : Rat) / (613689422607421875 * 2 ^ 507)), ((360706024109901508349625488437160359564904483158704319277554934804506103777602620888034200560190957223178076584092177928443375266726128553084484739820676340560808283854509 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS003G012082P05AtanValue : QI := ⟨((1542399168529 : Rat) / 1099511627776), ((1542399168531 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_10b6d120325bb221 : q11EdgeS003G012082P05AtanSeries.lo = N3.frac (-207572244939007111301843344570597751441449697610082894495882036938786240907480539395273531221391442368356126573998054372117449862218894302193535657001966909) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G012082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_810759b0d5609d3f : q11EdgeS003G012082P05AtanSeries.hi = N3.frac (-207572244936553487396584736505590565953352699903583753841724227704888387443821495364307900893970930072772854075409262502708315143930947354909113991172104899) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G012082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P05AtanSeries_exact : atser q11EdgeS003G012082P05AtanRatio = q11EdgeS003G012082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G012082P05AtanRatio q11EdgeS003G012082P05AtanDown q11EdgeS003G012082P05AtanUp q11EdgeS003G012082P05AtanH0 q11EdgeS003G012082P05AtanP6 q11EdgeS003G012082P05AtanSeries
    q11EdgeS003G012082P05AtanDown_exact q11EdgeS003G012082P05AtanUp_exact q11EdgeS003G012082P05AtanH0_exact q11EdgeS003G012082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P05AtanDown = N3.frac (-42407429827) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G012082P05AtanUp = N3.frac (-84814859653) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G012082P05AtanH0 = N3.frac (1245788495938993530899217428917376402339175083994958416063454371326309034935285352435997563931939749748641469493457583051) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3930e4caf4ee2d53
  have hBridge7 : q11EdgeS003G012082P05AtanP6 = N3.frac (33830111205495831681377189020326144410784836194370708498101130158385009392927976345169931180013600109930508220115416533099783921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b735d4beeb5a9aab
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-42407429827 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42407429826 rfl
  have hBridge11 : q11EdgeS003G012082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-42407429827 : Int) * (1245788495938993530899217428917376402339175083994958416063454371326309034935285352435997563931939749748641469493457583051 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (-52830688220816742634615519326029000363144286027583029850994010831236851317934205069650530201186681141457454006125963688836307062177 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanH0) = N3.frac (-52830688220816742634615519326029000363144286027583029850994010831236851317934205069650530201186681141457454006125963688836307062177) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G012082P05AtanDown) = N3.frac (42407429827) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-42407429827) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (42407429827 : Int) * (33830111205495831681377189020326144410784836194370708498101130158385009392927976345169931180013600109930508220115416533099783921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1434648066986670858769006566097995845753826202908465553057496239941105681479329026922909786906846051567517513190991196468304709418670411667 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G012082P05AtanDown) * q11EdgeS003G012082P05AtanP6) = N3.frac (1434648066986670858769006566097995845753826202908465553057496239941105681479329026922909786906846051567517513190991196468304709418670411667) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1434648066986670858769006566097995845753826202908465553057496239941105681479329026922909786906846051567517513190991196468304709418670411667 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1434648066986670858769006566097995845753826202908465553057496239941105681479329026922909786906846051567517513190991196468304709418670411667 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G012082P05AtanDown) * q11EdgeS003G012082P05AtanP6) / (13 : Rat)) = N3.frac (1434648066986670858769006566097995845753826202908465553057496239941105681479329026922909786906846051567517513190991196468304709418670411667) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-52830688220816742634615519326029000363144286027583029850994010831236851317934205069650530201186681141457454006125963688836307062177 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1434648066986670858769006566097995845753826202908465553057496239941105681479329026922909786906846051567517513190991196468304709418670411667 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-207572244939007111301843344570597751441449697610082894495882036938786240907480539395273531221391442368356126573998054372117449862218894302193535657001966909 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanH0) - (((-q11EdgeS003G012082P05AtanDown) * q11EdgeS003G012082P05AtanP6) / (13 : Rat))) = N3.frac (-207572244939007111301843344570597751441449697610082894495882036938786240907480539395273531221391442368356126573998054372117449862218894302193535657001966909) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-52830688220816742634615519326029000363144286027583029850994010831236851317934205069650530201186681141457454006125963688836307062177 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1434648066986670858769006566097995845753826202908465553057496239941105681479329026922909786906846051567517513190991196468304709418670411667 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-207572244939005691000257027766447570124949260594195598207941157557888713986202997700648866685654788687667088796407002529779390780934390680531211173294416579 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanH0) + (((-q11EdgeS003G012082P05AtanDown) * q11EdgeS003G012082P05AtanP6) / (13 : Rat))) = N3.frac (-207572244939005691000257027766447570124949260594195598207941157557888713986202997700648866685654788687667088796407002529779390780934390680531211173294416579) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-84814859653 : Int) * 549755813888 - (-42407429827 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G012082P05AtanUp - q11EdgeS003G012082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-207572244939005691000257027766447570124949260594195598207941157557888713986202997700648866685654788687667088796407002529779390780934390680531211173294416579 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-207572244936553487396584736505590565953352699903583753841724227704888387443821495364307900893970930072772854075409262502708315143930947354909113991172104899 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanH0) + (((-q11EdgeS003G012082P05AtanDown) * q11EdgeS003G012082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G012082P05AtanUp - q11EdgeS003G012082P05AtanDown)) = N3.frac (-207572244936553487396584736505590565953352699903583753841724227704888387443821495364307900893970930072772854075409262502708315143930947354909113991172104899) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G012082P05AtanSeries.lo = N3.frac (-207572244939007111301843344570597751441449697610082894495882036938786240907480539395273531221391442368356126573998054372117449862218894302193535657001966909) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_10b6d120325bb221
  have hBridge53 : q11EdgeS003G012082P05AtanSeries.hi = N3.frac (-207572244936553487396584736505590565953352699903583753841724227704888387443821495364307900893970930072772854075409262502708315143930947354909113991172104899) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_810759b0d5609d3f
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-207572244939007111301843344570597751441449697610082894495882036938786240907480539395273531221391442368356126573998054372117449862218894302193535657001966909 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-207572244939007111301843344570597751441449697610082894495882036938786240907480539395273531221391442368356126573998054372117449862218894302193535657001966909 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanH0) - (((-q11EdgeS003G012082P05AtanDown) * q11EdgeS003G012082P05AtanP6) / (13 : Rat))) = q11EdgeS003G012082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-207572244936553487396584736505590565953352699903583753841724227704888387443821495364307900893970930072772854075409262502708315143930947354909113991172104899 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-207572244936553487396584736505590565953352699903583753841724227704888387443821495364307900893970930072772854075409262502708315143930947354909113991172104899 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G012082P05AtanDown * q11EdgeS003G012082P05AtanH0) + (((-q11EdgeS003G012082P05AtanDown) * q11EdgeS003G012082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G012082P05AtanUp - q11EdgeS003G012082P05AtanDown)) = q11EdgeS003G012082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c4b39369de73ff5f : q11EdgeS003G012082P05AtanShifted.lo = N3.frac (43196266948631152958387443479548264043438235850760073855006129075840960970336816236103479426022275794208838815117212256923185503415386986578058292391405968111912689477971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G012082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aafdbeaa3b441fbb : q11EdgeS003G012082P05AtanShifted.hi = N3.frac (43196266948865148768958261504835031407852634605401135103170631856265780599554177581309976360747628746242432595432877820671852210096860175537386543807926255730581368067757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G012082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P05AtanShifted_exact : atanS q11EdgeS003G012082P05AtanReduced = q11EdgeS003G012082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G012082P05AtanReduced q11EdgeS003G012082P05AtanRatio q11EdgeS003G012082P05AtanIndex q11EdgeS003G012082P05AtanSeries q11EdgeS003G012082P05AtanShifted
    q11EdgeS003G012082P05AtanIndex_exact q11EdgeS003G012082P05AtanRatio_exact q11EdgeS003G012082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G012082P05AtanSeries.lo = N3.frac (-207572244939007111301843344570597751441449697610082894495882036938786240907480539395273531221391442368356126573998054372117449862218894302193535657001966909) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_10b6d120325bb221
  have hBridge9 : q11EdgeS003G012082P05AtanSeries.hi = N3.frac (-207572244936553487396584736505590565953352699903583753841724227704888387443821495364307900893970930072772854075409262502708315143930947354909113991172104899) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_810759b0d5609d3f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-207572244939007111301843344570597751441449697610082894495882036938786240907480539395273531221391442368356126573998054372117449862218894302193535657001966909 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (43196266948631152958387443479548264043438235850760073855006129075840960970336816236103479426022275794208838815117212256923185503415386986578058292391405968111912689477971 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G012082P05AtanSeries.lo) = N3.frac (43196266948631152958387443479548264043438235850760073855006129075840960970336816236103479426022275794208838815117212256923185503415386986578058292391405968111912689477971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-207572244936553487396584736505590565953352699903583753841724227704888387443821495364307900893970930072772854075409262502708315143930947354909113991172104899 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (43196266948865148768958261504835031407852634605401135103170631856265780599554177581309976360747628746242432595432877820671852210096860175537386543807926255730581368067757 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G012082P05AtanSeries.hi) = N3.frac (43196266948865148768958261504835031407852634605401135103170631856265780599554177581309976360747628746242432595432877820671852210096860175537386543807926255730581368067757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G012082P05AtanShifted.lo = N3.frac (43196266948631152958387443479548264043438235850760073855006129075840960970336816236103479426022275794208838815117212256923185503415386986578058292391405968111912689477971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c4b39369de73ff5f
  have hBridge21 : q11EdgeS003G012082P05AtanShifted.hi = N3.frac (43196266948865148768958261504835031407852634605401135103170631856265780599554177581309976360747628746242432595432877820671852210096860175537386543807926255730581368067757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aafdbeaa3b441fbb
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (43196266948631152958387443479548264043438235850760073855006129075840960970336816236103479426022275794208838815117212256923185503415386986578058292391405968111912689477971 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (43196266948631152958387443479548264043438235850760073855006129075840960970336816236103479426022275794208838815117212256923185503415386986578058292391405968111912689477971 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G012082P05AtanSeries.lo) = q11EdgeS003G012082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (43196266948865148768958261504835031407852634605401135103170631856265780599554177581309976360747628746242432595432877820671852210096860175537386543807926255730581368067757 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (43196266948865148768958261504835031407852634605401135103170631856265780599554177581309976360747628746242432595432877820671852210096860175537386543807926255730581368067757 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G012082P05AtanSeries.hi) = q11EdgeS003G012082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G012082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1dfb351e93bd4fc5 : q11EdgeS003G012082P05AtanPositive.lo = N3.frac (360706024109667512537769009488911453959917887400945240418030929365006142429615424340575590528550071998154135938290843831292245436731615260551895194100397965521597059180883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G012082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_480783791ae8a542 : q11EdgeS003G012082P05AtanPositive.hi = N3.frac (360706024109901508349625488437160359564904483158704319277554934804506103777602620888034200560190957223178076584092177928443375266726128553084484739820676340560808283854509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G012082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P05AtanPositive_exact : atanP q11EdgeS003G012082P05AtanMagnitude = q11EdgeS003G012082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G012082P05AtanMagnitude q11EdgeS003G012082P05AtanReduced q11EdgeS003G012082P05AtanShifted q11EdgeS003G012082P05AtanPositive
    q11EdgeS003G012082P05AtanReduced_exact q11EdgeS003G012082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P05AtanMagnitude = N3.frac (3796090268913487646173) (643782106675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (643782106675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643782106674999999999 rfl
  have hInt7 : (1 : Int) * 643782106675000000000 < (3796090268913487646173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3152308162238487646172 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G012082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G012082P05AtanShifted.lo = N3.frac (43196266948631152958387443479548264043438235850760073855006129075840960970336816236103479426022275794208838815117212256923185503415386986578058292391405968111912689477971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c4b39369de73ff5f
  have hBridge24 : q11EdgeS003G012082P05AtanShifted.hi = N3.frac (43196266948865148768958261504835031407852634605401135103170631856265780599554177581309976360747628746242432595432877820671852210096860175537386543807926255730581368067757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aafdbeaa3b441fbb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (43196266948865148768958261504835031407852634605401135103170631856265780599554177581309976360747628746242432595432877820671852210096860175537386543807926255730581368067757 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (360706024109667512537769009488911453959917887400945240418030929365006142429615424340575590528550071998154135938290843831292245436731615260551895194100397965521597059180883 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082P05AtanShifted.hi) = N3.frac (360706024109667512537769009488911453959917887400945240418030929365006142429615424340575590528550071998154135938290843831292245436731615260551895194100397965521597059180883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (43196266948631152958387443479548264043438235850760073855006129075840960970336816236103479426022275794208838815117212256923185503415386986578058292391405968111912689477971 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (360706024109901508349625488437160359564904483158704319277554934804506103777602620888034200560190957223178076584092177928443375266726128553084484739820676340560808283854509 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082P05AtanShifted.lo) = N3.frac (360706024109901508349625488437160359564904483158704319277554934804506103777602620888034200560190957223178076584092177928443375266726128553084484739820676340560808283854509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G012082P05AtanPositive.lo = N3.frac (360706024109667512537769009488911453959917887400945240418030929365006142429615424340575590528550071998154135938290843831292245436731615260551895194100397965521597059180883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1dfb351e93bd4fc5
  have hBridge46 : q11EdgeS003G012082P05AtanPositive.hi = N3.frac (360706024109901508349625488437160359564904483158704319277554934804506103777602620888034200560190957223178076584092177928443375266726128553084484739820676340560808283854509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_480783791ae8a542
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (360706024109667512537769009488911453959917887400945240418030929365006142429615424340575590528550071998154135938290843831292245436731615260551895194100397965521597059180883 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (360706024109667512537769009488911453959917887400945240418030929365006142429615424340575590528550071998154135938290843831292245436731615260551895194100397965521597059180883 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082P05AtanShifted.hi) = q11EdgeS003G012082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (360706024109901508349625488437160359564904483158704319277554934804506103777602620888034200560190957223178076584092177928443375266726128553084484739820676340560808283854509 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (360706024109901508349625488437160359564904483158704319277554934804506103777602620888034200560190957223178076584092177928443375266726128553084484739820676340560808283854509 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082P05AtanShifted.lo) = q11EdgeS003G012082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G012082P05AtanValue_exact : atanI q11EdgeS003G012082P05AtanArgument = q11EdgeS003G012082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G012082P05AtanArgument q11EdgeS003G012082P05AtanMagnitude q11EdgeS003G012082P05AtanPositive q11EdgeS003G012082P05AtanValue
    q11EdgeS003G012082P05AtanMagnitude_exact q11EdgeS003G012082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P05AtanArgument = N3.frac (3796090268913487646173) (643782106675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (643782106675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643782106674999999999 rfl
  have hInt7 : (0 : Int) * 643782106675000000000 ≤ (3796090268913487646173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3796090268913487646173 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G012082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082P05AtanPositive.lo = N3.frac (360706024109667512537769009488911453959917887400945240418030929365006142429615424340575590528550071998154135938290843831292245436731615260551895194100397965521597059180883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1dfb351e93bd4fc5
  have hBridge10 : q11EdgeS003G012082P05AtanPositive.hi = N3.frac (360706024109901508349625488437160359564904483158704319277554934804506103777602620888034200560190957223178076584092177928443375266726128553084484739820676340560808283854509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_480783791ae8a542
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1542399168529 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (360706024109667512537769009488911453959917887400945240418030929365006142429615424340575590528550071998154135938290843831292245436731615260551895194100397965521597059180883 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23878647244966141837025721865084103419754620382100110829223931867320245227948993139227126680853929133456481334692671511918716890353158230383814345777907423147272551006208 rfl
  have hInt13 : (360706024109667512537769009488911453959917887400945240418030929365006142429615424340575590528550071998154135938290843831292245436731615260551895194100397965521597059180883 : Int) * 1099511627776 < ((1542399168529 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 233253537347461506277413678758519418852145911432928232924743108583102374155157461458842246416279777547036143327915349202733541970398459253724694870990092576852727448993791 rfl
  have hBridge14 : (rdn q11EdgeS003G012082P05AtanPositive.lo) = N3.frac (1542399168529) 1099511627776 := root129_rdn_cert (1542399168529 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1542399168531 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (360706024109901508349625488437160359564904483158704319277554934804506103777602620888034200560190957223178076584092177928443375266726128553084484739820676340560808283854509 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24027578639622302603616987790862545422435067444660628407337680631383282947906090417030331623381250487997369743134734452043917450978337689658955640225248891136250147241983 rfl
  have hInt17 : (360706024109901508349625488437160359564904483158704319277554934804506103777602620888034200560190957223178076584092177928443375266726128553084484739820676340560808283854509 : Int) * 1099511627776 ≤ (1542399168531 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 233104605952805345510822412832740976849465464370367715346629359819039336435200364181039041473752456192495254919473286262608341409773279794449553576542751108863749852758016 rfl
  have hBridge18 : (rup q11EdgeS003G012082P05AtanPositive.hi) = N3.frac (1542399168531) 1099511627776 := root129_rup_cert (1542399168531 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G012082P05AtanValue.lo = N3.frac (1542399168529) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G012082P05AtanValue.hi = N3.frac (1542399168531) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1542399168529 : Int) * 1099511627776 = (1542399168529 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G012082P05AtanPositive.lo) = q11EdgeS003G012082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1542399168531 : Int) * 1099511627776 = (1542399168531 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G012082P05AtanPositive.hi) = q11EdgeS003G012082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G012082P05 : EV := ⟨⟨((-17661836657 : Rat) / 34359738368), ((-565178773021 : Rat) / 1099511627776)⟩, ⟨((922034148611 : Rat) / 2199023255552), ((922034148613 : Rat) / 2199023255552)⟩, ⟨((1542399168529 : Rat) / 1099511627776), ((1542399168531 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G012082P05AtU_exact : edge q11EdgeS003G012082P05U q11EdgeS003G012082Y = q11EdgeS003G012082P05 := by
  refine q11Edge082_exact q11EdgeS003G012082P05U q11EdgeS003G012082Y q11EdgeS003G012082P05LogArgument q11EdgeS003G012082P05AtanArgument q11EdgeS003G012082P05LogValue q11EdgeS003G012082P05AtanValue q11EdgeS003G012082P05
    q11EdgeS003G012082P05LogArgument_exact q11EdgeS003G012082P05AtanArgument_exact q11EdgeS003G012082P05LogValue_exact q11EdgeS003G012082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P05U = N3.frac (3796090268913487646173) (2531613081434366322500) := rfl
  have hBridge5 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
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
  have hInt17 : 0 < (2531613081434366322500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2531613081434366322499 rfl
  have hInt18 : (0 : Int) * 2531613081434366322500 ≤ (3796090268913487646173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3796090268913487646173 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G012082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1012645232573746529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1012645232573746528 rfl
  have hInt22 : (0 : Int) * 1012645232573746529 ≤ (257512842670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257512842670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G012082P05LogValue.lo = N3.frac (922034148611) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G012082P05LogValue.hi = N3.frac (922034148613) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (922034148611 : Int) * (2199023255552 : Int) = (922034148611 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P05LogValue.lo) = N3.frac (922034148611) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (922034148613 : Int) * (2199023255552 : Int) = (922034148613 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P05LogValue.hi) = N3.frac (922034148613) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G012082P05AtanValue.lo = N3.frac (1542399168529) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G012082P05AtanValue.hi = N3.frac (1542399168531) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((922034148611 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1276989106941 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1276989106941) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2531613081434366322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5567076040133830720318099947520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3796090268913487646173 : Int) * (-1276989106941 : Int) * (5567076040133830720318099947520000 : Int) = (-4847565922367255123676095466386793 : Int) * 2531613081434366322500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4847565922367255123676095466386793) (5567076040133830720318099947520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8698556312709110500497031168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (257512842670000000 : Int) * (1542399168529 : Int) * (8698556312709110500497031168 : Int) = (3103028081404274940097109375 : Int) * 1012645232573746529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G012082Y * q11EdgeS003G012082P05AtanValue.lo) = N3.frac (3103028081404274940097109375) (8698556312709110500497031168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5567076040133830720318099947520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8698556312709110500497031168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5567076040133830720318099947520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4847565922367255123676095466386793 : Int) * 8698556312709110500497031168 + (3103028081404274940097109375 : Int) * 5567076040133830720318099947520000) * (5567076040133830720318099947520000 : Int) = (-2861627950268519162013945466386793 : Int) * 5567076040133830720318099947520000 * 8698556312709110500497031168 := rfl
  have hBridge57 : ((q11EdgeS003G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P05AtanValue.lo)) = N3.frac (-2861627950268519162013945466386793) (5567076040133830720318099947520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((922034148613 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1276989106939 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1276989106939) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2531613081434366322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (135782342442288554154099998720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3796090268913487646173 : Int) * (-1276989106939 : Int) * (135782342442288554154099998720000 : Int) = (-118233315179503974222884597343767 : Int) * 2531613081434366322500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P05LogValue.hi) - (1 : Rat))) = N3.frac (-118233315179503974222884597343767) (135782342442288554154099998720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8698556312709110500497031168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (257512842670000000 : Int) * (1542399168531 : Int) * (8698556312709110500497031168 : Int) = (3103028081408298578263828125 : Int) * 1012645232573746529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G012082Y * q11EdgeS003G012082P05AtanValue.hi) = N3.frac (3103028081408298578263828125) (8698556312709110500497031168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (135782342442288554154099998720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8698556312709110500497031168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5567076040133830720318099947520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-118233315179503974222884597343767 : Int) * 8698556312709110500497031168 + (3103028081408298578263828125 : Int) * 135782342442288554154099998720000) * (5567076040133830720318099947520000 : Int) = (-2861627950258351853049418491094447 : Int) * 135782342442288554154099998720000 * 8698556312709110500497031168 := rfl
  have hBridge77 : ((q11EdgeS003G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P05AtanValue.hi)) = N3.frac (-2861627950258351853049418491094447) (5567076040133830720318099947520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5567076040133830720318099947520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-565178773024 : Int) * 5567076040133830720318099947520000 ≤ (-2861627950268519162013945466386793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5109147147301189159314127042117632 rfl
  have hInt80 : (-2861627950268519162013945466386793 : Int) * 1099511627776 < ((-565178773024 : Int)+1) * 5567076040133830720318099947520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 457928892832641561003972905402367 rfl
  have hBridge81 : (rdn ((q11EdgeS003G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P05AtanValue.lo))) = N3.frac (-565178773024) 1099511627776 := root129_rdn_cert (-565178773024 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5567076040133830720318099947520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-565178773021 : Int)-1) * 5567076040133830720318099947520000 < (-2861627950258351853049418491094447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5154069496722099364227011080880127 rfl
  have hInt84 : (-2861627950258351853049418491094447 : Int) * 1099511627776 ≤ (-565178773021 : Int) * 5567076040133830720318099947520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 413006543411731356091088866639872 rfl
  have hBridge85 : (rup ((q11EdgeS003G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P05AtanValue.hi))) = N3.frac (-565178773021) 1099511627776 := root129_rup_cert (-565178773021 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G012082P05.g.lo = N3.frac (-17661836657) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-565178773024 : Int) * 34359738368 = (-17661836657 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P05AtanValue.lo))) = q11EdgeS003G012082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G012082P05.g.hi = N3.frac (-565178773021) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-565178773021 : Int) * 1099511627776 = (-565178773021 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P05AtanValue.hi))) = q11EdgeS003G012082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G012082P05.l.lo = N3.frac (922034148611) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (922034148611 : Int) * 2199023255552 = (922034148611 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P05LogValue.lo) = q11EdgeS003G012082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G012082P05.l.hi = N3.frac (922034148613) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (922034148613 : Int) * 2199023255552 = (922034148613 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P05LogValue.hi) = q11EdgeS003G012082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G012082P05.a.lo = N3.frac (1542399168529) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1542399168529 : Int) * 1099511627776 = (1542399168529 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G012082P05AtanValue.lo = q11EdgeS003G012082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G012082P05.a.hi = N3.frac (1542399168531) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1542399168531 : Int) * 1099511627776 = (1542399168531 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G012082P05AtanValue.hi = q11EdgeS003G012082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G012082P05_exact : edge (q11EdgeS003G012082X - pinnedEdge 5) q11EdgeS003G012082Y = q11EdgeS003G012082P05 := by
  rw [q11EdgeS003G012082P05U_exact]
  exact q11EdgeS003G012082P05AtU_exact

end Li2Lean.P0.Q11Data
end
