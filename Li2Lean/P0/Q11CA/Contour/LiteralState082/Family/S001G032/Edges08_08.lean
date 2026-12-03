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
def q11EdgeS001G032082P08U : Rat := ((5760307387938868925279 : Rat) / 5015492509685138605000)
def q11EdgeS001G032082P08LogArgument : Rat := ((33587362553742291773702724330800544485227841 : Rat) / 25155165114707730163477834798061346025000000)
def q11EdgeS001G032082P08AtanArgument : Rat := ((822901055419838417897 : Rat) / 91050709150000000000)
theorem q11EdgeS001G032082P08U_exact : q11EdgeS001G032082X - pinnedEdge 8 = q11EdgeS001G032082P08U := by
  have hBridge1 : q11EdgeS001G032082X = N3.frac (12029673025045292181529) (5015492509685138605000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029673025045292181529 : Int) * 32 - (40 : Int) * 5015492509685138605000) * (5015492509685138605000 : Int) = (5760307387938868925279 : Int) * 5015492509685138605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G032082X - pinnedEdge 8) = N3.frac (5760307387938868925279) (5015492509685138605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G032082P08U = N3.frac (5760307387938868925279) (5015492509685138605000) := rfl
  have hInt9 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5760307387938868925279 : Int) * 5015492509685138605000 = (5760307387938868925279 : Int) * 5015492509685138605000 := rfl
  have hBridge12 : (q11EdgeS001G032082X - pinnedEdge 8) = q11EdgeS001G032082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G032082P08LogArgument_exact : q11EdgeS001G032082P08U ^ 2 + q11EdgeS001G032082Y ^ 2 = q11EdgeS001G032082P08LogArgument := by
  have hBridge1 : q11EdgeS001G032082P08U = N3.frac (5760307387938868925279) (5015492509685138605000) := rfl
  have hInt2 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5760307387938868925279 : Int) * (5760307387938868925279 : Int) * (25155165114707730163477834798061346025000000 : Int) = (33181141203543114981300224330800544485227841 : Int) * 5015492509685138605000 * 5015492509685138605000 := rfl
  have hBridge6 : (q11EdgeS001G032082P08U * q11EdgeS001G032082P08U) = N3.frac (33181141203543114981300224330800544485227841) (25155165114707730163477834798061346025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P08U ^ 2) = (q11EdgeS001G032082P08U * q11EdgeS001G032082P08U) := pow_two q11EdgeS001G032082P08U
  have hBridge8 : (q11EdgeS001G032082P08U ^ 2) = N3.frac (33181141203543114981300224330800544485227841) (25155165114707730163477834798061346025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
  have hInt10 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006206604588309206539113391922453841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127470992810000000 : Int) * (127470992810000000 : Int) * (1006206604588309206539113391922453841 : Int) = (16248854007967071696100000000000000 : Int) * 1003098501937027721 * 1003098501937027721 := rfl
  have hBridge14 : (q11EdgeS001G032082Y * q11EdgeS001G032082Y) = N3.frac (16248854007967071696100000000000000) (1006206604588309206539113391922453841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G032082Y ^ 2) = (q11EdgeS001G032082Y * q11EdgeS001G032082Y) := pow_two q11EdgeS001G032082Y
  have hBridge16 : (q11EdgeS001G032082Y ^ 2) = N3.frac (16248854007967071696100000000000000) (1006206604588309206539113391922453841) := hBridge15.trans hBridge14
  have hInt17 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006206604588309206539113391922453841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((33181141203543114981300224330800544485227841 : Int) * 1006206604588309206539113391922453841 + (16248854007967071696100000000000000 : Int) * 25155165114707730163477834798061346025000000) * (25155165114707730163477834798061346025000000 : Int) = (33587362553742291773702724330800544485227841 : Int) * 25155165114707730163477834798061346025000000 * 1006206604588309206539113391922453841 := rfl
  have hBridge21 : ((q11EdgeS001G032082P08U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = N3.frac (33587362553742291773702724330800544485227841) (25155165114707730163477834798061346025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G032082P08LogArgument = N3.frac (33587362553742291773702724330800544485227841) (25155165114707730163477834798061346025000000) := rfl
  have hInt23 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33587362553742291773702724330800544485227841 : Int) * 25155165114707730163477834798061346025000000 = (33587362553742291773702724330800544485227841 : Int) * 25155165114707730163477834798061346025000000 := rfl
  have hBridge26 : ((q11EdgeS001G032082P08U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = q11EdgeS001G032082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G032082P08AtanArgument_exact : q11EdgeS001G032082P08U / q11EdgeS001G032082Y = q11EdgeS001G032082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G032082P08U = N3.frac (5760307387938868925279) (5015492509685138605000) := rfl
  have hBridge2 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91050709150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (127470992810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5760307387938868925279 : Int) * 1003098501937027721 * (91050709150000000000 : Int) = (822901055419838417897 : Int) * 5015492509685138605000 * (127470992810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G032082P08U / q11EdgeS001G032082Y) = N3.frac (822901055419838417897) (91050709150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G032082P08AtanArgument = N3.frac (822901055419838417897) (91050709150000000000) := rfl
  have hInt10 : (91050709150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (91050709150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (822901055419838417897 : Int) * 91050709150000000000 = (822901055419838417897 : Int) * 91050709150000000000 := rfl
  have hBridge13 : (q11EdgeS001G032082P08U / q11EdgeS001G032082Y) = q11EdgeS001G032082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G032082P08LogK : Int := 1
def q11EdgeS001G032082P08LogDown : Rat := ((45877376855 : Rat) / 68719476736)
def q11EdgeS001G032082P08LogUp : Rat := ((734038029681 : Rat) / 1099511627776)
def q11EdgeS001G032082P08LogY : Rat := ((-22842099881 : Rat) / 114596853591)
theorem q11EdgeS001G032082P08LogK_exact : logRed q11EdgeS001G032082P08LogArgument = q11EdgeS001G032082P08LogK := by
  have hBridge1 : q11EdgeS001G032082P08LogArgument = N3.frac (33587362553742291773702724330800544485227841) (25155165114707730163477834798061346025000000) := rfl
  have hInt2 : (25155165114707730163477834798061346025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10153051576186347056864103602303406851493761 : Int) * 33587362553742291773702724330800544485227841 + (-13556429574649508390085111823074376368215331 : Int) * 25155165114707730163477834798061346025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G032082P08LogArgument.num = (33587362553742291773702724330800544485227841 : Int) ∧ q11EdgeS001G032082P08LogArgument.den = (25155165114707730163477834798061346025000000 : Nat) := N3.canonical hInt2 (10153051576186347056864103602303406851493761) (-13556429574649508390085111823074376368215331) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33587362553742291773702724330800544485227841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33587362553742291773702724330800544485227841 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33587362553742291773702724330800544485227841 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25155165114707730163477834798061346025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25155165114707730163477834798061346025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25155165114707730163477834798061346025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33587362553742291773702724330800544485227841 : Int) * 1 * (25155165114707730163477834798061346025000000 : Int) = (33587362553742291773702724330800544485227841 : Int) * 25155165114707730163477834798061346025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G032082P08LogArgument / pow2z (0 : Int)) = N3.frac (33587362553742291773702724330800544485227841) (25155165114707730163477834798061346025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25155165114707730163477834798061346025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25155165114707730163477834798061346024999999 rfl
  have hInt41 : (4 : Int) * 25155165114707730163477834798061346025000000 < (33587362553742291773702724330800544485227841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141427202395954667196833800156249355683522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G032082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G032082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G032082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33587362553742291773702724330800544485227841 : Int) - (Nat.log2 25155165114707730163477834798061346025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G032082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G032082P08LogDown_exact : rdn (q11EdgeS001G032082P08LogArgument / pow2z q11EdgeS001G032082P08LogK) = q11EdgeS001G032082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G032082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G032082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P08LogArgument = N3.frac (33587362553742291773702724330800544485227841) (25155165114707730163477834798061346025000000) := rfl
  have hInt10 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50310330229415460326955669596122692050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33587362553742291773702724330800544485227841 : Int) * 1 * (50310330229415460326955669596122692050000000 : Int) = (33587362553742291773702724330800544485227841 : Int) * 25155165114707730163477834798061346025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P08LogArgument / pow2z q11EdgeS001G032082P08LogK) = N3.frac (33587362553742291773702724330800544485227841) (50310330229415460326955669596122692050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50310330229415460326955669596122692050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734038029680 : Int) * 50310330229415460326955669596122692050000000 ≤ (33587362553742291773702724330800544485227841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17588631987868356641324720220563400144111616 rfl
  have hInt18 : (33587362553742291773702724330800544485227841 : Int) * 1099511627776 < ((734038029680 : Int)+1) * 50310330229415460326955669596122692050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32721698241547103685630949375559291905888383 rfl
  have hBridge19 : (rdn (q11EdgeS001G032082P08LogArgument / pow2z q11EdgeS001G032082P08LogK)) = N3.frac (734038029680) 1099511627776 := root129_rdn_cert (734038029680 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082P08LogDown = N3.frac (45877376855) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734038029680 : Int) * 68719476736 = (45877376855 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G032082P08LogArgument / pow2z q11EdgeS001G032082P08LogK)) = q11EdgeS001G032082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082P08LogUp_exact : rup (q11EdgeS001G032082P08LogArgument / pow2z q11EdgeS001G032082P08LogK) = q11EdgeS001G032082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G032082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G032082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P08LogArgument = N3.frac (33587362553742291773702724330800544485227841) (25155165114707730163477834798061346025000000) := rfl
  have hInt10 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50310330229415460326955669596122692050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33587362553742291773702724330800544485227841 : Int) * 1 * (50310330229415460326955669596122692050000000 : Int) = (33587362553742291773702724330800544485227841 : Int) * 25155165114707730163477834798061346025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P08LogArgument / pow2z q11EdgeS001G032082P08LogK) = N3.frac (33587362553742291773702724330800544485227841) (50310330229415460326955669596122692050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50310330229415460326955669596122692050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734038029681 : Int)-1) * 50310330229415460326955669596122692050000000 < (33587362553742291773702724330800544485227841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17588631987868356641324720220563400144111615 rfl
  have hInt18 : (33587362553742291773702724330800544485227841 : Int) * 1099511627776 ≤ (734038029681 : Int) * 50310330229415460326955669596122692050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32721698241547103685630949375559291905888384 rfl
  have hBridge19 : (rup (q11EdgeS001G032082P08LogArgument / pow2z q11EdgeS001G032082P08LogK)) = N3.frac (734038029681) 1099511627776 := root129_rup_cert (734038029681 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082P08LogUp = N3.frac (734038029681) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734038029681 : Int) * 1099511627776 = (734038029681 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G032082P08LogArgument / pow2z q11EdgeS001G032082P08LogK)) = q11EdgeS001G032082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082P08LogY_exact : logCoordinate q11EdgeS001G032082P08LogDown = q11EdgeS001G032082P08LogY := by
  have hBridge1 : q11EdgeS001G032082P08LogDown = N3.frac (45877376855) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((45877376855 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-22842099881 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS001G032082P08LogDown - (1 : Rat)) = N3.frac (-22842099881) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((45877376855 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (114596853591 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS001G032082P08LogDown + (1 : Rat)) = N3.frac (114596853591) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-22842099881 : Int) * 68719476736 * (114596853591 : Int) = (-22842099881 : Int) * 68719476736 * (114596853591 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G032082P08LogDown - (1 : Rat)) / (q11EdgeS001G032082P08LogDown + (1 : Rat))) = N3.frac (-22842099881) (114596853591) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G032082P08LogDown = ((q11EdgeS001G032082P08LogDown - (1 : Rat)) / (q11EdgeS001G032082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G032082P08LogDown = N3.frac (-22842099881) (114596853591) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G032082P08LogY = N3.frac (-22842099881) (114596853591) := rfl
  have hInt23 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-22842099881 : Int) * 114596853591 = (-22842099881 : Int) * 114596853591 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G032082P08LogDown = q11EdgeS001G032082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G032082P08LogH0 : Rat := ((16935509833648842334281749763947438401867734977420267868197389941324804555301585628967022952946529126823268688748 : Rat) / 16708796000107175518173948209620581575678314309046942376547244717638923709545961424029240472905655280454339328265)
def q11EdgeS001G032082P08LogH1 : Rat := ((434516195275445521552523225081687842779853820958744495593292571212855475125780025314638003 : Rat) / 1272330005659594729175087291000006590196097364464456044174717451104711919096901102176835065)
def q11EdgeS001G032082P08LogH2 : Rat := ((19944347850394248328189589700367333001207819196136300367506606844768 : Rat) / 96884517788795835868523550572269840107218683682679258407279153957865)
def q11EdgeS001G032082P08LogH3 : Rat := ((217510975148542955483247949938310644246336799 : Rat) / 1475499240828064752101017806403652713896123333)
def q11EdgeS001G032082P08LogH4 : Rat := ((1841391125003582808340 : Rat) / 16050758598058665060899)
def q11EdgeS001G032082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082P08LogP1 : Rat := ((521761526973580214161 : Rat) / 13132438852957089595281)
def q11EdgeS001G032082P08LogP2 : Rat := ((272235091029802073395958772777778624933921 : Rat) / 172460950226656919076742341008219148377468961)
def q11EdgeS001G032082P08LogP3 : Rat := ((142041796791501139519973484167900416788620720648460901653455281 : Rat) / 2264832883374448111212238844546567690818099099075619027702629573041)
def q11EdgeS001G032082P08LogP4 : Rat := ((74111944788004621326763194657511887132892597299547190674773470014124957481616434241 : Rat) / 29742779353081435227469573036363790420168509818649621811876511844006252654213272518419521)
def q11EdgeS001G032082P08LogP5 : Rat := ((38668761479570960797097856060306268609190760483360056461787459584356936406806195476229959034809953486801 : Rat) / 390595231171336570554715672432688919950921633198499951659545980412338476327048448873410816249742590971659880401)
def q11EdgeS001G032082P08LogP6 : Rat := ((20175872035758103413401276988588812707364197538685172871240525247337487683302515530336273762689521353256841987940166266788961 : Rat) / 5129467989614216479641650442348396651788031196133674385594843362117557713384868694278154832400684115201884638921260019125777953987681)
theorem q11EdgeS001G032082P08LogH6_exact : hsum (q11EdgeS001G032082P08LogY ^ 2) 6 0 = q11EdgeS001G032082P08LogH6 := by
  have hBridge1 : q11EdgeS001G032082P08LogY = N3.frac (-22842099881) (114596853591) := rfl
  have hInt2 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22842099881 : Int) * (-22842099881 : Int) * (13132438852957089595281 : Int) = (521761526973580214161 : Int) * 114596853591 * 114596853591 := rfl
  have hBridge6 : (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogY) = N3.frac (521761526973580214161) (13132438852957089595281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P08LogY ^ 2) = (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogY) := pow_two q11EdgeS001G032082P08LogY
  have hBridge8 : (q11EdgeS001G032082P08LogY ^ 2) = N3.frac (521761526973580214161) (13132438852957089595281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G032082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G032082P08LogH5_exact : hsum (q11EdgeS001G032082P08LogY ^ 2) 5 1 = q11EdgeS001G032082P08LogH5 := by
  have hBridge1 : q11EdgeS001G032082P08LogY = N3.frac (-22842099881) (114596853591) := rfl
  have hInt2 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22842099881 : Int) * (-22842099881 : Int) * (13132438852957089595281 : Int) = (521761526973580214161 : Int) * 114596853591 * 114596853591 := rfl
  have hBridge6 : (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogY) = N3.frac (521761526973580214161) (13132438852957089595281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P08LogY ^ 2) = (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogY) := pow_two q11EdgeS001G032082P08LogY
  have hBridge8 : (q11EdgeS001G032082P08LogY ^ 2) = N3.frac (521761526973580214161) (13132438852957089595281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (521761526973580214161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13132438852957089595281 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G032082P08LogY ^ 2) * q11EdgeS001G032082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082P08LogY ^ 2) * q11EdgeS001G032082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082P08LogY ^ 2) * q11EdgeS001G032082P08LogH6)) = q11EdgeS001G032082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P08LogY ^ 2) 5 0 q11EdgeS001G032082P08LogH6 q11EdgeS001G032082P08LogH5 q11EdgeS001G032082P08LogH6_exact hBridge32
theorem q11EdgeS001G032082P08LogH4_exact : hsum (q11EdgeS001G032082P08LogY ^ 2) 4 2 = q11EdgeS001G032082P08LogH4 := by
  have hBridge1 : q11EdgeS001G032082P08LogY = N3.frac (-22842099881) (114596853591) := rfl
  have hInt2 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22842099881 : Int) * (-22842099881 : Int) * (13132438852957089595281 : Int) = (521761526973580214161 : Int) * 114596853591 * 114596853591 := rfl
  have hBridge6 : (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogY) = N3.frac (521761526973580214161) (13132438852957089595281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P08LogY ^ 2) = (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogY) := pow_two q11EdgeS001G032082P08LogY
  have hBridge8 : (q11EdgeS001G032082P08LogY ^ 2) = N3.frac (521761526973580214161) (13132438852957089595281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P08LogH4 = N3.frac (1841391125003582808340) (16050758598058665060899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144456827382527985548091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (521761526973580214161 : Int) * (1 : Int) * (144456827382527985548091 : Int) = (521761526973580214161 : Int) * 13132438852957089595281 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G032082P08LogY ^ 2) * q11EdgeS001G032082P08LogH5) = N3.frac (521761526973580214161) (144456827382527985548091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144456827382527985548091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16050758598058665060899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 144456827382527985548091 + (521761526973580214161 : Int) * 9) * (16050758598058665060899 : Int) = (1841391125003582808340 : Int) * 9 * 144456827382527985548091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082P08LogY ^ 2) * q11EdgeS001G032082P08LogH5)) = N3.frac (1841391125003582808340) (16050758598058665060899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16050758598058665060899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16050758598058665060899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1841391125003582808340 : Int) * 16050758598058665060899 = (1841391125003582808340 : Int) * 16050758598058665060899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082P08LogY ^ 2) * q11EdgeS001G032082P08LogH5)) = q11EdgeS001G032082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P08LogY ^ 2) 4 1 q11EdgeS001G032082P08LogH5 q11EdgeS001G032082P08LogH4 q11EdgeS001G032082P08LogH5_exact hBridge32
theorem q11EdgeS001G032082P08LogH3_exact : hsum (q11EdgeS001G032082P08LogY ^ 2) 3 3 = q11EdgeS001G032082P08LogH3 := by
  have hBridge1 : q11EdgeS001G032082P08LogY = N3.frac (-22842099881) (114596853591) := rfl
  have hInt2 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22842099881 : Int) * (-22842099881 : Int) * (13132438852957089595281 : Int) = (521761526973580214161 : Int) * 114596853591 * 114596853591 := rfl
  have hBridge6 : (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogY) = N3.frac (521761526973580214161) (13132438852957089595281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P08LogY ^ 2) = (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogY) := pow_two q11EdgeS001G032082P08LogY
  have hBridge8 : (q11EdgeS001G032082P08LogY ^ 2) = N3.frac (521761526973580214161) (13132438852957089595281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P08LogH3 = N3.frac (217510975148542955483247949938310644246336799) (1475499240828064752101017806403652713896123333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P08LogH4 = N3.frac (1841391125003582808340) (16050758598058665060899) := rfl
  have hInt19 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16050758598058665060899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (210785605832580678871573972343378959128017619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (521761526973580214161 : Int) * (1841391125003582808340 : Int) * (210785605832580678871573972343378959128017619 : Int) = (960767045137468087381996799275955016902740 : Int) * 13132438852957089595281 * 16050758598058665060899 := rfl
  have hBridge23 : ((q11EdgeS001G032082P08LogY ^ 2) * q11EdgeS001G032082P08LogH4) = N3.frac (960767045137468087381996799275955016902740) (210785605832580678871573972343378959128017619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (210785605832580678871573972343378959128017619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1475499240828064752101017806403652713896123333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 210785605832580678871573972343378959128017619 + (960767045137468087381996799275955016902740 : Int) * 7) * (1475499240828064752101017806403652713896123333 : Int) = (217510975148542955483247949938310644246336799 : Int) * 7 * 210785605832580678871573972343378959128017619 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082P08LogY ^ 2) * q11EdgeS001G032082P08LogH4)) = N3.frac (217510975148542955483247949938310644246336799) (1475499240828064752101017806403652713896123333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1475499240828064752101017806403652713896123333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1475499240828064752101017806403652713896123333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (217510975148542955483247949938310644246336799 : Int) * 1475499240828064752101017806403652713896123333 = (217510975148542955483247949938310644246336799 : Int) * 1475499240828064752101017806403652713896123333 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082P08LogY ^ 2) * q11EdgeS001G032082P08LogH4)) = q11EdgeS001G032082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P08LogY ^ 2) 3 2 q11EdgeS001G032082P08LogH4 q11EdgeS001G032082P08LogH3 q11EdgeS001G032082P08LogH4_exact hBridge32
theorem q11EdgeS001G032082P08LogH2_exact : hsum (q11EdgeS001G032082P08LogY ^ 2) 2 4 = q11EdgeS001G032082P08LogH2 := by
  have hBridge1 : q11EdgeS001G032082P08LogY = N3.frac (-22842099881) (114596853591) := rfl
  have hInt2 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22842099881 : Int) * (-22842099881 : Int) * (13132438852957089595281 : Int) = (521761526973580214161 : Int) * 114596853591 * 114596853591 := rfl
  have hBridge6 : (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogY) = N3.frac (521761526973580214161) (13132438852957089595281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P08LogY ^ 2) = (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogY) := pow_two q11EdgeS001G032082P08LogY
  have hBridge8 : (q11EdgeS001G032082P08LogY ^ 2) = N3.frac (521761526973580214161) (13132438852957089595281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P08LogH2 = N3.frac (19944347850394248328189589700367333001207819196136300367506606844768) (96884517788795835868523550572269840107218683682679258407279153957865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P08LogH3 = N3.frac (217510975148542955483247949938310644246336799) (1475499240828064752101017806403652713896123333) := rfl
  have hInt19 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1475499240828064752101017806403652713896123333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19376903557759167173704710114453968021443736736535851681455830791573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (521761526973580214161 : Int) * (217510975148542955483247949938310644246336799 : Int) * (19376903557759167173704710114453968021443736736535851681455830791573 : Int) = (113488858527016230896975917182672995952816491920089737210155210639 : Int) * 13132438852957089595281 * 1475499240828064752101017806403652713896123333 := rfl
  have hBridge23 : ((q11EdgeS001G032082P08LogY ^ 2) * q11EdgeS001G032082P08LogH3) = N3.frac (113488858527016230896975917182672995952816491920089737210155210639) (19376903557759167173704710114453968021443736736535851681455830791573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19376903557759167173704710114453968021443736736535851681455830791573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96884517788795835868523550572269840107218683682679258407279153957865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19376903557759167173704710114453968021443736736535851681455830791573 + (113488858527016230896975917182672995952816491920089737210155210639 : Int) * 5) * (96884517788795835868523550572269840107218683682679258407279153957865 : Int) = (19944347850394248328189589700367333001207819196136300367506606844768 : Int) * 5 * 19376903557759167173704710114453968021443736736535851681455830791573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082P08LogY ^ 2) * q11EdgeS001G032082P08LogH3)) = N3.frac (19944347850394248328189589700367333001207819196136300367506606844768) (96884517788795835868523550572269840107218683682679258407279153957865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96884517788795835868523550572269840107218683682679258407279153957865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96884517788795835868523550572269840107218683682679258407279153957865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19944347850394248328189589700367333001207819196136300367506606844768 : Int) * 96884517788795835868523550572269840107218683682679258407279153957865 = (19944347850394248328189589700367333001207819196136300367506606844768 : Int) * 96884517788795835868523550572269840107218683682679258407279153957865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082P08LogY ^ 2) * q11EdgeS001G032082P08LogH3)) = q11EdgeS001G032082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P08LogY ^ 2) 2 3 q11EdgeS001G032082P08LogH3 q11EdgeS001G032082P08LogH2 q11EdgeS001G032082P08LogH3_exact hBridge32
theorem q11EdgeS001G032082P08LogH1_exact : hsum (q11EdgeS001G032082P08LogY ^ 2) 1 5 = q11EdgeS001G032082P08LogH1 := by
  have hBridge1 : q11EdgeS001G032082P08LogY = N3.frac (-22842099881) (114596853591) := rfl
  have hInt2 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22842099881 : Int) * (-22842099881 : Int) * (13132438852957089595281 : Int) = (521761526973580214161 : Int) * 114596853591 * 114596853591 := rfl
  have hBridge6 : (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogY) = N3.frac (521761526973580214161) (13132438852957089595281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P08LogY ^ 2) = (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogY) := pow_two q11EdgeS001G032082P08LogY
  have hBridge8 : (q11EdgeS001G032082P08LogY ^ 2) = N3.frac (521761526973580214161) (13132438852957089595281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P08LogH1 = N3.frac (434516195275445521552523225081687842779853820958744495593292571212855475125780025314638003) (1272330005659594729175087291000006590196097364464456044174717451104711919096901102176835065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P08LogH2 = N3.frac (19944347850394248328189589700367333001207819196136300367506606844768) (96884517788795835868523550572269840107218683682679258407279153957865) := rfl
  have hInt19 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96884517788795835868523550572269840107218683682679258407279153957865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1272330005659594729175087291000006590196097364464456044174717451104711919096901102176835065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (521761526973580214161 : Int) * (19944347850394248328189589700367333001207819196136300367506606844768 : Int) * (1272330005659594729175087291000006590196097364464456044174717451104711919096901102176835065 : Int) = (10406193388913945160827461415018979381154699470592480868386754177951502093479657922359648 : Int) * 13132438852957089595281 * 96884517788795835868523550572269840107218683682679258407279153957865 := rfl
  have hBridge23 : ((q11EdgeS001G032082P08LogY ^ 2) * q11EdgeS001G032082P08LogH2) = N3.frac (10406193388913945160827461415018979381154699470592480868386754177951502093479657922359648) (1272330005659594729175087291000006590196097364464456044174717451104711919096901102176835065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1272330005659594729175087291000006590196097364464456044174717451104711919096901102176835065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1272330005659594729175087291000006590196097364464456044174717451104711919096901102176835065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1272330005659594729175087291000006590196097364464456044174717451104711919096901102176835065 + (10406193388913945160827461415018979381154699470592480868386754177951502093479657922359648 : Int) * 3) * (1272330005659594729175087291000006590196097364464456044174717451104711919096901102176835065 : Int) = (434516195275445521552523225081687842779853820958744495593292571212855475125780025314638003 : Int) * 3 * 1272330005659594729175087291000006590196097364464456044174717451104711919096901102176835065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082P08LogY ^ 2) * q11EdgeS001G032082P08LogH2)) = N3.frac (434516195275445521552523225081687842779853820958744495593292571212855475125780025314638003) (1272330005659594729175087291000006590196097364464456044174717451104711919096901102176835065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1272330005659594729175087291000006590196097364464456044174717451104711919096901102176835065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1272330005659594729175087291000006590196097364464456044174717451104711919096901102176835065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (434516195275445521552523225081687842779853820958744495593292571212855475125780025314638003 : Int) * 1272330005659594729175087291000006590196097364464456044174717451104711919096901102176835065 = (434516195275445521552523225081687842779853820958744495593292571212855475125780025314638003 : Int) * 1272330005659594729175087291000006590196097364464456044174717451104711919096901102176835065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082P08LogY ^ 2) * q11EdgeS001G032082P08LogH2)) = q11EdgeS001G032082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P08LogY ^ 2) 1 4 q11EdgeS001G032082P08LogH2 q11EdgeS001G032082P08LogH1 q11EdgeS001G032082P08LogH2_exact hBridge32
theorem q11EdgeS001G032082P08LogH0_exact : hsum (q11EdgeS001G032082P08LogY ^ 2) 0 6 = q11EdgeS001G032082P08LogH0 := by
  have hBridge1 : q11EdgeS001G032082P08LogY = N3.frac (-22842099881) (114596853591) := rfl
  have hInt2 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22842099881 : Int) * (-22842099881 : Int) * (13132438852957089595281 : Int) = (521761526973580214161 : Int) * 114596853591 * 114596853591 := rfl
  have hBridge6 : (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogY) = N3.frac (521761526973580214161) (13132438852957089595281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P08LogY ^ 2) = (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogY) := pow_two q11EdgeS001G032082P08LogY
  have hBridge8 : (q11EdgeS001G032082P08LogY ^ 2) = N3.frac (521761526973580214161) (13132438852957089595281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P08LogH0 = N3.frac (16935509833648842334281749763947438401867734977420267868197389941324804555301585628967022952946529126823268688748) (16708796000107175518173948209620581575678314309046942376547244717638923709545961424029240472905655280454339328265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P08LogH1 = N3.frac (434516195275445521552523225081687842779853820958744495593292571212855475125780025314638003) (1272330005659594729175087291000006590196097364464456044174717451104711919096901102176835065) := rfl
  have hInt19 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1272330005659594729175087291000006590196097364464456044174717451104711919096901102176835065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16708796000107175518173948209620581575678314309046942376547244717638923709545961424029240472905655280454339328265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (521761526973580214161 : Int) * (434516195275445521552523225081687842779853820958744495593292571212855475125780025314638003 : Int) * (16708796000107175518173948209620581575678314309046942376547244717638923709545961424029240472905655280454339328265 : Int) = (226713833541666816107801554326856826189420668373325491650145223685880845755624204937782480040873846368929360483 : Int) * 13132438852957089595281 * 1272330005659594729175087291000006590196097364464456044174717451104711919096901102176835065 := rfl
  have hBridge23 : ((q11EdgeS001G032082P08LogY ^ 2) * q11EdgeS001G032082P08LogH1) = N3.frac (226713833541666816107801554326856826189420668373325491650145223685880845755624204937782480040873846368929360483) (16708796000107175518173948209620581575678314309046942376547244717638923709545961424029240472905655280454339328265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16708796000107175518173948209620581575678314309046942376547244717638923709545961424029240472905655280454339328265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16708796000107175518173948209620581575678314309046942376547244717638923709545961424029240472905655280454339328265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16708796000107175518173948209620581575678314309046942376547244717638923709545961424029240472905655280454339328265 + (226713833541666816107801554326856826189420668373325491650145223685880845755624204937782480040873846368929360483 : Int) * 1) * (16708796000107175518173948209620581575678314309046942376547244717638923709545961424029240472905655280454339328265 : Int) = (16935509833648842334281749763947438401867734977420267868197389941324804555301585628967022952946529126823268688748 : Int) * 1 * 16708796000107175518173948209620581575678314309046942376547244717638923709545961424029240472905655280454339328265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082P08LogY ^ 2) * q11EdgeS001G032082P08LogH1)) = N3.frac (16935509833648842334281749763947438401867734977420267868197389941324804555301585628967022952946529126823268688748) (16708796000107175518173948209620581575678314309046942376547244717638923709545961424029240472905655280454339328265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16708796000107175518173948209620581575678314309046942376547244717638923709545961424029240472905655280454339328265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16708796000107175518173948209620581575678314309046942376547244717638923709545961424029240472905655280454339328265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16935509833648842334281749763947438401867734977420267868197389941324804555301585628967022952946529126823268688748 : Int) * 16708796000107175518173948209620581575678314309046942376547244717638923709545961424029240472905655280454339328265 = (16935509833648842334281749763947438401867734977420267868197389941324804555301585628967022952946529126823268688748 : Int) * 16708796000107175518173948209620581575678314309046942376547244717638923709545961424029240472905655280454339328265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082P08LogY ^ 2) * q11EdgeS001G032082P08LogH1)) = q11EdgeS001G032082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P08LogY ^ 2) 0 5 q11EdgeS001G032082P08LogH1 q11EdgeS001G032082P08LogH0 q11EdgeS001G032082P08LogH1_exact hBridge32
theorem q11EdgeS001G032082P08LogP0_exact : (q11EdgeS001G032082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G032082P08LogP0 := by
  have hBridge1 : q11EdgeS001G032082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G032082P08LogP1_exact : (q11EdgeS001G032082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G032082P08LogP1 := by
  have hBridge1 : q11EdgeS001G032082P08LogP1 = N3.frac (521761526973580214161) (13132438852957089595281) := rfl
  have hBridge2 : q11EdgeS001G032082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082P08LogY = N3.frac (-22842099881) (114596853591) := rfl
  have hInt4 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22842099881 : Int) * (-22842099881 : Int) * (13132438852957089595281 : Int) = (521761526973580214161 : Int) * 114596853591 * 114596853591 := rfl
  have hBridge8 : (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogY) = N3.frac (521761526973580214161) (13132438852957089595281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P08LogY ^ 2) = (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogY) := pow_two q11EdgeS001G032082P08LogY
  have hBridge10 : (q11EdgeS001G032082P08LogY ^ 2) = N3.frac (521761526973580214161) (13132438852957089595281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (521761526973580214161 : Int) * (13132438852957089595281 : Int) = (521761526973580214161 : Int) * 1 * 13132438852957089595281 := rfl
  have hBridge15 : (q11EdgeS001G032082P08LogP0 * (q11EdgeS001G032082P08LogY ^ 2)) = N3.frac (521761526973580214161) (13132438852957089595281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (521761526973580214161 : Int) * 13132438852957089595281 = (521761526973580214161 : Int) * 13132438852957089595281 := rfl
  have hBridge19 : (q11EdgeS001G032082P08LogP0 * (q11EdgeS001G032082P08LogY ^ 2)) = q11EdgeS001G032082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P08LogY ^ 2) 0 q11EdgeS001G032082P08LogP0 q11EdgeS001G032082P08LogP1 q11EdgeS001G032082P08LogP0_exact hBridge19
theorem q11EdgeS001G032082P08LogP2_exact : (q11EdgeS001G032082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G032082P08LogP2 := by
  have hBridge1 : q11EdgeS001G032082P08LogP2 = N3.frac (272235091029802073395958772777778624933921) (172460950226656919076742341008219148377468961) := rfl
  have hBridge2 : q11EdgeS001G032082P08LogP1 = N3.frac (521761526973580214161) (13132438852957089595281) := rfl
  have hBridge3 : q11EdgeS001G032082P08LogY = N3.frac (-22842099881) (114596853591) := rfl
  have hInt4 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22842099881 : Int) * (-22842099881 : Int) * (13132438852957089595281 : Int) = (521761526973580214161 : Int) * 114596853591 * 114596853591 := rfl
  have hBridge8 : (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogY) = N3.frac (521761526973580214161) (13132438852957089595281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P08LogY ^ 2) = (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogY) := pow_two q11EdgeS001G032082P08LogY
  have hBridge10 : (q11EdgeS001G032082P08LogY ^ 2) = N3.frac (521761526973580214161) (13132438852957089595281) := hBridge9.trans hBridge8
  have hInt11 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (172460950226656919076742341008219148377468961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (521761526973580214161 : Int) * (521761526973580214161 : Int) * (172460950226656919076742341008219148377468961 : Int) = (272235091029802073395958772777778624933921 : Int) * 13132438852957089595281 * 13132438852957089595281 := rfl
  have hBridge15 : (q11EdgeS001G032082P08LogP1 * (q11EdgeS001G032082P08LogY ^ 2)) = N3.frac (272235091029802073395958772777778624933921) (172460950226656919076742341008219148377468961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (172460950226656919076742341008219148377468961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (172460950226656919076742341008219148377468961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (272235091029802073395958772777778624933921 : Int) * 172460950226656919076742341008219148377468961 = (272235091029802073395958772777778624933921 : Int) * 172460950226656919076742341008219148377468961 := rfl
  have hBridge19 : (q11EdgeS001G032082P08LogP1 * (q11EdgeS001G032082P08LogY ^ 2)) = q11EdgeS001G032082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P08LogY ^ 2) 1 q11EdgeS001G032082P08LogP1 q11EdgeS001G032082P08LogP2 q11EdgeS001G032082P08LogP1_exact hBridge19
theorem q11EdgeS001G032082P08LogP3_exact : (q11EdgeS001G032082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G032082P08LogP3 := by
  have hBridge1 : q11EdgeS001G032082P08LogP3 = N3.frac (142041796791501139519973484167900416788620720648460901653455281) (2264832883374448111212238844546567690818099099075619027702629573041) := rfl
  have hBridge2 : q11EdgeS001G032082P08LogP2 = N3.frac (272235091029802073395958772777778624933921) (172460950226656919076742341008219148377468961) := rfl
  have hBridge3 : q11EdgeS001G032082P08LogY = N3.frac (-22842099881) (114596853591) := rfl
  have hInt4 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22842099881 : Int) * (-22842099881 : Int) * (13132438852957089595281 : Int) = (521761526973580214161 : Int) * 114596853591 * 114596853591 := rfl
  have hBridge8 : (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogY) = N3.frac (521761526973580214161) (13132438852957089595281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P08LogY ^ 2) = (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogY) := pow_two q11EdgeS001G032082P08LogY
  have hBridge10 : (q11EdgeS001G032082P08LogY ^ 2) = N3.frac (521761526973580214161) (13132438852957089595281) := hBridge9.trans hBridge8
  have hInt11 : (172460950226656919076742341008219148377468961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2264832883374448111212238844546567690818099099075619027702629573041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (272235091029802073395958772777778624933921 : Int) * (521761526973580214161 : Int) * (2264832883374448111212238844546567690818099099075619027702629573041 : Int) = (142041796791501139519973484167900416788620720648460901653455281 : Int) * 172460950226656919076742341008219148377468961 * 13132438852957089595281 := rfl
  have hBridge15 : (q11EdgeS001G032082P08LogP2 * (q11EdgeS001G032082P08LogY ^ 2)) = N3.frac (142041796791501139519973484167900416788620720648460901653455281) (2264832883374448111212238844546567690818099099075619027702629573041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2264832883374448111212238844546567690818099099075619027702629573041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2264832883374448111212238844546567690818099099075619027702629573041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (142041796791501139519973484167900416788620720648460901653455281 : Int) * 2264832883374448111212238844546567690818099099075619027702629573041 = (142041796791501139519973484167900416788620720648460901653455281 : Int) * 2264832883374448111212238844546567690818099099075619027702629573041 := rfl
  have hBridge19 : (q11EdgeS001G032082P08LogP2 * (q11EdgeS001G032082P08LogY ^ 2)) = q11EdgeS001G032082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P08LogY ^ 2) 2 q11EdgeS001G032082P08LogP2 q11EdgeS001G032082P08LogP3 q11EdgeS001G032082P08LogP2_exact hBridge19
theorem q11EdgeS001G032082P08LogP4_exact : (q11EdgeS001G032082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G032082P08LogP4 := by
  have hBridge1 : q11EdgeS001G032082P08LogP4 = N3.frac (74111944788004621326763194657511887132892597299547190674773470014124957481616434241) (29742779353081435227469573036363790420168509818649621811876511844006252654213272518419521) := rfl
  have hBridge2 : q11EdgeS001G032082P08LogP3 = N3.frac (142041796791501139519973484167900416788620720648460901653455281) (2264832883374448111212238844546567690818099099075619027702629573041) := rfl
  have hBridge3 : q11EdgeS001G032082P08LogY = N3.frac (-22842099881) (114596853591) := rfl
  have hInt4 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22842099881 : Int) * (-22842099881 : Int) * (13132438852957089595281 : Int) = (521761526973580214161 : Int) * 114596853591 * 114596853591 := rfl
  have hBridge8 : (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogY) = N3.frac (521761526973580214161) (13132438852957089595281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P08LogY ^ 2) = (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogY) := pow_two q11EdgeS001G032082P08LogY
  have hBridge10 : (q11EdgeS001G032082P08LogY ^ 2) = N3.frac (521761526973580214161) (13132438852957089595281) := hBridge9.trans hBridge8
  have hInt11 : (2264832883374448111212238844546567690818099099075619027702629573041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29742779353081435227469573036363790420168509818649621811876511844006252654213272518419521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (142041796791501139519973484167900416788620720648460901653455281 : Int) * (521761526973580214161 : Int) * (29742779353081435227469573036363790420168509818649621811876511844006252654213272518419521 : Int) = (74111944788004621326763194657511887132892597299547190674773470014124957481616434241 : Int) * 2264832883374448111212238844546567690818099099075619027702629573041 * 13132438852957089595281 := rfl
  have hBridge15 : (q11EdgeS001G032082P08LogP3 * (q11EdgeS001G032082P08LogY ^ 2)) = N3.frac (74111944788004621326763194657511887132892597299547190674773470014124957481616434241) (29742779353081435227469573036363790420168509818649621811876511844006252654213272518419521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29742779353081435227469573036363790420168509818649621811876511844006252654213272518419521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29742779353081435227469573036363790420168509818649621811876511844006252654213272518419521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74111944788004621326763194657511887132892597299547190674773470014124957481616434241 : Int) * 29742779353081435227469573036363790420168509818649621811876511844006252654213272518419521 = (74111944788004621326763194657511887132892597299547190674773470014124957481616434241 : Int) * 29742779353081435227469573036363790420168509818649621811876511844006252654213272518419521 := rfl
  have hBridge19 : (q11EdgeS001G032082P08LogP3 * (q11EdgeS001G032082P08LogY ^ 2)) = q11EdgeS001G032082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P08LogY ^ 2) 3 q11EdgeS001G032082P08LogP3 q11EdgeS001G032082P08LogP4 q11EdgeS001G032082P08LogP3_exact hBridge19
theorem q11EdgeS001G032082P08LogP5_exact : (q11EdgeS001G032082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G032082P08LogP5 := by
  have hBridge1 : q11EdgeS001G032082P08LogP5 = N3.frac (38668761479570960797097856060306268609190760483360056461787459584356936406806195476229959034809953486801) (390595231171336570554715672432688919950921633198499951659545980412338476327048448873410816249742590971659880401) := rfl
  have hBridge2 : q11EdgeS001G032082P08LogP4 = N3.frac (74111944788004621326763194657511887132892597299547190674773470014124957481616434241) (29742779353081435227469573036363790420168509818649621811876511844006252654213272518419521) := rfl
  have hBridge3 : q11EdgeS001G032082P08LogY = N3.frac (-22842099881) (114596853591) := rfl
  have hInt4 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22842099881 : Int) * (-22842099881 : Int) * (13132438852957089595281 : Int) = (521761526973580214161 : Int) * 114596853591 * 114596853591 := rfl
  have hBridge8 : (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogY) = N3.frac (521761526973580214161) (13132438852957089595281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P08LogY ^ 2) = (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogY) := pow_two q11EdgeS001G032082P08LogY
  have hBridge10 : (q11EdgeS001G032082P08LogY ^ 2) = N3.frac (521761526973580214161) (13132438852957089595281) := hBridge9.trans hBridge8
  have hInt11 : (29742779353081435227469573036363790420168509818649621811876511844006252654213272518419521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (390595231171336570554715672432688919950921633198499951659545980412338476327048448873410816249742590971659880401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74111944788004621326763194657511887132892597299547190674773470014124957481616434241 : Int) * (521761526973580214161 : Int) * (390595231171336570554715672432688919950921633198499951659545980412338476327048448873410816249742590971659880401 : Int) = (38668761479570960797097856060306268609190760483360056461787459584356936406806195476229959034809953486801 : Int) * 29742779353081435227469573036363790420168509818649621811876511844006252654213272518419521 * 13132438852957089595281 := rfl
  have hBridge15 : (q11EdgeS001G032082P08LogP4 * (q11EdgeS001G032082P08LogY ^ 2)) = N3.frac (38668761479570960797097856060306268609190760483360056461787459584356936406806195476229959034809953486801) (390595231171336570554715672432688919950921633198499951659545980412338476327048448873410816249742590971659880401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (390595231171336570554715672432688919950921633198499951659545980412338476327048448873410816249742590971659880401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (390595231171336570554715672432688919950921633198499951659545980412338476327048448873410816249742590971659880401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38668761479570960797097856060306268609190760483360056461787459584356936406806195476229959034809953486801 : Int) * 390595231171336570554715672432688919950921633198499951659545980412338476327048448873410816249742590971659880401 = (38668761479570960797097856060306268609190760483360056461787459584356936406806195476229959034809953486801 : Int) * 390595231171336570554715672432688919950921633198499951659545980412338476327048448873410816249742590971659880401 := rfl
  have hBridge19 : (q11EdgeS001G032082P08LogP4 * (q11EdgeS001G032082P08LogY ^ 2)) = q11EdgeS001G032082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P08LogY ^ 2) 4 q11EdgeS001G032082P08LogP4 q11EdgeS001G032082P08LogP5 q11EdgeS001G032082P08LogP4_exact hBridge19
theorem q11EdgeS001G032082P08LogP6_exact : (q11EdgeS001G032082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G032082P08LogP6 := by
  have hBridge1 : q11EdgeS001G032082P08LogP6 = N3.frac (20175872035758103413401276988588812707364197538685172871240525247337487683302515530336273762689521353256841987940166266788961) (5129467989614216479641650442348396651788031196133674385594843362117557713384868694278154832400684115201884638921260019125777953987681) := rfl
  have hBridge2 : q11EdgeS001G032082P08LogP5 = N3.frac (38668761479570960797097856060306268609190760483360056461787459584356936406806195476229959034809953486801) (390595231171336570554715672432688919950921633198499951659545980412338476327048448873410816249742590971659880401) := rfl
  have hBridge3 : q11EdgeS001G032082P08LogY = N3.frac (-22842099881) (114596853591) := rfl
  have hInt4 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22842099881 : Int) * (-22842099881 : Int) * (13132438852957089595281 : Int) = (521761526973580214161 : Int) * 114596853591 * 114596853591 := rfl
  have hBridge8 : (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogY) = N3.frac (521761526973580214161) (13132438852957089595281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P08LogY ^ 2) = (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogY) := pow_two q11EdgeS001G032082P08LogY
  have hBridge10 : (q11EdgeS001G032082P08LogY ^ 2) = N3.frac (521761526973580214161) (13132438852957089595281) := hBridge9.trans hBridge8
  have hInt11 : (390595231171336570554715672432688919950921633198499951659545980412338476327048448873410816249742590971659880401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5129467989614216479641650442348396651788031196133674385594843362117557713384868694278154832400684115201884638921260019125777953987681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38668761479570960797097856060306268609190760483360056461787459584356936406806195476229959034809953486801 : Int) * (521761526973580214161 : Int) * (5129467989614216479641650442348396651788031196133674385594843362117557713384868694278154832400684115201884638921260019125777953987681 : Int) = (20175872035758103413401276988588812707364197538685172871240525247337487683302515530336273762689521353256841987940166266788961 : Int) * 390595231171336570554715672432688919950921633198499951659545980412338476327048448873410816249742590971659880401 * 13132438852957089595281 := rfl
  have hBridge15 : (q11EdgeS001G032082P08LogP5 * (q11EdgeS001G032082P08LogY ^ 2)) = N3.frac (20175872035758103413401276988588812707364197538685172871240525247337487683302515530336273762689521353256841987940166266788961) (5129467989614216479641650442348396651788031196133674385594843362117557713384868694278154832400684115201884638921260019125777953987681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5129467989614216479641650442348396651788031196133674385594843362117557713384868694278154832400684115201884638921260019125777953987681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5129467989614216479641650442348396651788031196133674385594843362117557713384868694278154832400684115201884638921260019125777953987681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20175872035758103413401276988588812707364197538685172871240525247337487683302515530336273762689521353256841987940166266788961 : Int) * 5129467989614216479641650442348396651788031196133674385594843362117557713384868694278154832400684115201884638921260019125777953987681 = (20175872035758103413401276988588812707364197538685172871240525247337487683302515530336273762689521353256841987940166266788961 : Int) * 5129467989614216479641650442348396651788031196133674385594843362117557713384868694278154832400684115201884638921260019125777953987681 := rfl
  have hBridge19 : (q11EdgeS001G032082P08LogP5 * (q11EdgeS001G032082P08LogY ^ 2)) = q11EdgeS001G032082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P08LogY ^ 2) 5 q11EdgeS001G032082P08LogP5 q11EdgeS001G032082P08LogP6 q11EdgeS001G032082P08LogP5_exact hBridge19
def q11EdgeS001G032082P08LogPositive : QI := ⟨((317854113787 : Rat) / 1099511627776), ((79463529345 : Rat) / 274877906944)⟩
theorem q11EdgeS001G032082P08LogPositive_exact : logPos q11EdgeS001G032082P08LogArgument q11EdgeS001G032082P08LogK = q11EdgeS001G032082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G032082P08LogArgument q11EdgeS001G032082P08LogK q11EdgeS001G032082P08LogDown q11EdgeS001G032082P08LogUp q11EdgeS001G032082P08LogY q11EdgeS001G032082P08LogH0 q11EdgeS001G032082P08LogP6 q11EdgeS001G032082P08LogPositive
    q11EdgeS001G032082P08LogDown_exact q11EdgeS001G032082P08LogUp_exact q11EdgeS001G032082P08LogY_exact q11EdgeS001G032082P08LogH0_exact q11EdgeS001G032082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P08LogDown = N3.frac (45877376855) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G032082P08LogUp = N3.frac (734038029681) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G032082P08LogY = N3.frac (-22842099881) (114596853591) := rfl
  have hBridge7 : q11EdgeS001G032082P08LogH0 = N3.frac (16935509833648842334281749763947438401867734977420267868197389941324804555301585628967022952946529126823268688748) (16708796000107175518173948209620581575678314309046942376547244717638923709545961424029240472905655280454339328265) := rfl
  have hBridge8 : q11EdgeS001G032082P08LogP6 = N3.frac (20175872035758103413401276988588812707364197538685172871240525247337487683302515530336273762689521353256841987940166266788961) (5129467989614216479641650442348396651788031196133674385594843362117557713384868694278154832400684115201884638921260019125777953987681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (45877376855 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45877376854 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G032082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (114596853591 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114596853590 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-22842099881 : Int) * 1 < (0 : Int) * 114596853591 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22842099880 rfl
  have hBridge16 : q11EdgeS001G032082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G032082P08LogY) = N3.frac (22842099881) (114596853591) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-22842099881) (114596853591))
  have hInt18 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16708796000107175518173948209620581575678314309046942376547244717638923709545961424029240472905655280454339328265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1914775448906168413164719502648306364488279871387532782271398195001715875545657150394812739776500980530141967961817493049615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-22842099881 : Int) * (16935509833648842334281749763947438401867734977420267868197389941324804555301585628967022952946529126823268688748 : Int) * (1914775448906168413164719502648306364488279871387532782271398195001715875545657150394812739776500980530141967961817493049615 : Int) = (-386842607155864551279684918503535560809557819305471038359139724463245915115002607014538945146424181567172819623281716838988 : Int) * 114596853591 * 16708796000107175518173948209620581575678314309046942376547244717638923709545961424029240472905655280454339328265 := rfl
  have hBridge22 : (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogH0) = N3.frac (-386842607155864551279684918503535560809557819305471038359139724463245915115002607014538945146424181567172819623281716838988) (1914775448906168413164719502648306364488279871387532782271398195001715875545657150394812739776500980530141967961817493049615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1914775448906168413164719502648306364488279871387532782271398195001715875545657150394812739776500980530141967961817493049615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1914775448906168413164719502648306364488279871387532782271398195001715875545657150394812739776500980530141967961817493049615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-386842607155864551279684918503535560809557819305471038359139724463245915115002607014538945146424181567172819623281716838988 : Int) * (1914775448906168413164719502648306364488279871387532782271398195001715875545657150394812739776500980530141967961817493049615 : Int) = (-773685214311729102559369837007071121619115638610942076718279448926491830230005214029077890292848363134345639246563433677976 : Int) * 1 * 1914775448906168413164719502648306364488279871387532782271398195001715875545657150394812739776500980530141967961817493049615 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogH0)) = N3.frac (-773685214311729102559369837007071121619115638610942076718279448926491830230005214029077890292848363134345639246563433677976) (1914775448906168413164719502648306364488279871387532782271398195001715875545657150394812739776500980530141967961817493049615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5129467989614216479641650442348396651788031196133674385594843362117557713384868694278154832400684115201884638921260019125777953987681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (587820892205541474489673647887399597318547619349471288830879144213163957011258538792953048758250340598029751373731534588998636007101814174612471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22842099881 : Int) * (20175872035758103413401276988588812707364197538685172871240525247337487683302515530336273762689521353256841987940166266788961 : Int) * (587820892205541474489673647887399597318547619349471288830879144213163957011258538792953048758250340598029751373731534588998636007101814174612471 : Int) = (460859284227061401724039002906292557100815024422061080138627630074585122977603355682494850804713737943175069335163875317740340310213641 : Int) * 114596853591 * 5129467989614216479641650442348396651788031196133674385594843362117557713384868694278154832400684115201884638921260019125777953987681 := rfl
  have hBridge32 : ((-q11EdgeS001G032082P08LogY) * q11EdgeS001G032082P08LogP6) = N3.frac (460859284227061401724039002906292557100815024422061080138627630074585122977603355682494850804713737943175069335163875317740340310213641) (587820892205541474489673647887399597318547619349471288830879144213163957011258538792953048758250340598029751373731534588998636007101814174612471) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (114596853591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-22842099881 : Int) * (-22842099881 : Int) * (13132438852957089595281 : Int) = (521761526973580214161 : Int) * 114596853591 * 114596853591 := rfl
  have hBridge37 : (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogY) = N3.frac (521761526973580214161) (13132438852957089595281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G032082P08LogY ^ 2) = (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogY) := pow_two q11EdgeS001G032082P08LogY
  have hBridge39 : (q11EdgeS001G032082P08LogY ^ 2) = N3.frac (521761526973580214161) (13132438852957089595281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 13132438852957089595281 - (521761526973580214161 : Int) * 1) * (13132438852957089595281 : Int) = (12610677325983509381120 : Int) * 1 * 13132438852957089595281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G032082P08LogY ^ 2)) = N3.frac (12610677325983509381120) (13132438852957089595281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (587820892205541474489673647887399597318547619349471288830879144213163957011258538792953048758250340598029751373731534588998636007101814174612471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13132438852957089595281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (564466332573605774273728104912024941118862586398006002706421036325105692130686414496716135565408736933268708903857591678558230487624482469969920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12610677325983509381120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (460859284227061401724039002906292557100815024422061080138627630074585122977603355682494850804713737943175069335163875317740340310213641 : Int) * 13132438852957089595281 * (564466332573605774273728104912024941118862586398006002706421036325105692130686414496716135565408736933268708903857591678558230487624482469969920 : Int) = (460859284227061401724039002906292557100815024422061080138627630074585122977603355682494850804713737943175069335163875317740340310213641 : Int) * 587820892205541474489673647887399597318547619349471288830879144213163957011258538792953048758250340598029751373731534588998636007101814174612471 * (12610677325983509381120 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G032082P08LogY) * q11EdgeS001G032082P08LogP6) / ((1 : Rat) - (q11EdgeS001G032082P08LogY ^ 2))) = N3.frac (460859284227061401724039002906292557100815024422061080138627630074585122977603355682494850804713737943175069335163875317740340310213641) (564466332573605774273728104912024941118862586398006002706421036325105692130686414496716135565408736933268708903857591678558230487624482469969920) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (564466332573605774273728104912024941118862586398006002706421036325105692130686414496716135565408736933268708903857591678558230487624482469969920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (282233166286802887136864052456012470559431293199003001353210518162552846065343207248358067782704368466634354451928795839279115243812241234984960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (460859284227061401724039002906292557100815024422061080138627630074585122977603355682494850804713737943175069335163875317740340310213641 : Int) * (282233166286802887136864052456012470559431293199003001353210518162552846065343207248358067782704368466634354451928795839279115243812241234984960 : Int) = (460859284227061401724039002906292557100815024422061080138627630074585122977603355682494850804713737943175069335163875317740340310213641 : Int) * 1 * 564466332573605774273728104912024941118862586398006002706421036325105692130686414496716135565408736933268708903857591678558230487624482469969920 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G032082P08LogY) * q11EdgeS001G032082P08LogP6) / ((1 : Rat) - (q11EdgeS001G032082P08LogY ^ 2)))) = N3.frac (460859284227061401724039002906292557100815024422061080138627630074585122977603355682494850804713737943175069335163875317740340310213641) (282233166286802887136864052456012470559431293199003001353210518162552846065343207248358067782704368466634354451928795839279115243812241234984960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G032082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G032082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G032082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G032082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((734038029681 : Int) * 68719476736 - (45877376855 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS001G032082P08LogUp - q11EdgeS001G032082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734038029680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (45877376855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (734038029680 : Int) = (1 : Int) * 1099511627776 * (45877376855 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G032082P08LogUp - q11EdgeS001G032082P08LogDown) / q11EdgeS001G032082P08LogDown) = N3.frac (1) (734038029680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1914775448906168413164719502648306364488279871387532782271398195001715875545657150394812739776500980530141967961817493049615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (282233166286802887136864052456012470559431293199003001353210518162552846065343207248358067782704368466634354451928795839279115243812241234984960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4346390760816764461907706407822592046615241915264646220839441979703313829406285391624714243853647274386169058559703455924898374754708515018768384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-773685214311729102559369837007071121619115638610942076718279448926491830230005214029077890292848363134345639246563433677976 : Int) * 282233166286802887136864052456012470559431293199003001353210518162552846065343207248358067782704368466634354451928795839279115243812241234984960 - (460859284227061401724039002906292557100815024422061080138627630074585122977603355682494850804713737943175069335163875317740340310213641 : Int) * 1914775448906168413164719502648306364488279871387532782271398195001715875545657150394812739776500980530141967961817493049615) * (4346390760816764461907706407822592046615241915264646220839441979703313829406285391624714243853647274386169058559703455924898374754708515018768384 : Int) = (-1756205033219763558566289813275070413769878738561393011313024724161215868551764178646984013384635662430005109859451986220662982443977942181448433 : Int) * 1914775448906168413164719502648306364488279871387532782271398195001715875545657150394812739776500980530141967961817493049615 * 282233166286802887136864052456012470559431293199003001353210518162552846065343207248358067782704368466634354451928795839279115243812241234984960 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082P08LogY) * q11EdgeS001G032082P08LogP6) / ((1 : Rat) - (q11EdgeS001G032082P08LogY ^ 2))))) = N3.frac (-1756205033219763558566289813275070413769878738561393011313024724161215868551764178646984013384635662430005109859451986220662982443977942181448433) (4346390760816764461907706407822592046615241915264646220839441979703313829406285391624714243853647274386169058559703455924898374754708515018768384) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G032082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4346390760816764461907706407822592046615241915264646220839441979703313829406285391624714243853647274386169058559703455924898374754708515018768384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2072520618828184348062375263129516623790379483825991735858651151515633501723425575077397462775062215035519151000835159265946566941599137792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1756205033219763558566289813275070413769878738561393011313024724161215868551764178646984013384635662430005109859451986220662982443977942181448433 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4346390760816764461907706407822592046615241915264646220839441979703313829406285391624714243853647274386169058559703455924898374754708515018768384) * (2072520618828184348062375263129516623790379483825991735858651151515633501723425575077397462775062215035519151000835159265946566941599137792000000000000000000000 : Int) = (599138006330572292490953216475872696999034706500544735026675100523345185164830546808261828454141576835771521379758576455316239261371087595035648518841731234139 : Int) * 4346390760816764461907706407822592046615241915264646220839441979703313829406285391624714243853647274386169058559703455924898374754708515018768384 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082P08LogY) * q11EdgeS001G032082P08LogP6) / ((1 : Rat) - (q11EdgeS001G032082P08LogY ^ 2))))) + ((q11EdgeS001G032082P08LogK : Rat) * L2.lo)) = N3.frac (599138006330572292490953216475872696999034706500544735026675100523345185164830546808261828454141576835771521379758576455316239261371087595035648518841731234139) (2072520618828184348062375263129516623790379483825991735858651151515633501723425575077397462775062215035519151000835159265946566941599137792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1914775448906168413164719502648306364488279871387532782271398195001715875545657150394812739776500980530141967961817493049615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (282233166286802887136864052456012470559431293199003001353210518162552846065343207248358067782704368466634354451928795839279115243812241234984960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (21731953804083822309538532039112960233076209576323231104197209898516569147031426958123571219268236371930845292798517279624491873773542575093841920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-773685214311729102559369837007071121619115638610942076718279448926491830230005214029077890292848363134345639246563433677976 : Int) * 282233166286802887136864052456012470559431293199003001353210518162552846065343207248358067782704368466634354451928795839279115243812241234984960 + (460859284227061401724039002906292557100815024422061080138627630074585122977603355682494850804713737943175069335163875317740340310213641 : Int) * 1914775448906168413164719502648306364488279871387532782271398195001715875545657150394812739776500980530141967961817493049615) * (21731953804083822309538532039112960233076209576323231104197209898516569147031426958123571219268236371930845292798517279624491873773542575093841920 : Int) = (-8781025095126488021863993200873345621280339899281451295567717279457424311272711954684003291818971288224109906048299253488078113287877303134341451 : Int) * 1914775448906168413164719502648306364488279871387532782271398195001715875545657150394812739776500980530141967961817493049615 * 282233166286802887136864052456012470559431293199003001353210518162552846065343207248358067782704368466634354451928795839279115243812241234984960 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P08LogY) * q11EdgeS001G032082P08LogP6) / ((1 : Rat) - (q11EdgeS001G032082P08LogY ^ 2))))) = N3.frac (-8781025095126488021863993200873345621280339899281451295567717279457424311272711954684003291818971288224109906048299253488078113287877303134341451) (21731953804083822309538532039112960233076209576323231104197209898516569147031426958123571219268236371930845292798517279624491873773542575093841920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (21731953804083822309538532039112960233076209576323231104197209898516569147031426958123571219268236371930845292798517279624491873773542575093841920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734038029680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (21731953804083822309538532039112960233076209576323231104197209898516569147031426958123571219268236371930845292798517279624491873773542575093841920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8781025095126488021863993200873345621280339899281451295567717279457424311272711954684003291818971288224109906048299253488078113287877303134341451 : Int) * 734038029680 + (1 : Int) * 21731953804083822309538532039112960233076209576323231104197209898516569147031426958123571219268236371930845292798517279624491873773542575093841920) * (21731953804083822309538532039112960233076209576323231104197209898516569147031426958123571219268236371930845292798517279624491873773542575093841920 : Int) = (-8781025095096881989307944636567387151230743598870494351405260937466283553435299073426333918802183901084726677829819240507399004014149609704933707 : Int) * 21731953804083822309538532039112960233076209576323231104197209898516569147031426958123571219268236371930845292798517279624491873773542575093841920 * 734038029680 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P08LogY) * q11EdgeS001G032082P08LogP6) / ((1 : Rat) - (q11EdgeS001G032082P08LogY ^ 2))))) + ((q11EdgeS001G032082P08LogUp - q11EdgeS001G032082P08LogDown) / q11EdgeS001G032082P08LogDown)) = N3.frac (-8781025095096881989307944636567387151230743598870494351405260937466283553435299073426333918802183901084726677829819240507399004014149609704933707) (21731953804083822309538532039112960233076209576323231104197209898516569147031426958123571219268236371930845292798517279624491873773542575093841920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G032082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21731953804083822309538532039112960233076209576323231104197209898516569147031426958123571219268236371930845292798517279624491873773542575093841920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2072520618828184348062375263129516623790379483825991735858651151515633501723425575077397462775062215035519151000835159265946566941599137792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8781025095096881989307944636567387151230743598870494351405260937466283553435299073426333918802183901084726677829819240507399004014149609704933707 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 21731953804083822309538532039112960233076209576323231104197209898516569147031426958123571219268236371930845292798517279624491873773542575093841920) * (2072520618828184348062375263129516623790379483825991735858651151515633501723425575077397462775062215035519151000835159265946566941599137792000000000000000000000 : Int) = (599138013101844551587598226814851344224241904259751856436371573923091032907647379322748400459225217699516490050289747011179310082993804353948016327543584278181 : Int) * 21731953804083822309538532039112960233076209576323231104197209898516569147031426958123571219268236371930845292798517279624491873773542575093841920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P08LogY) * q11EdgeS001G032082P08LogP6) / ((1 : Rat) - (q11EdgeS001G032082P08LogY ^ 2))))) + ((q11EdgeS001G032082P08LogUp - q11EdgeS001G032082P08LogDown) / q11EdgeS001G032082P08LogDown)) + ((q11EdgeS001G032082P08LogK : Rat) * L2.hi)) = N3.frac (599138013101844551587598226814851344224241904259751856436371573923091032907647379322748400459225217699516490050289747011179310082993804353948016327543584278181) (2072520618828184348062375263129516623790379483825991735858651151515633501723425575077397462775062215035519151000835159265946566941599137792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2072520618828184348062375263129516623790379483825991735858651151515633501723425575077397462775062215035519151000835159265946566941599137792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (317854113787 : Int) * 2072520618828184348062375263129516623790379483825991735858651151515633501723425575077397462775062215035519151000835159265946566941599137792000000000000000000000 ≤ (599138006330572292490953216475872696999034706500544735026675100523345185164830546808261828454141576835771521379758576455316239261371087595035648518841731234139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77571698741312940986248650988528757195246922148791295322945463127988044283119904089556831554354428245244210932858876199739511721667061395475315366073271844864 rfl
  have hInt115 : (599138006330572292490953216475872696999034706500544735026675100523345185164830546808261828454141576835771521379758576455316239261371087595035648518841731234139 : Int) * 1099511627776 < ((317854113787 : Int)+1) * 2072520618828184348062375263129516623790379483825991735858651151515633501723425575077397462775062215035519151000835159265946566941599137792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1994948920086871407076126612140987866595132561677200440535705688387645457440305670987840631220707786790274940067976283066207055219932076396524684633926728155135 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082P08LogY) * q11EdgeS001G032082P08LogP6) / ((1 : Rat) - (q11EdgeS001G032082P08LogY ^ 2))))) + ((q11EdgeS001G032082P08LogK : Rat) * L2.lo))) = N3.frac (317854113787) 1099511627776 := root129_rdn_cert (317854113787 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2072520618828184348062375263129516623790379483825991735858651151515633501723425575077397462775062215035519151000835159265946566941599137792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((317854117380 : Int)-1) * 2072520618828184348062375263129516623790379483825991735858651151515633501723425575077397462775062215035519151000835159265946566941599137792000000000000000000000 < (599138013101844551587598226814851344224241904259751856436371573923091032907647379322748400459225217699516490050289747011179310082993804353948016327543584278181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 676092581728113319173065441658847769249502771493105348889251015374040783153948112281616656655699146926303796356654532568034098828696597215671933288233310355455 rfl
  have hInt119 : (599138013101844551587598226814851344224241904259751856436371573923091032907647379322748400459225217699516490050289747011179310082993804353948016327543584278181 : Int) * 1099511627776 ≤ (317854117380 : Int) * 2072520618828184348062375263129516623790379483825991735858651151515633501723425575077397462775062215035519151000835159265946566941599137792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1396428037100071028889309821470668854540876712332886386969400136141592718569477462795780806119363068109215354644180626697912468112902540576328066711766689644544 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P08LogY) * q11EdgeS001G032082P08LogP6) / ((1 : Rat) - (q11EdgeS001G032082P08LogY ^ 2))))) + ((q11EdgeS001G032082P08LogUp - q11EdgeS001G032082P08LogDown) / q11EdgeS001G032082P08LogDown)) + ((q11EdgeS001G032082P08LogK : Rat) * L2.hi))) = N3.frac (317854117380) 1099511627776 := root129_rup_cert (317854117380 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G032082P08LogPositive.lo = N3.frac (317854113787) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G032082P08LogPositive.hi = N3.frac (79463529345) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (317854113787 : Int) * 1099511627776 = (317854113787 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082P08LogY) * q11EdgeS001G032082P08LogP6) / ((1 : Rat) - (q11EdgeS001G032082P08LogY ^ 2))))) + ((q11EdgeS001G032082P08LogK : Rat) * L2.lo))) = q11EdgeS001G032082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (317854117380 : Int) * 274877906944 = (79463529345 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G032082P08LogY * q11EdgeS001G032082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P08LogY) * q11EdgeS001G032082P08LogP6) / ((1 : Rat) - (q11EdgeS001G032082P08LogY ^ 2))))) + ((q11EdgeS001G032082P08LogUp - q11EdgeS001G032082P08LogDown) / q11EdgeS001G032082P08LogDown)) + ((q11EdgeS001G032082P08LogK : Rat) * L2.hi))) = q11EdgeS001G032082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G032082P08LogValue : QI := ⟨((317854113787 : Rat) / 1099511627776), ((79463529345 : Rat) / 274877906944)⟩
theorem q11EdgeS001G032082P08LogValue_exact : logI q11EdgeS001G032082P08LogArgument = q11EdgeS001G032082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G032082P08LogArgument q11EdgeS001G032082P08LogK q11EdgeS001G032082P08LogPositive q11EdgeS001G032082P08LogValue q11EdgeS001G032082P08LogK_exact q11EdgeS001G032082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P08LogArgument = N3.frac (33587362553742291773702724330800544485227841) (25155165114707730163477834798061346025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25155165114707730163477834798061346025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25155165114707730163477834798061346024999999 rfl
  have hInt7 : (0 : Int) * 25155165114707730163477834798061346025000000 < (33587362553742291773702724330800544485227841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33587362553742291773702724330800544485227840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G032082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082P08LogPositive.lo = N3.frac (317854113787) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G032082P08LogPositive.hi = N3.frac (79463529345) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G032082P08LogValue.lo = N3.frac (317854113787) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G032082P08LogValue.hi = N3.frac (79463529345) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (317854113787 : Int) * 1099511627776 = (317854113787 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G032082P08LogPositive.lo = q11EdgeS001G032082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79463529345 : Int) * 274877906944 = (79463529345 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G032082P08LogPositive.hi = q11EdgeS001G032082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G032082P08AtanMagnitude : Rat := ((822901055419838417897 : Rat) / 91050709150000000000)
def q11EdgeS001G032082P08AtanReduced : Rat := ((91050709150000000000 : Rat) / 822901055419838417897)
def q11EdgeS001G032082P08AtanRatio : Rat := ((91050709150000000000 : Rat) / 822901055419838417897)
def q11EdgeS001G032082P08AtanDown : Rat := ((121656562193 : Rat) / 1099511627776)
def q11EdgeS001G032082P08AtanUp : Rat := ((60828281097 : Rat) / 549755813888)
def q11EdgeS001G032082P08AtanIndex : Nat := 0
theorem q11EdgeS001G032082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G032082P08AtanArgument = q11EdgeS001G032082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G032082P08AtanArgument = N3.frac (822901055419838417897) (91050709150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (91050709150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91050709149999999999 rfl
  have hInt5 : (0 : Int) * 91050709150000000000 ≤ (822901055419838417897 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 822901055419838417897 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G032082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G032082P08AtanMagnitude = N3.frac (822901055419838417897) (91050709150000000000) := rfl
  have hInt8 : (91050709150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91050709150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (822901055419838417897 : Int) * 91050709150000000000 = (822901055419838417897 : Int) * 91050709150000000000 := rfl
  have hBridge11 : q11EdgeS001G032082P08AtanArgument = q11EdgeS001G032082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G032082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G032082P08AtanMagnitude = q11EdgeS001G032082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G032082P08AtanMagnitude = N3.frac (822901055419838417897) (91050709150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (91050709150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91050709149999999999 rfl
  have hInt5 : (1 : Int) * 91050709150000000000 < (822901055419838417897 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 731850346269838417896 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G032082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (91050709150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (822901055419838417897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (822901055419838417897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 91050709150000000000 * (822901055419838417897 : Int) = (91050709150000000000 : Int) * 1 * (822901055419838417897 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G032082P08AtanMagnitude) = N3.frac (91050709150000000000) (822901055419838417897) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G032082P08AtanReduced = N3.frac (91050709150000000000) (822901055419838417897) := rfl
  have hInt14 : (822901055419838417897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (822901055419838417897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (91050709150000000000 : Int) * 822901055419838417897 = (91050709150000000000 : Int) * 822901055419838417897 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G032082P08AtanMagnitude) = q11EdgeS001G032082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G032082P08AtanIndex_exact : atIdx q11EdgeS001G032082P08AtanReduced = q11EdgeS001G032082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G032082P08AtanReduced = N3.frac (91050709150000000000) (822901055419838417897) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (822901055419838417897 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 822901055419838417896 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (91050709150000000000 : Int) * 8 < (1 : Int) * 822901055419838417897 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94495382219838417896 rfl
  have hBridge13 : q11EdgeS001G032082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G032082P08AtanIndex]
theorem q11EdgeS001G032082P08AtanRatio_exact : (q11EdgeS001G032082P08AtanReduced - (q11EdgeS001G032082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G032082P08AtanReduced * ((q11EdgeS001G032082P08AtanIndex : Rat) / 4)) = q11EdgeS001G032082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G032082P08AtanReduced = N3.frac (91050709150000000000) (822901055419838417897) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G032082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G032082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G032082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G032082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (822901055419838417897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (822901055419838417897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((91050709150000000000 : Int) * 1 - (0 : Int) * 822901055419838417897) * (822901055419838417897 : Int) = (91050709150000000000 : Int) * 822901055419838417897 * 1 := rfl
  have hBridge16 : (q11EdgeS001G032082P08AtanReduced - ((q11EdgeS001G032082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (91050709150000000000) (822901055419838417897) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (822901055419838417897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91050709150000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 822901055419838417897 * 1 := rfl
  have hBridge22 : (q11EdgeS001G032082P08AtanReduced * ((q11EdgeS001G032082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G032082P08AtanReduced * ((q11EdgeS001G032082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (822901055419838417897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (822901055419838417897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (91050709150000000000 : Int) * 1 * (822901055419838417897 : Int) = (91050709150000000000 : Int) * 822901055419838417897 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082P08AtanReduced - ((q11EdgeS001G032082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082P08AtanReduced * ((q11EdgeS001G032082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (91050709150000000000) (822901055419838417897) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G032082P08AtanRatio = N3.frac (91050709150000000000) (822901055419838417897) := rfl
  have hInt35 : (822901055419838417897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (822901055419838417897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (91050709150000000000 : Int) * 822901055419838417897 = (91050709150000000000 : Int) * 822901055419838417897 := rfl
  have hBridge38 : ((q11EdgeS001G032082P08AtanReduced - ((q11EdgeS001G032082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082P08AtanReduced * ((q11EdgeS001G032082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G032082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G032082P08AtanDown_exact : rdn q11EdgeS001G032082P08AtanRatio = q11EdgeS001G032082P08AtanDown := by
  have hBridge1 : q11EdgeS001G032082P08AtanRatio = N3.frac (91050709150000000000) (822901055419838417897) := rfl
  have hInt2 : 0 < (822901055419838417897 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (121656562193 : Int) * 822901055419838417897 ≤ (91050709150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 306725137502895231879 rfl
  have hInt4 : (91050709150000000000 : Int) * 1099511627776 < ((121656562193 : Int)+1) * 822901055419838417897 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 516175917916943186017 rfl
  have hBridge5 : (rdn q11EdgeS001G032082P08AtanRatio) = N3.frac (121656562193) 1099511627776 := root129_rdn_cert (121656562193 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082P08AtanDown = N3.frac (121656562193) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121656562193 : Int) * 1099511627776 = (121656562193 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G032082P08AtanRatio) = q11EdgeS001G032082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G032082P08AtanUp_exact : rup q11EdgeS001G032082P08AtanRatio = q11EdgeS001G032082P08AtanUp := by
  have hBridge1 : q11EdgeS001G032082P08AtanRatio = N3.frac (91050709150000000000) (822901055419838417897) := rfl
  have hInt2 : 0 < (822901055419838417897 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((121656562194 : Int)-1) * 822901055419838417897 < (91050709150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306725137502895231878 rfl
  have hInt4 : (91050709150000000000 : Int) * 1099511627776 ≤ (121656562194 : Int) * 822901055419838417897 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 516175917916943186018 rfl
  have hBridge5 : (rup q11EdgeS001G032082P08AtanRatio) = N3.frac (121656562194) 1099511627776 := root129_rup_cert (121656562194 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082P08AtanUp = N3.frac (60828281097) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121656562194 : Int) * 549755813888 = (60828281097 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G032082P08AtanRatio) = q11EdgeS001G032082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G032082P08AtanH0 : Rat := ((8911248364204282260363276279773043117594248764911439760240556247683385154860373482774943114679079866105496404629939825647333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G032082P08AtanH1 : Rat := ((2449100121534604519236469388701841039815903864166973217203147638286528014880666395572498804096877243 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G032082P08AtanH2 : Rat := ((1213818756391764943480336234058836915735981554760818455457175192727658082213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G032082P08AtanH3 : Rat := ((143324740640391185741814032948628948114372590666239 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G032082P08AtanH4 : Rat := ((13164981143639347429044695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G032082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082P08AtanP1 : Rat := ((14800319124619276969249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G032082P08AtanP2 : Rat := ((219049446190571120918440973200394226891624001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G032082P08AtanP3 : Rat := ((3242001707691570986563887172165722991800939946179136489322947345249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G032082P08AtanP4 : Rat := ((47982659876395912957884364854605455441329124692535967478911912228677625921829811159248001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G032082P08AtanP5 : Rat := ((710158678618724462930775429667979638089196703150488315611889724181771524486994464377454123902148225357241721249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G032082P08AtanP6 : Rat := ((10510575072675062487381862982890301864228358972052844883345236380633076385404392476463847345838339767854105261331848369325376802872001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G032082P08AtanH6_exact : hsum (-q11EdgeS001G032082P08AtanDown ^ 2) 6 0 = q11EdgeS001G032082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G032082P08AtanDown = N3.frac (121656562193) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121656562193 : Int) * (121656562193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14800319124619276969249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanDown) = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P08AtanDown ^ 2) = (q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanDown) := pow_two q11EdgeS001G032082P08AtanDown
  have hBridge8 : (q11EdgeS001G032082P08AtanDown ^ 2) = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P08AtanDown ^ 2)) = N3.frac (-14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G032082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G032082P08AtanH5_exact : hsum (-q11EdgeS001G032082P08AtanDown ^ 2) 5 1 = q11EdgeS001G032082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G032082P08AtanDown = N3.frac (121656562193) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121656562193 : Int) * (121656562193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14800319124619276969249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanDown) = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P08AtanDown ^ 2) = (q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanDown) := pow_two q11EdgeS001G032082P08AtanDown
  have hBridge8 : (q11EdgeS001G032082P08AtanDown ^ 2) = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P08AtanDown ^ 2)) = N3.frac (-14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14800319124619276969249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P08AtanDown ^ 2)) * q11EdgeS001G032082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082P08AtanDown ^ 2)) * q11EdgeS001G032082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082P08AtanDown ^ 2)) * q11EdgeS001G032082P08AtanH6)) = q11EdgeS001G032082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P08AtanDown ^ 2) 5 0 q11EdgeS001G032082P08AtanH6 q11EdgeS001G032082P08AtanH5 q11EdgeS001G032082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1f91bc693f6fc03d : q11EdgeS001G032082P08AtanH4 = N3.frac (13164981143639347429044695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G032082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P08AtanH4_exact : hsum (-q11EdgeS001G032082P08AtanDown ^ 2) 4 2 = q11EdgeS001G032082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G032082P08AtanDown = N3.frac (121656562193) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121656562193 : Int) * (121656562193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14800319124619276969249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanDown) = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P08AtanDown ^ 2) = (q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanDown) := pow_two q11EdgeS001G032082P08AtanDown
  have hBridge8 : (q11EdgeS001G032082P08AtanDown ^ 2) = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P08AtanDown ^ 2)) = N3.frac (-14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P08AtanH4 = N3.frac (13164981143639347429044695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1f91bc693f6fc03d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14800319124619276969249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14800319124619276969249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P08AtanDown ^ 2)) * q11EdgeS001G032082P08AtanH5) = N3.frac (-14800319124619276969249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14800319124619276969249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13164981143639347429044695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082P08AtanDown ^ 2)) * q11EdgeS001G032082P08AtanH5)) = N3.frac (13164981143639347429044695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13164981143639347429044695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13164981143639347429044695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082P08AtanDown ^ 2)) * q11EdgeS001G032082P08AtanH5)) = q11EdgeS001G032082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P08AtanDown ^ 2) 4 1 q11EdgeS001G032082P08AtanH5 q11EdgeS001G032082P08AtanH4 q11EdgeS001G032082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3e6030dba615e442 : q11EdgeS001G032082P08AtanH3 = N3.frac (143324740640391185741814032948628948114372590666239) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G032082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P08AtanH3_exact : hsum (-q11EdgeS001G032082P08AtanDown ^ 2) 3 3 = q11EdgeS001G032082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G032082P08AtanDown = N3.frac (121656562193) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121656562193 : Int) * (121656562193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14800319124619276969249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanDown) = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P08AtanDown ^ 2) = (q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanDown) := pow_two q11EdgeS001G032082P08AtanDown
  have hBridge8 : (q11EdgeS001G032082P08AtanDown ^ 2) = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P08AtanDown ^ 2)) = N3.frac (-14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P08AtanH3 = N3.frac (143324740640391185741814032948628948114372590666239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3e6030dba615e442
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P08AtanH4 = N3.frac (13164981143639347429044695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1f91bc693f6fc03d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14800319124619276969249 : Int) * (13164981143639347429044695 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-194845922195457594335823641469010118794961584055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P08AtanDown ^ 2)) * q11EdgeS001G032082P08AtanH4) = N3.frac (-194845922195457594335823641469010118794961584055) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-194845922195457594335823641469010118794961584055 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143324740640391185741814032948628948114372590666239 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082P08AtanDown ^ 2)) * q11EdgeS001G032082P08AtanH4)) = N3.frac (143324740640391185741814032948628948114372590666239) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143324740640391185741814032948628948114372590666239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143324740640391185741814032948628948114372590666239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082P08AtanDown ^ 2)) * q11EdgeS001G032082P08AtanH4)) = q11EdgeS001G032082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P08AtanDown ^ 2) 3 2 q11EdgeS001G032082P08AtanH4 q11EdgeS001G032082P08AtanH3 q11EdgeS001G032082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e170a6d909f5e9b5 : q11EdgeS001G032082P08AtanH2 = N3.frac (1213818756391764943480336234058836915735981554760818455457175192727658082213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G032082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P08AtanH2_exact : hsum (-q11EdgeS001G032082P08AtanDown ^ 2) 2 4 = q11EdgeS001G032082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G032082P08AtanDown = N3.frac (121656562193) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121656562193 : Int) * (121656562193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14800319124619276969249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanDown) = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P08AtanDown ^ 2) = (q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanDown) := pow_two q11EdgeS001G032082P08AtanDown
  have hBridge8 : (q11EdgeS001G032082P08AtanDown ^ 2) = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P08AtanDown ^ 2)) = N3.frac (-14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P08AtanH2 = N3.frac (1213818756391764943480336234058836915735981554760818455457175192727658082213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e170a6d909f5e9b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P08AtanH3 = N3.frac (143324740640391185741814032948628948114372590666239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3e6030dba615e442
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14800319124619276969249 : Int) * (143324740640391185741814032948628948114372590666239 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2121251899931079384177786791201123146492957154797096504219580953625484511 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P08AtanDown ^ 2)) * q11EdgeS001G032082P08AtanH3) = N3.frac (-2121251899931079384177786791201123146492957154797096504219580953625484511) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2121251899931079384177786791201123146492957154797096504219580953625484511 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213818756391764943480336234058836915735981554760818455457175192727658082213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082P08AtanDown ^ 2)) * q11EdgeS001G032082P08AtanH3)) = N3.frac (1213818756391764943480336234058836915735981554760818455457175192727658082213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213818756391764943480336234058836915735981554760818455457175192727658082213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213818756391764943480336234058836915735981554760818455457175192727658082213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082P08AtanDown ^ 2)) * q11EdgeS001G032082P08AtanH3)) = q11EdgeS001G032082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P08AtanDown ^ 2) 2 3 q11EdgeS001G032082P08AtanH3 q11EdgeS001G032082P08AtanH2 q11EdgeS001G032082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_35ae4e95bdfbfe68 : q11EdgeS001G032082P08AtanH1 = N3.frac (2449100121534604519236469388701841039815903864166973217203147638286528014880666395572498804096877243) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G032082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P08AtanH1_exact : hsum (-q11EdgeS001G032082P08AtanDown ^ 2) 1 5 = q11EdgeS001G032082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G032082P08AtanDown = N3.frac (121656562193) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121656562193 : Int) * (121656562193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14800319124619276969249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanDown) = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P08AtanDown ^ 2) = (q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanDown) := pow_two q11EdgeS001G032082P08AtanDown
  have hBridge8 : (q11EdgeS001G032082P08AtanDown ^ 2) = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P08AtanDown ^ 2)) = N3.frac (-14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P08AtanH1 = N3.frac (2449100121534604519236469388701841039815903864166973217203147638286528014880666395572498804096877243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_35ae4e95bdfbfe68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P08AtanH2 = N3.frac (1213818756391764943480336234058836915735981554760818455457175192727658082213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e170a6d909f5e9b5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14800319124619276969249 : Int) * (1213818756391764943480336234058836915735981554760818455457175192727658082213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-17964904954046625929780681923991652550219859154960732085685418748135768395973439704022406314868037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P08AtanDown ^ 2)) * q11EdgeS001G032082P08AtanH2) = N3.frac (-17964904954046625929780681923991652550219859154960732085685418748135768395973439704022406314868037) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-17964904954046625929780681923991652550219859154960732085685418748135768395973439704022406314868037 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2449100121534604519236469388701841039815903864166973217203147638286528014880666395572498804096877243 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082P08AtanDown ^ 2)) * q11EdgeS001G032082P08AtanH2)) = N3.frac (2449100121534604519236469388701841039815903864166973217203147638286528014880666395572498804096877243) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2449100121534604519236469388701841039815903864166973217203147638286528014880666395572498804096877243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2449100121534604519236469388701841039815903864166973217203147638286528014880666395572498804096877243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082P08AtanDown ^ 2)) * q11EdgeS001G032082P08AtanH2)) = q11EdgeS001G032082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P08AtanDown ^ 2) 1 4 q11EdgeS001G032082P08AtanH2 q11EdgeS001G032082P08AtanH1 q11EdgeS001G032082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b7356550e9d73cc9 : q11EdgeS001G032082P08AtanH0 = N3.frac (8911248364204282260363276279773043117594248764911439760240556247683385154860373482774943114679079866105496404629939825647333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G032082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P08AtanH0_exact : hsum (-q11EdgeS001G032082P08AtanDown ^ 2) 0 6 = q11EdgeS001G032082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G032082P08AtanDown = N3.frac (121656562193) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121656562193 : Int) * (121656562193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14800319124619276969249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanDown) = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P08AtanDown ^ 2) = (q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanDown) := pow_two q11EdgeS001G032082P08AtanDown
  have hBridge8 : (q11EdgeS001G032082P08AtanDown ^ 2) = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P08AtanDown ^ 2)) = N3.frac (-14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P08AtanH0 = N3.frac (8911248364204282260363276279773043117594248764911439760240556247683385154860373482774943114679079866105496404629939825647333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b7356550e9d73cc9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P08AtanH1 = N3.frac (2449100121534604519236469388701841039815903864166973217203147638286528014880666395572498804096877243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_35ae4e95bdfbfe68
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14800319124619276969249 : Int) * (2449100121534604519236469388701841039815903864166973217203147638286528014880666395572498804096877243 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-36247463366856002794483651217393026958181807241819711717678422729958855427981256616778034436597719819908086255630238900507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P08AtanDown ^ 2)) * q11EdgeS001G032082P08AtanH1) = N3.frac (-36247463366856002794483651217393026958181807241819711717678422729958855427981256616778034436597719819908086255630238900507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-36247463366856002794483651217393026958181807241819711717678422729958855427981256616778034436597719819908086255630238900507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8911248364204282260363276279773043117594248764911439760240556247683385154860373482774943114679079866105496404629939825647333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082P08AtanDown ^ 2)) * q11EdgeS001G032082P08AtanH1)) = N3.frac (8911248364204282260363276279773043117594248764911439760240556247683385154860373482774943114679079866105496404629939825647333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8911248364204282260363276279773043117594248764911439760240556247683385154860373482774943114679079866105496404629939825647333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8911248364204282260363276279773043117594248764911439760240556247683385154860373482774943114679079866105496404629939825647333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082P08AtanDown ^ 2)) * q11EdgeS001G032082P08AtanH1)) = q11EdgeS001G032082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P08AtanDown ^ 2) 0 5 q11EdgeS001G032082P08AtanH1 q11EdgeS001G032082P08AtanH0 q11EdgeS001G032082P08AtanH1_exact hBridge33
theorem q11EdgeS001G032082P08AtanP0_exact : (q11EdgeS001G032082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G032082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G032082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ece44a147da839a5 : q11EdgeS001G032082P08AtanP1 = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G032082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P08AtanP1_exact : (q11EdgeS001G032082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G032082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G032082P08AtanP1 = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ece44a147da839a5
  have hBridge2 : q11EdgeS001G032082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082P08AtanDown = N3.frac (121656562193) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121656562193 : Int) * (121656562193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14800319124619276969249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanDown) = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P08AtanDown ^ 2) = (q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanDown) := pow_two q11EdgeS001G032082P08AtanDown
  have hBridge10 : (q11EdgeS001G032082P08AtanDown ^ 2) = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14800319124619276969249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14800319124619276969249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P08AtanP0 * (q11EdgeS001G032082P08AtanDown ^ 2)) = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14800319124619276969249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14800319124619276969249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P08AtanP0 * (q11EdgeS001G032082P08AtanDown ^ 2)) = q11EdgeS001G032082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P08AtanDown ^ 2) 0 q11EdgeS001G032082P08AtanP0 q11EdgeS001G032082P08AtanP1 q11EdgeS001G032082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_80cfea0ee71014a8 : q11EdgeS001G032082P08AtanP2 = N3.frac (219049446190571120918440973200394226891624001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G032082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P08AtanP2_exact : (q11EdgeS001G032082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G032082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G032082P08AtanP2 = N3.frac (219049446190571120918440973200394226891624001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_80cfea0ee71014a8
  have hBridge2 : q11EdgeS001G032082P08AtanP1 = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ece44a147da839a5
  have hBridge3 : q11EdgeS001G032082P08AtanDown = N3.frac (121656562193) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121656562193 : Int) * (121656562193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14800319124619276969249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanDown) = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P08AtanDown ^ 2) = (q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanDown) := pow_two q11EdgeS001G032082P08AtanDown
  have hBridge10 : (q11EdgeS001G032082P08AtanDown ^ 2) = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14800319124619276969249 : Int) * (14800319124619276969249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (219049446190571120918440973200394226891624001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P08AtanP1 * (q11EdgeS001G032082P08AtanDown ^ 2)) = N3.frac (219049446190571120918440973200394226891624001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (219049446190571120918440973200394226891624001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (219049446190571120918440973200394226891624001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P08AtanP1 * (q11EdgeS001G032082P08AtanDown ^ 2)) = q11EdgeS001G032082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P08AtanDown ^ 2) 1 q11EdgeS001G032082P08AtanP1 q11EdgeS001G032082P08AtanP2 q11EdgeS001G032082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6b017a3258e8fb0c : q11EdgeS001G032082P08AtanP3 = N3.frac (3242001707691570986563887172165722991800939946179136489322947345249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G032082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P08AtanP3_exact : (q11EdgeS001G032082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G032082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G032082P08AtanP3 = N3.frac (3242001707691570986563887172165722991800939946179136489322947345249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6b017a3258e8fb0c
  have hBridge2 : q11EdgeS001G032082P08AtanP2 = N3.frac (219049446190571120918440973200394226891624001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_80cfea0ee71014a8
  have hBridge3 : q11EdgeS001G032082P08AtanDown = N3.frac (121656562193) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121656562193 : Int) * (121656562193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14800319124619276969249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanDown) = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P08AtanDown ^ 2) = (q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanDown) := pow_two q11EdgeS001G032082P08AtanDown
  have hBridge10 : (q11EdgeS001G032082P08AtanDown ^ 2) = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (219049446190571120918440973200394226891624001 : Int) * (14800319124619276969249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3242001707691570986563887172165722991800939946179136489322947345249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P08AtanP2 * (q11EdgeS001G032082P08AtanDown ^ 2)) = N3.frac (3242001707691570986563887172165722991800939946179136489322947345249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3242001707691570986563887172165722991800939946179136489322947345249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3242001707691570986563887172165722991800939946179136489322947345249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P08AtanP2 * (q11EdgeS001G032082P08AtanDown ^ 2)) = q11EdgeS001G032082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P08AtanDown ^ 2) 2 q11EdgeS001G032082P08AtanP2 q11EdgeS001G032082P08AtanP3 q11EdgeS001G032082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_230e59ece72f8a33 : q11EdgeS001G032082P08AtanP4 = N3.frac (47982659876395912957884364854605455441329124692535967478911912228677625921829811159248001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G032082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P08AtanP4_exact : (q11EdgeS001G032082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G032082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G032082P08AtanP4 = N3.frac (47982659876395912957884364854605455441329124692535967478911912228677625921829811159248001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_230e59ece72f8a33
  have hBridge2 : q11EdgeS001G032082P08AtanP3 = N3.frac (3242001707691570986563887172165722991800939946179136489322947345249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6b017a3258e8fb0c
  have hBridge3 : q11EdgeS001G032082P08AtanDown = N3.frac (121656562193) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121656562193 : Int) * (121656562193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14800319124619276969249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanDown) = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P08AtanDown ^ 2) = (q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanDown) := pow_two q11EdgeS001G032082P08AtanDown
  have hBridge10 : (q11EdgeS001G032082P08AtanDown ^ 2) = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3242001707691570986563887172165722991800939946179136489322947345249 : Int) * (14800319124619276969249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (47982659876395912957884364854605455441329124692535967478911912228677625921829811159248001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P08AtanP3 * (q11EdgeS001G032082P08AtanDown ^ 2)) = N3.frac (47982659876395912957884364854605455441329124692535967478911912228677625921829811159248001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47982659876395912957884364854605455441329124692535967478911912228677625921829811159248001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (47982659876395912957884364854605455441329124692535967478911912228677625921829811159248001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P08AtanP3 * (q11EdgeS001G032082P08AtanDown ^ 2)) = q11EdgeS001G032082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P08AtanDown ^ 2) 3 q11EdgeS001G032082P08AtanP3 q11EdgeS001G032082P08AtanP4 q11EdgeS001G032082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_16feeab5de29e319 : q11EdgeS001G032082P08AtanP5 = N3.frac (710158678618724462930775429667979638089196703150488315611889724181771524486994464377454123902148225357241721249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G032082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P08AtanP5_exact : (q11EdgeS001G032082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G032082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G032082P08AtanP5 = N3.frac (710158678618724462930775429667979638089196703150488315611889724181771524486994464377454123902148225357241721249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_16feeab5de29e319
  have hBridge2 : q11EdgeS001G032082P08AtanP4 = N3.frac (47982659876395912957884364854605455441329124692535967478911912228677625921829811159248001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_230e59ece72f8a33
  have hBridge3 : q11EdgeS001G032082P08AtanDown = N3.frac (121656562193) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121656562193 : Int) * (121656562193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14800319124619276969249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanDown) = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P08AtanDown ^ 2) = (q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanDown) := pow_two q11EdgeS001G032082P08AtanDown
  have hBridge10 : (q11EdgeS001G032082P08AtanDown ^ 2) = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47982659876395912957884364854605455441329124692535967478911912228677625921829811159248001 : Int) * (14800319124619276969249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (710158678618724462930775429667979638089196703150488315611889724181771524486994464377454123902148225357241721249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P08AtanP4 * (q11EdgeS001G032082P08AtanDown ^ 2)) = N3.frac (710158678618724462930775429667979638089196703150488315611889724181771524486994464377454123902148225357241721249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (710158678618724462930775429667979638089196703150488315611889724181771524486994464377454123902148225357241721249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (710158678618724462930775429667979638089196703150488315611889724181771524486994464377454123902148225357241721249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P08AtanP4 * (q11EdgeS001G032082P08AtanDown ^ 2)) = q11EdgeS001G032082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P08AtanDown ^ 2) 4 q11EdgeS001G032082P08AtanP4 q11EdgeS001G032082P08AtanP5 q11EdgeS001G032082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ca36ac449c32485e : q11EdgeS001G032082P08AtanP6 = N3.frac (10510575072675062487381862982890301864228358972052844883345236380633076385404392476463847345838339767854105261331848369325376802872001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G032082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P08AtanP6_exact : (q11EdgeS001G032082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G032082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G032082P08AtanP6 = N3.frac (10510575072675062487381862982890301864228358972052844883345236380633076385404392476463847345838339767854105261331848369325376802872001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ca36ac449c32485e
  have hBridge2 : q11EdgeS001G032082P08AtanP5 = N3.frac (710158678618724462930775429667979638089196703150488315611889724181771524486994464377454123902148225357241721249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_16feeab5de29e319
  have hBridge3 : q11EdgeS001G032082P08AtanDown = N3.frac (121656562193) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121656562193 : Int) * (121656562193 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14800319124619276969249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanDown) = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P08AtanDown ^ 2) = (q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanDown) := pow_two q11EdgeS001G032082P08AtanDown
  have hBridge10 : (q11EdgeS001G032082P08AtanDown ^ 2) = N3.frac (14800319124619276969249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (710158678618724462930775429667979638089196703150488315611889724181771524486994464377454123902148225357241721249 : Int) * (14800319124619276969249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10510575072675062487381862982890301864228358972052844883345236380633076385404392476463847345838339767854105261331848369325376802872001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P08AtanP5 * (q11EdgeS001G032082P08AtanDown ^ 2)) = N3.frac (10510575072675062487381862982890301864228358972052844883345236380633076385404392476463847345838339767854105261331848369325376802872001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10510575072675062487381862982890301864228358972052844883345236380633076385404392476463847345838339767854105261331848369325376802872001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10510575072675062487381862982890301864228358972052844883345236380633076385404392476463847345838339767854105261331848369325376802872001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P08AtanP5 * (q11EdgeS001G032082P08AtanDown ^ 2)) = q11EdgeS001G032082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P08AtanDown ^ 2) 5 q11EdgeS001G032082P08AtanP5 q11EdgeS001G032082P08AtanP6 q11EdgeS001G032082P08AtanP5_exact hBridge19
def q11EdgeS001G032082P08AtanSeries : QI := ⟨((17037940344588279197059470498321116141031139232728809063751277434278288069097951336090449100684341844598622107597838245665677571842203625392352345891777679186727 : Rat) / (45045 * 2 ^ 520)), ((17037940344737759615888445076777928175186779524601494012570619543722701366391117470426082955980285388971198230373256880180449147817569614328575163341776287442137 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G032082P08AtanShifted : QI := ⟨((17037940344588279197059470498321116141031139232728809063751277434278288069097951336090449100684341844598622107597838245665677571842203625392352345891777679186727 : Rat) / (45045 * 2 ^ 520)), ((17037940344737759615888445076777928175186779524601494012570619543722701366391117470426082955980285388971198230373256880180449147817569614328575163341776287442137 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G032082P08AtanPositive : QI := ⟨((4307301673467334378672502716875990912409698293655650028439841706581267560658887095078108462260690410723757518093147109662295454988126197860859246916212180123517063749895999307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4307301673470185491412104550314068272957413282280398989745442757762713660468697736378942466415588331075591393182971913693422475954502295102488431969534337006885622495488749749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G032082P08AtanValue : QI := ⟨((401486277615 : Rat) / 274877906944), ((802972555231 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5966e0fd2291508a : q11EdgeS001G032082P08AtanSeries.lo = N3.frac (17037940344588279197059470498321116141031139232728809063751277434278288069097951336090449100684341844598622107597838245665677571842203625392352345891777679186727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9d5bc85f3f275b28 : q11EdgeS001G032082P08AtanSeries.hi = N3.frac (17037940344737759615888445076777928175186779524601494012570619543722701366391117470426082955980285388971198230373256880180449147817569614328575163341776287442137) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P08AtanSeries_exact : atser q11EdgeS001G032082P08AtanRatio = q11EdgeS001G032082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G032082P08AtanRatio q11EdgeS001G032082P08AtanDown q11EdgeS001G032082P08AtanUp q11EdgeS001G032082P08AtanH0 q11EdgeS001G032082P08AtanP6 q11EdgeS001G032082P08AtanSeries
    q11EdgeS001G032082P08AtanDown_exact q11EdgeS001G032082P08AtanUp_exact q11EdgeS001G032082P08AtanH0_exact q11EdgeS001G032082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P08AtanDown = N3.frac (121656562193) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G032082P08AtanUp = N3.frac (60828281097) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G032082P08AtanH0 = N3.frac (8911248364204282260363276279773043117594248764911439760240556247683385154860373482774943114679079866105496404629939825647333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b7356550e9d73cc9
  have hBridge7 : q11EdgeS001G032082P08AtanP6 = N3.frac (10510575072675062487381862982890301864228358972052844883345236380633076385404392476463847345838339767854105261331848369325376802872001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ca36ac449c32485e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (121656562193 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121656562193 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G032082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (121656562193 : Int) * (8911248364204282260363276279773043117594248764911439760240556247683385154860373482774943114679079866105496404629939825647333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1084111840837087779764811539503450887960475337407562007328878239787208458265043962838417881252992610966877436049000167548712343599081269 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanH0) = N3.frac (1084111840837087779764811539503450887960475337407562007328878239787208458265043962838417881252992610966877436049000167548712343599081269) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (121656562193 : Int) * (10510575072675062487381862982890301864228358972052844883345236380633076385404392476463847345838339767854105261331848369325376802872001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1278680430013089234376332891718198503642041195237876472433271579630774077993869110768305333345039961691808138875586529154478336471757090674858193 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanP6) = N3.frac (1278680430013089234376332891718198503642041195237876472433271579630774077993869110768305333345039961691808138875586529154478336471757090674858193) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1278680430013089234376332891718198503642041195237876472433271579630774077993869110768305333345039961691808138875586529154478336471757090674858193 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1278680430013089234376332891718198503642041195237876472433271579630774077993869110768305333345039961691808138875586529154478336471757090674858193 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanP6) / (13 : Rat)) = N3.frac (1278680430013089234376332891718198503642041195237876472433271579630774077993869110768305333345039961691808138875586529154478336471757090674858193) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1084111840837087779764811539503450887960475337407562007328878239787208458265043962838417881252992610966877436049000167548712343599081269 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1278680430013089234376332891718198503642041195237876472433271579630774077993869110768305333345039961691808138875586529154478336471757090674858193 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17037940344588279197059470498321116141031139232728809063751277434278288069097951336090449100684341844598622107597838245665677571842203625392352345891777679186727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanH0) - ((q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanP6) / (13 : Rat))) = N3.frac (17037940344588279197059470498321116141031139232728809063751277434278288069097951336090449100684341844598622107597838245665677571842203625392352345891777679186727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1084111840837087779764811539503450887960475337407562007328878239787208458265043962838417881252992610966877436049000167548712343599081269 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1278680430013089234376332891718198503642041195237876472433271579630774077993869110768305333345039961691808138875586529154478336471757090674858193 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17037940344597140452439461206715344127970746348359048409234275918232250641144792600450946613621966200558703234532362476068085386489244160264101622530154446464217 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanH0) + ((q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanP6) / (13 : Rat))) = N3.frac (17037940344597140452439461206715344127970746348359048409234275918232250641144792600450946613621966200558703234532362476068085386489244160264101622530154446464217) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((60828281097 : Int) * 1099511627776 - (121656562193 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G032082P08AtanUp - q11EdgeS001G032082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((17037940344597140452439461206715344127970746348359048409234275918232250641144792600450946613621966200558703234532362476068085386489244160264101622530154446464217 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17037940344737759615888445076777928175186779524601494012570619543722701366391117470426082955980285388971198230373256880180449147817569614328575163341776287442137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanH0) + ((q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G032082P08AtanUp - q11EdgeS001G032082P08AtanDown)) = N3.frac (17037940344737759615888445076777928175186779524601494012570619543722701366391117470426082955980285388971198230373256880180449147817569614328575163341776287442137) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G032082P08AtanSeries.lo = N3.frac (17037940344588279197059470498321116141031139232728809063751277434278288069097951336090449100684341844598622107597838245665677571842203625392352345891777679186727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5966e0fd2291508a
  have hBridge52 : q11EdgeS001G032082P08AtanSeries.hi = N3.frac (17037940344737759615888445076777928175186779524601494012570619543722701366391117470426082955980285388971198230373256880180449147817569614328575163341776287442137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d5bc85f3f275b28
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (17037940344588279197059470498321116141031139232728809063751277434278288069097951336090449100684341844598622107597838245665677571842203625392352345891777679186727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17037940344588279197059470498321116141031139232728809063751277434278288069097951336090449100684341844598622107597838245665677571842203625392352345891777679186727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanH0) - ((q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanP6) / (13 : Rat))) = q11EdgeS001G032082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (17037940344737759615888445076777928175186779524601494012570619543722701366391117470426082955980285388971198230373256880180449147817569614328575163341776287442137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17037940344737759615888445076777928175186779524601494012570619543722701366391117470426082955980285388971198230373256880180449147817569614328575163341776287442137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanH0) + ((q11EdgeS001G032082P08AtanDown * q11EdgeS001G032082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G032082P08AtanUp - q11EdgeS001G032082P08AtanDown)) = q11EdgeS001G032082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c7f49783596b08d8 : q11EdgeS001G032082P08AtanShifted.lo = N3.frac (17037940344588279197059470498321116141031139232728809063751277434278288069097951336090449100684341844598622107597838245665677571842203625392352345891777679186727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b63f284da0fb1c9f : q11EdgeS001G032082P08AtanShifted.hi = N3.frac (17037940344737759615888445076777928175186779524601494012570619543722701366391117470426082955980285388971198230373256880180449147817569614328575163341776287442137) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P08AtanShifted_exact : atanS q11EdgeS001G032082P08AtanReduced = q11EdgeS001G032082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G032082P08AtanReduced q11EdgeS001G032082P08AtanRatio q11EdgeS001G032082P08AtanIndex q11EdgeS001G032082P08AtanSeries q11EdgeS001G032082P08AtanShifted
    q11EdgeS001G032082P08AtanIndex_exact q11EdgeS001G032082P08AtanRatio_exact q11EdgeS001G032082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P08AtanSeries.lo = N3.frac (17037940344588279197059470498321116141031139232728809063751277434278288069097951336090449100684341844598622107597838245665677571842203625392352345891777679186727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5966e0fd2291508a
  have hBridge5 : q11EdgeS001G032082P08AtanSeries.hi = N3.frac (17037940344737759615888445076777928175186779524601494012570619543722701366391117470426082955980285388971198230373256880180449147817569614328575163341776287442137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d5bc85f3f275b28
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17037940344588279197059470498321116141031139232728809063751277434278288069097951336090449100684341844598622107597838245665677571842203625392352345891777679186727 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17037940344588279197059470498321116141031139232728809063751277434278288069097951336090449100684341844598622107597838245665677571842203625392352345891777679186727 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G032082P08AtanSeries.lo) = N3.frac (17037940344588279197059470498321116141031139232728809063751277434278288069097951336090449100684341844598622107597838245665677571842203625392352345891777679186727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17037940344737759615888445076777928175186779524601494012570619543722701366391117470426082955980285388971198230373256880180449147817569614328575163341776287442137 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17037940344737759615888445076777928175186779524601494012570619543722701366391117470426082955980285388971198230373256880180449147817569614328575163341776287442137 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G032082P08AtanSeries.hi) = N3.frac (17037940344737759615888445076777928175186779524601494012570619543722701366391117470426082955980285388971198230373256880180449147817569614328575163341776287442137) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G032082P08AtanShifted.lo = N3.frac (17037940344588279197059470498321116141031139232728809063751277434278288069097951336090449100684341844598622107597838245665677571842203625392352345891777679186727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7f49783596b08d8
  have hBridge17 : q11EdgeS001G032082P08AtanShifted.hi = N3.frac (17037940344737759615888445076777928175186779524601494012570619543722701366391117470426082955980285388971198230373256880180449147817569614328575163341776287442137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b63f284da0fb1c9f
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (17037940344588279197059470498321116141031139232728809063751277434278288069097951336090449100684341844598622107597838245665677571842203625392352345891777679186727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17037940344588279197059470498321116141031139232728809063751277434278288069097951336090449100684341844598622107597838245665677571842203625392352345891777679186727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G032082P08AtanSeries.lo) = q11EdgeS001G032082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (17037940344737759615888445076777928175186779524601494012570619543722701366391117470426082955980285388971198230373256880180449147817569614328575163341776287442137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17037940344737759615888445076777928175186779524601494012570619543722701366391117470426082955980285388971198230373256880180449147817569614328575163341776287442137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G032082P08AtanSeries.hi) = q11EdgeS001G032082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G032082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6560c5220cdc43ab : q11EdgeS001G032082P08AtanPositive.lo = N3.frac (4307301673467334378672502716875990912409698293655650028439841706581267560658887095078108462260690410723757518093147109662295454988126197860859246916212180123517063749895999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d98bfc247f225159 : q11EdgeS001G032082P08AtanPositive.hi = N3.frac (4307301673470185491412104550314068272957413282280398989745442757762713660468697736378942466415588331075591393182971913693422475954502295102488431969534337006885622495488749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P08AtanPositive_exact : atanP q11EdgeS001G032082P08AtanMagnitude = q11EdgeS001G032082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G032082P08AtanMagnitude q11EdgeS001G032082P08AtanReduced q11EdgeS001G032082P08AtanShifted q11EdgeS001G032082P08AtanPositive
    q11EdgeS001G032082P08AtanReduced_exact q11EdgeS001G032082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P08AtanMagnitude = N3.frac (822901055419838417897) (91050709150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (91050709150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91050709149999999999 rfl
  have hInt7 : (1 : Int) * 91050709150000000000 < (822901055419838417897 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 731850346269838417896 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G032082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G032082P08AtanShifted.lo = N3.frac (17037940344588279197059470498321116141031139232728809063751277434278288069097951336090449100684341844598622107597838245665677571842203625392352345891777679186727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7f49783596b08d8
  have hBridge24 : q11EdgeS001G032082P08AtanShifted.hi = N3.frac (17037940344737759615888445076777928175186779524601494012570619543722701366391117470426082955980285388971198230373256880180449147817569614328575163341776287442137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b63f284da0fb1c9f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17037940344737759615888445076777928175186779524601494012570619543722701366391117470426082955980285388971198230373256880180449147817569614328575163341776287442137 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4307301673467334378672502716875990912409698293655650028439841706581267560658887095078108462260690410723757518093147109662295454988126197860859246916212180123517063749895999307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082P08AtanShifted.hi) = N3.frac (4307301673467334378672502716875990912409698293655650028439841706581267560658887095078108462260690410723757518093147109662295454988126197860859246916212180123517063749895999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17037940344588279197059470498321116141031139232728809063751277434278288069097951336090449100684341844598622107597838245665677571842203625392352345891777679186727 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4307301673470185491412104550314068272957413282280398989745442757762713660468697736378942466415588331075591393182971913693422475954502295102488431969534337006885622495488749749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082P08AtanShifted.lo) = N3.frac (4307301673470185491412104550314068272957413282280398989745442757762713660468697736378942466415588331075591393182971913693422475954502295102488431969534337006885622495488749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G032082P08AtanPositive.lo = N3.frac (4307301673467334378672502716875990912409698293655650028439841706581267560658887095078108462260690410723757518093147109662295454988126197860859246916212180123517063749895999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6560c5220cdc43ab
  have hBridge46 : q11EdgeS001G032082P08AtanPositive.hi = N3.frac (4307301673470185491412104550314068272957413282280398989745442757762713660468697736378942466415588331075591393182971913693422475954502295102488431969534337006885622495488749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d98bfc247f225159
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4307301673467334378672502716875990912409698293655650028439841706581267560658887095078108462260690410723757518093147109662295454988126197860859246916212180123517063749895999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4307301673467334378672502716875990912409698293655650028439841706581267560658887095078108462260690410723757518093147109662295454988126197860859246916212180123517063749895999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082P08AtanShifted.hi) = q11EdgeS001G032082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4307301673470185491412104550314068272957413282280398989745442757762713660468697736378942466415588331075591393182971913693422475954502295102488431969534337006885622495488749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4307301673470185491412104550314068272957413282280398989745442757762713660468697736378942466415588331075591393182971913693422475954502295102488431969534337006885622495488749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082P08AtanShifted.lo) = q11EdgeS001G032082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G032082P08AtanValue_exact : atanI q11EdgeS001G032082P08AtanArgument = q11EdgeS001G032082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G032082P08AtanArgument q11EdgeS001G032082P08AtanMagnitude q11EdgeS001G032082P08AtanPositive q11EdgeS001G032082P08AtanValue
    q11EdgeS001G032082P08AtanMagnitude_exact q11EdgeS001G032082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P08AtanArgument = N3.frac (822901055419838417897) (91050709150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (91050709150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91050709149999999999 rfl
  have hInt7 : (0 : Int) * 91050709150000000000 ≤ (822901055419838417897 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 822901055419838417897 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G032082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082P08AtanPositive.lo = N3.frac (4307301673467334378672502716875990912409698293655650028439841706581267560658887095078108462260690410723757518093147109662295454988126197860859246916212180123517063749895999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6560c5220cdc43ab
  have hBridge10 : q11EdgeS001G032082P08AtanPositive.hi = N3.frac (4307301673470185491412104550314068272957413282280398989745442757762713660468697736378942466415588331075591393182971913693422475954502295102488431969534337006885622495488749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d98bfc247f225159
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1605945110460 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4307301673467334378672502716875990912409698293655650028439841706581267560658887095078108462260690410723757518093147109662295454988126197860859246916212180123517063749895999307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 272312883060893247848005392854159623719716971620833377368809941388523171790916390883578679946563125008762036685023133425558449082845336676153755522069837760112748749737951232 rfl
  have hInt13 : (4307301673467334378672502716875990912409698293655650028439841706581267560658887095078108462260690410723757518093147109662295454988126197860859246916212180123517063749895999307 : Int) * 1099511627776 < ((1605945110460 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2676684715592740962846877205017824452512255847659363691476687252129283765390054915610759346229843930168471777045495734546645377339342813925589914983199000639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G032082P08AtanPositive.lo) = N3.frac (1605945110460) 1099511627776 := root129_rdn_cert (1605945110460 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1605945110462 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4307301673470185491412104550314068272957413282280398989745442757762713660468697736378942466415588331075591393182971913693422475954502295102488431969534337006885622495488749749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 458146893699761738767587990613925607598798236827286279091801879362178465616395099113000302932218696582656717879181660011217864622426034240984156376608007865878453218101428223 rfl
  have hInt17 : (4307301673470185491412104550314068272957413282280398989745442757762713660468697736378942466415588331075591393182971913693422475954502295102488431969534337006885622495488749749 : Int) * 1099511627776 ≤ (1605945110462 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2490850704953872471927294607258058468633174582452910789753695314155628471564576207381337723244188358594577095851337207960985961799762116360759514128660830534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G032082P08AtanPositive.hi) = N3.frac (1605945110462) 1099511627776 := root129_rup_cert (1605945110462 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G032082P08AtanValue.lo = N3.frac (401486277615) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G032082P08AtanValue.hi = N3.frac (802972555231) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1605945110460 : Int) * 274877906944 = (401486277615 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G032082P08AtanPositive.lo) = q11EdgeS001G032082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1605945110462 : Int) * 549755813888 = (802972555231 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G032082P08AtanPositive.hi) = q11EdgeS001G032082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G032082P08 : EV := ⟨⟨((-438092486033 : Rat) / 549755813888), ((-876184970001 : Rat) / 1099511627776)⟩, ⟨((317854113787 : Rat) / 2199023255552), ((79463529345 : Rat) / 549755813888)⟩, ⟨((401486277615 : Rat) / 274877906944), ((802972555231 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G032082P08AtU_exact : edge q11EdgeS001G032082P08U q11EdgeS001G032082Y = q11EdgeS001G032082P08 := by
  refine q11Edge082_exact q11EdgeS001G032082P08U q11EdgeS001G032082Y q11EdgeS001G032082P08LogArgument q11EdgeS001G032082P08AtanArgument q11EdgeS001G032082P08LogValue q11EdgeS001G032082P08AtanValue q11EdgeS001G032082P08
    q11EdgeS001G032082P08LogArgument_exact q11EdgeS001G032082P08AtanArgument_exact q11EdgeS001G032082P08LogValue_exact q11EdgeS001G032082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P08U = N3.frac (5760307387938868925279) (5015492509685138605000) := rfl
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
  have hInt17 : 0 < (5015492509685138605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5015492509685138604999 rfl
  have hInt18 : (0 : Int) * 5015492509685138605000 ≤ (5760307387938868925279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5760307387938868925279 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G032082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003098501937027721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003098501937027720 rfl
  have hInt22 : (0 : Int) * 1003098501937027721 ≤ (127470992810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127470992810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G032082P08LogValue.lo = N3.frac (317854113787) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G032082P08LogValue.hi = N3.frac (79463529345) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (317854113787 : Int) * (2199023255552 : Int) = (317854113787 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P08LogValue.lo) = N3.frac (317854113787) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (79463529345 : Int) * (549755813888 : Int) = (79463529345 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P08LogValue.hi) = N3.frac (79463529345) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G032082P08AtanValue.lo = N3.frac (401486277615) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G032082P08AtanValue.hi = N3.frac (802972555231) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((317854113787 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1881169141765 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1881169141765) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2205836933368896877127891156992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5760307387938868925279 : Int) * (-1881169141765 : Int) * (2205836933368896877127891156992000 : Int) = (-2167222501054310193690384868635487 : Int) * 5015492509685138605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2167222501054310193690384868635487) (2205836933368896877127891156992000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2154137630243063356570206208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (127470992810000000 : Int) * (401486277615 : Int) * (2154137630243063356570206208 : Int) = (399826987556057257407421875 : Int) * 1003098501937027721 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G032082Y * q11EdgeS001G032082P08AtanValue.lo) = N3.frac (399826987556057257407421875) (2154137630243063356570206208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2205836933368896877127891156992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2154137630243063356570206208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2205836933368896877127891156992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2167222501054310193690384868635487 : Int) * 2154137630243063356570206208 + (399826987556057257407421875 : Int) * 2205836933368896877127891156992000) * (2205836933368896877127891156992000 : Int) = (-1757799665796907562105184868635487 : Int) * 2205836933368896877127891156992000 * 2154137630243063356570206208 := rfl
  have hBridge57 : ((q11EdgeS001G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P08AtanValue.lo)) = N3.frac (-1757799665796907562105184868635487) (2205836933368896877127891156992000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((79463529345 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-470292284543 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P08LogValue.hi) - (1 : Rat)) = N3.frac (-470292284543) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2757296166711121096409863946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5760307387938868925279 : Int) * (-470292284543 : Int) * (2757296166711121096409863946240000 : Int) = (-2709028121143691630896892073662497 : Int) * 5015492509685138605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P08LogValue.hi) - (1 : Rat))) = N3.frac (-2709028121143691630896892073662497) (2757296166711121096409863946240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4308275260486126713140412416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (127470992810000000 : Int) * (802972555231 : Int) * (4308275260486126713140412416 : Int) = (799653975113110381946171875 : Int) * 1003098501937027721 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G032082Y * q11EdgeS001G032082P08AtanValue.hi) = N3.frac (799653975113110381946171875) (4308275260486126713140412416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2757296166711121096409863946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4308275260486126713140412416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2757296166711121096409863946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2709028121143691630896892073662497 : Int) * 4308275260486126713140412416 + (799653975113110381946171875 : Int) * 2757296166711121096409863946240000) * (2757296166711121096409863946240000 : Int) = (-2197249577071300986451342073662497 : Int) * 2757296166711121096409863946240000 * 4308275260486126713140412416 := rfl
  have hBridge77 : ((q11EdgeS001G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P08AtanValue.hi)) = N3.frac (-2197249577071300986451342073662497) (2757296166711121096409863946240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2205836933368896877127891156992000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-876184972066 : Int) * 2205836933368896877127891156992000 ≤ (-1757799665796907562105184868635487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1511387722260319455714901216985088 rfl
  have hInt80 : (-1757799665796907562105184868635487 : Int) * 1099511627776 < ((-876184972066 : Int)+1) * 2205836933368896877127891156992000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 694449211108577421412989940006911 rfl
  have hBridge81 : (rdn ((q11EdgeS001G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P08AtanValue.lo))) = N3.frac (-876184972066) 1099511627776 := root129_rdn_cert (-876184972066 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2757296166711121096409863946240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-876184970001 : Int)-1) * 2757296166711121096409863946240000 < (-2197249577071300986451342073662497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 619514430516346400748366177763327 rfl
  have hInt84 : (-2197249577071300986451342073662497 : Int) * 1099511627776 ≤ (-876184970001 : Int) * 2757296166711121096409863946240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2137781736194774695661497768476672 rfl
  have hBridge85 : (rup ((q11EdgeS001G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P08AtanValue.hi))) = N3.frac (-876184970001) 1099511627776 := root129_rup_cert (-876184970001 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G032082P08.g.lo = N3.frac (-438092486033) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-876184972066 : Int) * 549755813888 = (-438092486033 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P08AtanValue.lo))) = q11EdgeS001G032082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G032082P08.g.hi = N3.frac (-876184970001) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-876184970001 : Int) * 1099511627776 = (-876184970001 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P08AtanValue.hi))) = q11EdgeS001G032082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G032082P08.l.lo = N3.frac (317854113787) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (317854113787 : Int) * 2199023255552 = (317854113787 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P08LogValue.lo) = q11EdgeS001G032082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G032082P08.l.hi = N3.frac (79463529345) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (79463529345 : Int) * 549755813888 = (79463529345 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P08LogValue.hi) = q11EdgeS001G032082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G032082P08.a.lo = N3.frac (401486277615) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (401486277615 : Int) * 274877906944 = (401486277615 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G032082P08AtanValue.lo = q11EdgeS001G032082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G032082P08.a.hi = N3.frac (802972555231) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (802972555231 : Int) * 549755813888 = (802972555231 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G032082P08AtanValue.hi = q11EdgeS001G032082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G032082P08_exact : edge (q11EdgeS001G032082X - pinnedEdge 8) q11EdgeS001G032082Y = q11EdgeS001G032082P08 := by
  rw [q11EdgeS001G032082P08U_exact]
  exact q11EdgeS001G032082P08AtU_exact

end Li2Lean.P0.Q11Data
end
