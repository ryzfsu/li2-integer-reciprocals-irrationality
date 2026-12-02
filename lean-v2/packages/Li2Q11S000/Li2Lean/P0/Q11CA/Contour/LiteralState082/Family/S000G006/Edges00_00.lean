/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G006.Coordinates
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
def q11EdgeS000G006082P00U : Rat := ((10781950265143280258559 : Rat) / 5000124275004297205000)
def q11EdgeS000G006082P00LogArgument : Rat := ((116253710072773426332201986368762733892756481 : Rat) / 25001242765487248743070321215970812025000000)
def q11EdgeS000G006082P00AtanArgument : Rat := ((10781950265143280258559 : Rat) / 57083734550000000000)
theorem q11EdgeS000G006082P00U_exact : q11EdgeS000G006082X - pinnedEdge 0 = q11EdgeS000G006082P00U := by
  have hBridge1 : q11EdgeS000G006082X = N3.frac (12031981333894354559809) (5000124275004297205000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031981333894354559809 : Int) * 32 - (8 : Int) * 5000124275004297205000) * (5000124275004297205000 : Int) = (10781950265143280258559 : Int) * 5000124275004297205000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G006082X - pinnedEdge 0) = N3.frac (10781950265143280258559) (5000124275004297205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G006082P00U = N3.frac (10781950265143280258559) (5000124275004297205000) := rfl
  have hInt9 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10781950265143280258559 : Int) * 5000124275004297205000 = (10781950265143280258559 : Int) * 5000124275004297205000 := rfl
  have hBridge12 : (q11EdgeS000G006082X - pinnedEdge 0) = q11EdgeS000G006082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G006082P00LogArgument_exact : q11EdgeS000G006082P00U ^ 2 + q11EdgeS000G006082Y ^ 2 = q11EdgeS000G006082P00LogArgument := by
  have hBridge1 : q11EdgeS000G006082P00U = N3.frac (10781950265143280258559) (5000124275004297205000) := rfl
  have hInt2 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10781950265143280258559 : Int) * (10781950265143280258559 : Int) * (25001242765487248743070321215970812025000000 : Int) = (116250451520023251468499486368762733892756481 : Int) * 5000124275004297205000 * 5000124275004297205000 := rfl
  have hBridge6 : (q11EdgeS000G006082P00U * q11EdgeS000G006082P00U) = N3.frac (116250451520023251468499486368762733892756481) (25001242765487248743070321215970812025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P00U ^ 2) = (q11EdgeS000G006082P00U * q11EdgeS000G006082P00U) := pow_two q11EdgeS000G006082P00U
  have hBridge8 : (q11EdgeS000G006082P00U ^ 2) = N3.frac (116250451520023251468499486368762733892756481) (25001242765487248743070321215970812025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
  have hInt10 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000049710619489949722812848638832481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11416746910000000 : Int) * (11416746910000000 : Int) * (1000049710619489949722812848638832481 : Int) = (130342110006994548100000000000000 : Int) * 1000024855000859441 * 1000024855000859441 := rfl
  have hBridge14 : (q11EdgeS000G006082Y * q11EdgeS000G006082Y) = N3.frac (130342110006994548100000000000000) (1000049710619489949722812848638832481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G006082Y ^ 2) = (q11EdgeS000G006082Y * q11EdgeS000G006082Y) := pow_two q11EdgeS000G006082Y
  have hBridge16 : (q11EdgeS000G006082Y ^ 2) = N3.frac (130342110006994548100000000000000) (1000049710619489949722812848638832481) := hBridge15.trans hBridge14
  have hInt17 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000049710619489949722812848638832481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((116250451520023251468499486368762733892756481 : Int) * 1000049710619489949722812848638832481 + (130342110006994548100000000000000 : Int) * 25001242765487248743070321215970812025000000) * (25001242765487248743070321215970812025000000 : Int) = (116253710072773426332201986368762733892756481 : Int) * 25001242765487248743070321215970812025000000 * 1000049710619489949722812848638832481 := rfl
  have hBridge21 : ((q11EdgeS000G006082P00U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = N3.frac (116253710072773426332201986368762733892756481) (25001242765487248743070321215970812025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G006082P00LogArgument = N3.frac (116253710072773426332201986368762733892756481) (25001242765487248743070321215970812025000000) := rfl
  have hInt23 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116253710072773426332201986368762733892756481 : Int) * 25001242765487248743070321215970812025000000 = (116253710072773426332201986368762733892756481 : Int) * 25001242765487248743070321215970812025000000 := rfl
  have hBridge26 : ((q11EdgeS000G006082P00U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = q11EdgeS000G006082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G006082P00AtanArgument_exact : q11EdgeS000G006082P00U / q11EdgeS000G006082Y = q11EdgeS000G006082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G006082P00U = N3.frac (10781950265143280258559) (5000124275004297205000) := rfl
  have hBridge2 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11416746910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10781950265143280258559 : Int) * 1000024855000859441 * (57083734550000000000 : Int) = (10781950265143280258559 : Int) * 5000124275004297205000 * (11416746910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G006082P00U / q11EdgeS000G006082Y) = N3.frac (10781950265143280258559) (57083734550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G006082P00AtanArgument = N3.frac (10781950265143280258559) (57083734550000000000) := rfl
  have hInt10 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10781950265143280258559 : Int) * 57083734550000000000 = (10781950265143280258559 : Int) * 57083734550000000000 := rfl
  have hBridge13 : (q11EdgeS000G006082P00U / q11EdgeS000G006082Y) = q11EdgeS000G006082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G006082P00LogK : Int := 2
def q11EdgeS000G006082P00LogDown : Rat := ((1278159521869 : Rat) / 1099511627776)
def q11EdgeS000G006082P00LogUp : Rat := ((639079760935 : Rat) / 549755813888)
def q11EdgeS000G006082P00LogY : Rat := ((178647894093 : Rat) / 2377671149645)
theorem q11EdgeS000G006082P00LogK_exact : logRed q11EdgeS000G006082P00LogArgument = q11EdgeS000G006082P00LogK := by
  have hBridge1 : q11EdgeS000G006082P00LogArgument = N3.frac (116253710072773426332201986368762733892756481) (25001242765487248743070321215970812025000000) := rfl
  have hInt2 : (25001242765487248743070321215970812025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8101953042259935102906036287987833355801921 : Int) * 116253710072773426332201986368762733892756481 + (-37673411231313836677202180861568507205073317 : Int) * 25001242765487248743070321215970812025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G006082P00LogArgument.num = (116253710072773426332201986368762733892756481 : Int) ∧ q11EdgeS000G006082P00LogArgument.den = (25001242765487248743070321215970812025000000 : Nat) := N3.canonical hInt2 (8101953042259935102906036287987833355801921) (-37673411231313836677202180861568507205073317) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116253710072773426332201986368762733892756481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116253710072773426332201986368762733892756481 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116253710072773426332201986368762733892756481 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25001242765487248743070321215970812025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25001242765487248743070321215970812025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25001242765487248743070321215970812025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100004971061948994972281284863883248100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116253710072773426332201986368762733892756481 : Int) * 1 * (100004971061948994972281284863883248100000000 : Int) = (116253710072773426332201986368762733892756481 : Int) * 25001242765487248743070321215970812025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G006082P00LogArgument / pow2z (2 : Int)) = N3.frac (116253710072773426332201986368762733892756481) (100004971061948994972281284863883248100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100004971061948994972281284863883248100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100004971061948994972281284863883248099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116253710072773426332201986368762733892756481 : Int) * 3 ≤ (4 : Int) * 100004971061948994972281284863883248100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51258754029475700892519180349244790721730557 rfl
  have hBridge42 : (q11EdgeS000G006082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100004971061948994972281284863883248100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100004971061948994972281284863883248099999999 rfl
  have hInt45 : (2 : Int) * 100004971061948994972281284863883248100000000 ≤ (116253710072773426332201986368762733892756481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148751188094422289052043389378521705478269443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G006082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G006082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G006082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116253710072773426332201986368762733892756481 : Int) - (Nat.log2 25001242765487248743070321215970812025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G006082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G006082P00LogDown_exact : rdn (q11EdgeS000G006082P00LogArgument / pow2z q11EdgeS000G006082P00LogK) = q11EdgeS000G006082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G006082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G006082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P00LogArgument = N3.frac (116253710072773426332201986368762733892756481) (25001242765487248743070321215970812025000000) := rfl
  have hInt10 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100004971061948994972281284863883248100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116253710072773426332201986368762733892756481 : Int) * 1 * (100004971061948994972281284863883248100000000 : Int) = (116253710072773426332201986368762733892756481 : Int) * 25001242765487248743070321215970812025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P00LogArgument / pow2z q11EdgeS000G006082P00LogK) = N3.frac (116253710072773426332201986368762733892756481) (100004971061948994972281284863883248100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100004971061948994972281284863883248100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1278159521869 : Int) * 100004971061948994972281284863883248100000000 ≤ (116253710072773426332201986368762733892756481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50368812320095388940877803417900740983616256 rfl
  have hInt18 : (116253710072773426332201986368762733892756481 : Int) * 1099511627776 < ((1278159521869 : Int)+1) * 100004971061948994972281284863883248100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49636158741853606031403481445982507116383743 rfl
  have hBridge19 : (rdn (q11EdgeS000G006082P00LogArgument / pow2z q11EdgeS000G006082P00LogK)) = N3.frac (1278159521869) 1099511627776 := root129_rdn_cert (1278159521869 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082P00LogDown = N3.frac (1278159521869) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278159521869 : Int) * 1099511627776 = (1278159521869 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G006082P00LogArgument / pow2z q11EdgeS000G006082P00LogK)) = q11EdgeS000G006082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082P00LogUp_exact : rup (q11EdgeS000G006082P00LogArgument / pow2z q11EdgeS000G006082P00LogK) = q11EdgeS000G006082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G006082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G006082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P00LogArgument = N3.frac (116253710072773426332201986368762733892756481) (25001242765487248743070321215970812025000000) := rfl
  have hInt10 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100004971061948994972281284863883248100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116253710072773426332201986368762733892756481 : Int) * 1 * (100004971061948994972281284863883248100000000 : Int) = (116253710072773426332201986368762733892756481 : Int) * 25001242765487248743070321215970812025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P00LogArgument / pow2z q11EdgeS000G006082P00LogK) = N3.frac (116253710072773426332201986368762733892756481) (100004971061948994972281284863883248100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100004971061948994972281284863883248100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1278159521870 : Int)-1) * 100004971061948994972281284863883248100000000 < (116253710072773426332201986368762733892756481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50368812320095388940877803417900740983616255 rfl
  have hInt18 : (116253710072773426332201986368762733892756481 : Int) * 1099511627776 ≤ (1278159521870 : Int) * 100004971061948994972281284863883248100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49636158741853606031403481445982507116383744 rfl
  have hBridge19 : (rup (q11EdgeS000G006082P00LogArgument / pow2z q11EdgeS000G006082P00LogK)) = N3.frac (1278159521870) 1099511627776 := root129_rup_cert (1278159521870 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082P00LogUp = N3.frac (639079760935) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278159521870 : Int) * 549755813888 = (639079760935 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G006082P00LogArgument / pow2z q11EdgeS000G006082P00LogK)) = q11EdgeS000G006082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082P00LogY_exact : logCoordinate q11EdgeS000G006082P00LogDown = q11EdgeS000G006082P00LogY := by
  have hBridge1 : q11EdgeS000G006082P00LogDown = N3.frac (1278159521869) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1278159521869 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (178647894093 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G006082P00LogDown - (1 : Rat)) = N3.frac (178647894093) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1278159521869 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2377671149645 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G006082P00LogDown + (1 : Rat)) = N3.frac (2377671149645) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178647894093 : Int) * 1099511627776 * (2377671149645 : Int) = (178647894093 : Int) * 1099511627776 * (2377671149645 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G006082P00LogDown - (1 : Rat)) / (q11EdgeS000G006082P00LogDown + (1 : Rat))) = N3.frac (178647894093) (2377671149645) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G006082P00LogDown = ((q11EdgeS000G006082P00LogDown - (1 : Rat)) / (q11EdgeS000G006082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G006082P00LogDown = N3.frac (178647894093) (2377671149645) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G006082P00LogY = N3.frac (178647894093) (2377671149645) := rfl
  have hInt23 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (178647894093 : Int) * 2377671149645 = (178647894093 : Int) * 2377671149645 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G006082P00LogDown = q11EdgeS000G006082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G006082P00LogH0 : Rat := ((445479643525167463421256935614805152718095674082239208230233337405254334247523705217320256176218899342470302849297080094227068 : Rat) / 444640078997302231373226235501682070264878779655777924195634346077883029585886647996949841524965927641419497522370629658203125)
def q11EdgeS000G006082P00LogH1 : Rat := ((78918629304452629502807971323776329693227702357041375073446279138023455452829051999978038157355143821 : Rat) / 235953424602673404002566216724423678748152361119620484996696113667476495507620250671928552785465234375)
def q11EdgeS000G006082P00LogH2 : Rat := ((2793745710024598797386077592733394716757269753072326293996504833240041279968 : Rat) / 13912380725072112958153165144539211820363911923787639524032409935571904953125)
def q11EdgeS000G006082P00LogH3 : Rat := ((353111084751661510752272944622304023486724061639207 : Rat) / 2460922164176527553927687786058014274325843412148125)
def q11EdgeS000G006082P00LogH4 : Rat := ((62473756684970709518520116 : Rat) / 559678689489563422378976475)
def q11EdgeS000G006082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082P00LogP1 : Rat := ((31915070063863744292649 : Rat) / 5653320095854175983626025)
def q11EdgeS000G006082P00LogP2 : Rat := ((1018571697181331743202564475936857721355437201 : Rat) / 31960028106188669531528412805948237328907057300625)
def q11EdgeS000G006082P00LogP3 : Rat := ((32507787080610807690049950064420000908312206150031519709687885435449 : Rat) / 180680269156780687768222923955054698965765089919319993818602726435998765625)
def q11EdgeS000G006082P00LogP4 : Rat := ((1037488302298858571820489827106722456201177924023353505198565926095370963301293445854714401 : Rat) / 1021443396548369714296823449023479128779880351167188246738944215010720759773247838406617111625390625)
def q11EdgeS000G006082P00LogP5 : Rat := ((33111511858307119884379789768806983117875038562498468276255011995962854383861021906185836472026637334513658738249 : Rat) / 5774546480484444563288652409112754159284139995529583431112134364647831553063462960999348591233323735602850617173644541015625)
def q11EdgeS000G006082P00LogP6 : Rat := ((1056756220878326939070313908551819502308569558278726079138000384365479822465585155894165811190871649094368020201674567900984860345831601 : Rat) / 32645359662566714704515239161408659001507843017779284957642228675555771338721849848990877556831553553560069019393555303217913586615111126523681640625)
theorem q11EdgeS000G006082P00LogH6_exact : hsum (q11EdgeS000G006082P00LogY ^ 2) 6 0 = q11EdgeS000G006082P00LogH6 := by
  have hBridge1 : q11EdgeS000G006082P00LogY = N3.frac (178647894093) (2377671149645) := rfl
  have hInt2 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178647894093 : Int) * (178647894093 : Int) * (5653320095854175983626025 : Int) = (31915070063863744292649 : Int) * 2377671149645 * 2377671149645 := rfl
  have hBridge6 : (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogY) = N3.frac (31915070063863744292649) (5653320095854175983626025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P00LogY ^ 2) = (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogY) := pow_two q11EdgeS000G006082P00LogY
  have hBridge8 : (q11EdgeS000G006082P00LogY ^ 2) = N3.frac (31915070063863744292649) (5653320095854175983626025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G006082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G006082P00LogH5_exact : hsum (q11EdgeS000G006082P00LogY ^ 2) 5 1 = q11EdgeS000G006082P00LogH5 := by
  have hBridge1 : q11EdgeS000G006082P00LogY = N3.frac (178647894093) (2377671149645) := rfl
  have hInt2 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178647894093 : Int) * (178647894093 : Int) * (5653320095854175983626025 : Int) = (31915070063863744292649 : Int) * 2377671149645 * 2377671149645 := rfl
  have hBridge6 : (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogY) = N3.frac (31915070063863744292649) (5653320095854175983626025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P00LogY ^ 2) = (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogY) := pow_two q11EdgeS000G006082P00LogY
  have hBridge8 : (q11EdgeS000G006082P00LogY ^ 2) = N3.frac (31915070063863744292649) (5653320095854175983626025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31915070063863744292649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5653320095854175983626025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G006082P00LogY ^ 2) * q11EdgeS000G006082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082P00LogY ^ 2) * q11EdgeS000G006082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082P00LogY ^ 2) * q11EdgeS000G006082P00LogH6)) = q11EdgeS000G006082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P00LogY ^ 2) 5 0 q11EdgeS000G006082P00LogH6 q11EdgeS000G006082P00LogH5 q11EdgeS000G006082P00LogH6_exact hBridge32
theorem q11EdgeS000G006082P00LogH4_exact : hsum (q11EdgeS000G006082P00LogY ^ 2) 4 2 = q11EdgeS000G006082P00LogH4 := by
  have hBridge1 : q11EdgeS000G006082P00LogY = N3.frac (178647894093) (2377671149645) := rfl
  have hInt2 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178647894093 : Int) * (178647894093 : Int) * (5653320095854175983626025 : Int) = (31915070063863744292649 : Int) * 2377671149645 * 2377671149645 := rfl
  have hBridge6 : (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogY) = N3.frac (31915070063863744292649) (5653320095854175983626025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P00LogY ^ 2) = (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogY) := pow_two q11EdgeS000G006082P00LogY
  have hBridge8 : (q11EdgeS000G006082P00LogY ^ 2) = N3.frac (31915070063863744292649) (5653320095854175983626025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P00LogH4 = N3.frac (62473756684970709518520116) (559678689489563422378976475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62186521054395935819886275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31915070063863744292649 : Int) * (1 : Int) * (62186521054395935819886275 : Int) = (31915070063863744292649 : Int) * 5653320095854175983626025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G006082P00LogY ^ 2) * q11EdgeS000G006082P00LogH5) = N3.frac (31915070063863744292649) (62186521054395935819886275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62186521054395935819886275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (559678689489563422378976475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62186521054395935819886275 + (31915070063863744292649 : Int) * 9) * (559678689489563422378976475 : Int) = (62473756684970709518520116 : Int) * 9 * 62186521054395935819886275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082P00LogY ^ 2) * q11EdgeS000G006082P00LogH5)) = N3.frac (62473756684970709518520116) (559678689489563422378976475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (559678689489563422378976475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (559678689489563422378976475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62473756684970709518520116 : Int) * 559678689489563422378976475 = (62473756684970709518520116 : Int) * 559678689489563422378976475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082P00LogY ^ 2) * q11EdgeS000G006082P00LogH5)) = q11EdgeS000G006082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P00LogY ^ 2) 4 1 q11EdgeS000G006082P00LogH5 q11EdgeS000G006082P00LogH4 q11EdgeS000G006082P00LogH5_exact hBridge32
theorem q11EdgeS000G006082P00LogH3_exact : hsum (q11EdgeS000G006082P00LogY ^ 2) 3 3 = q11EdgeS000G006082P00LogH3 := by
  have hBridge1 : q11EdgeS000G006082P00LogY = N3.frac (178647894093) (2377671149645) := rfl
  have hInt2 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178647894093 : Int) * (178647894093 : Int) * (5653320095854175983626025 : Int) = (31915070063863744292649 : Int) * 2377671149645 * 2377671149645 := rfl
  have hBridge6 : (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogY) = N3.frac (31915070063863744292649) (5653320095854175983626025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P00LogY ^ 2) = (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogY) := pow_two q11EdgeS000G006082P00LogY
  have hBridge8 : (q11EdgeS000G006082P00LogY ^ 2) = N3.frac (31915070063863744292649) (5653320095854175983626025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P00LogH3 = N3.frac (353111084751661510752272944622304023486724061639207) (2460922164176527553927687786058014274325843412148125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P00LogH4 = N3.frac (62473756684970709518520116) (559678689489563422378976475) := rfl
  have hInt19 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (559678689489563422378976475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (351560309168075364846812540865430610617977630306875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31915070063863744292649 : Int) * (62473756684970709518520116 : Int) * (351560309168075364846812540865430610617977630306875 : Int) = (221539369083735129351486250981916124106633047476 : Int) * 5653320095854175983626025 * 559678689489563422378976475 := rfl
  have hBridge23 : ((q11EdgeS000G006082P00LogY ^ 2) * q11EdgeS000G006082P00LogH4) = N3.frac (221539369083735129351486250981916124106633047476) (351560309168075364846812540865430610617977630306875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (351560309168075364846812540865430610617977630306875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2460922164176527553927687786058014274325843412148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 351560309168075364846812540865430610617977630306875 + (221539369083735129351486250981916124106633047476 : Int) * 7) * (2460922164176527553927687786058014274325843412148125 : Int) = (353111084751661510752272944622304023486724061639207 : Int) * 7 * 351560309168075364846812540865430610617977630306875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082P00LogY ^ 2) * q11EdgeS000G006082P00LogH4)) = N3.frac (353111084751661510752272944622304023486724061639207) (2460922164176527553927687786058014274325843412148125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2460922164176527553927687786058014274325843412148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2460922164176527553927687786058014274325843412148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (353111084751661510752272944622304023486724061639207 : Int) * 2460922164176527553927687786058014274325843412148125 = (353111084751661510752272944622304023486724061639207 : Int) * 2460922164176527553927687786058014274325843412148125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082P00LogY ^ 2) * q11EdgeS000G006082P00LogH4)) = q11EdgeS000G006082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P00LogY ^ 2) 3 2 q11EdgeS000G006082P00LogH4 q11EdgeS000G006082P00LogH3 q11EdgeS000G006082P00LogH4_exact hBridge32
theorem q11EdgeS000G006082P00LogH2_exact : hsum (q11EdgeS000G006082P00LogY ^ 2) 2 4 = q11EdgeS000G006082P00LogH2 := by
  have hBridge1 : q11EdgeS000G006082P00LogY = N3.frac (178647894093) (2377671149645) := rfl
  have hInt2 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178647894093 : Int) * (178647894093 : Int) * (5653320095854175983626025 : Int) = (31915070063863744292649 : Int) * 2377671149645 * 2377671149645 := rfl
  have hBridge6 : (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogY) = N3.frac (31915070063863744292649) (5653320095854175983626025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P00LogY ^ 2) = (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogY) := pow_two q11EdgeS000G006082P00LogY
  have hBridge8 : (q11EdgeS000G006082P00LogY ^ 2) = N3.frac (31915070063863744292649) (5653320095854175983626025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P00LogH2 = N3.frac (2793745710024598797386077592733394716757269753072326293996504833240041279968) (13912380725072112958153165144539211820363911923787639524032409935571904953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P00LogH3 = N3.frac (353111084751661510752272944622304023486724061639207) (2460922164176527553927687786058014274325843412148125) := rfl
  have hInt19 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2460922164176527553927687786058014274325843412148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13912380725072112958153165144539211820363911923787639524032409935571904953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31915070063863744292649 : Int) * (353111084751661510752272944622304023486724061639207 : Int) * (13912380725072112958153165144539211820363911923787639524032409935571904953125 : Int) = (11269565010176205755444563825552352684487368314798389190022846125660289343 : Int) * 5653320095854175983626025 * 2460922164176527553927687786058014274325843412148125 := rfl
  have hBridge23 : ((q11EdgeS000G006082P00LogY ^ 2) * q11EdgeS000G006082P00LogH3) = N3.frac (11269565010176205755444563825552352684487368314798389190022846125660289343) (13912380725072112958153165144539211820363911923787639524032409935571904953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13912380725072112958153165144539211820363911923787639524032409935571904953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13912380725072112958153165144539211820363911923787639524032409935571904953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13912380725072112958153165144539211820363911923787639524032409935571904953125 + (11269565010176205755444563825552352684487368314798389190022846125660289343 : Int) * 5) * (13912380725072112958153165144539211820363911923787639524032409935571904953125 : Int) = (2793745710024598797386077592733394716757269753072326293996504833240041279968 : Int) * 5 * 13912380725072112958153165144539211820363911923787639524032409935571904953125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082P00LogY ^ 2) * q11EdgeS000G006082P00LogH3)) = N3.frac (2793745710024598797386077592733394716757269753072326293996504833240041279968) (13912380725072112958153165144539211820363911923787639524032409935571904953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13912380725072112958153165144539211820363911923787639524032409935571904953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13912380725072112958153165144539211820363911923787639524032409935571904953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2793745710024598797386077592733394716757269753072326293996504833240041279968 : Int) * 13912380725072112958153165144539211820363911923787639524032409935571904953125 = (2793745710024598797386077592733394716757269753072326293996504833240041279968 : Int) * 13912380725072112958153165144539211820363911923787639524032409935571904953125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082P00LogY ^ 2) * q11EdgeS000G006082P00LogH3)) = q11EdgeS000G006082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P00LogY ^ 2) 2 3 q11EdgeS000G006082P00LogH3 q11EdgeS000G006082P00LogH2 q11EdgeS000G006082P00LogH3_exact hBridge32
theorem q11EdgeS000G006082P00LogH1_exact : hsum (q11EdgeS000G006082P00LogY ^ 2) 1 5 = q11EdgeS000G006082P00LogH1 := by
  have hBridge1 : q11EdgeS000G006082P00LogY = N3.frac (178647894093) (2377671149645) := rfl
  have hInt2 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178647894093 : Int) * (178647894093 : Int) * (5653320095854175983626025 : Int) = (31915070063863744292649 : Int) * 2377671149645 * 2377671149645 := rfl
  have hBridge6 : (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogY) = N3.frac (31915070063863744292649) (5653320095854175983626025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P00LogY ^ 2) = (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogY) := pow_two q11EdgeS000G006082P00LogY
  have hBridge8 : (q11EdgeS000G006082P00LogY ^ 2) = N3.frac (31915070063863744292649) (5653320095854175983626025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P00LogH1 = N3.frac (78918629304452629502807971323776329693227702357041375073446279138023455452829051999978038157355143821) (235953424602673404002566216724423678748152361119620484996696113667476495507620250671928552785465234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P00LogH2 = N3.frac (2793745710024598797386077592733394716757269753072326293996504833240041279968) (13912380725072112958153165144539211820363911923787639524032409935571904953125) := rfl
  have hInt19 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13912380725072112958153165144539211820363911923787639524032409935571904953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78651141534224468000855405574807892916050787039873494998898704555825498502540083557309517595155078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31915070063863744292649 : Int) * (2793745710024598797386077592733394716757269753072326293996504833240041279968 : Int) * (78651141534224468000855405574807892916050787039873494998898704555825498502540083557309517595155078125 : Int) = (89162590076053833984188582989478925725638439055960024849191527399318983429656147556173520733355232 : Int) * 5653320095854175983626025 * 13912380725072112958153165144539211820363911923787639524032409935571904953125 := rfl
  have hBridge23 : ((q11EdgeS000G006082P00LogY ^ 2) * q11EdgeS000G006082P00LogH2) = N3.frac (89162590076053833984188582989478925725638439055960024849191527399318983429656147556173520733355232) (78651141534224468000855405574807892916050787039873494998898704555825498502540083557309517595155078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78651141534224468000855405574807892916050787039873494998898704555825498502540083557309517595155078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (235953424602673404002566216724423678748152361119620484996696113667476495507620250671928552785465234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 78651141534224468000855405574807892916050787039873494998898704555825498502540083557309517595155078125 + (89162590076053833984188582989478925725638439055960024849191527399318983429656147556173520733355232 : Int) * 3) * (235953424602673404002566216724423678748152361119620484996696113667476495507620250671928552785465234375 : Int) = (78918629304452629502807971323776329693227702357041375073446279138023455452829051999978038157355143821 : Int) * 3 * 78651141534224468000855405574807892916050787039873494998898704555825498502540083557309517595155078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082P00LogY ^ 2) * q11EdgeS000G006082P00LogH2)) = N3.frac (78918629304452629502807971323776329693227702357041375073446279138023455452829051999978038157355143821) (235953424602673404002566216724423678748152361119620484996696113667476495507620250671928552785465234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (235953424602673404002566216724423678748152361119620484996696113667476495507620250671928552785465234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (235953424602673404002566216724423678748152361119620484996696113667476495507620250671928552785465234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78918629304452629502807971323776329693227702357041375073446279138023455452829051999978038157355143821 : Int) * 235953424602673404002566216724423678748152361119620484996696113667476495507620250671928552785465234375 = (78918629304452629502807971323776329693227702357041375073446279138023455452829051999978038157355143821 : Int) * 235953424602673404002566216724423678748152361119620484996696113667476495507620250671928552785465234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082P00LogY ^ 2) * q11EdgeS000G006082P00LogH2)) = q11EdgeS000G006082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P00LogY ^ 2) 1 4 q11EdgeS000G006082P00LogH2 q11EdgeS000G006082P00LogH1 q11EdgeS000G006082P00LogH2_exact hBridge32
theorem q11EdgeS000G006082P00LogH0_exact : hsum (q11EdgeS000G006082P00LogY ^ 2) 0 6 = q11EdgeS000G006082P00LogH0 := by
  have hBridge1 : q11EdgeS000G006082P00LogY = N3.frac (178647894093) (2377671149645) := rfl
  have hInt2 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178647894093 : Int) * (178647894093 : Int) * (5653320095854175983626025 : Int) = (31915070063863744292649 : Int) * 2377671149645 * 2377671149645 := rfl
  have hBridge6 : (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogY) = N3.frac (31915070063863744292649) (5653320095854175983626025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P00LogY ^ 2) = (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogY) := pow_two q11EdgeS000G006082P00LogY
  have hBridge8 : (q11EdgeS000G006082P00LogY ^ 2) = N3.frac (31915070063863744292649) (5653320095854175983626025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P00LogH0 = N3.frac (445479643525167463421256935614805152718095674082239208230233337405254334247523705217320256176218899342470302849297080094227068) (444640078997302231373226235501682070264878779655777924195634346077883029585886647996949841524965927641419497522370629658203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P00LogH1 = N3.frac (78918629304452629502807971323776329693227702357041375073446279138023455452829051999978038157355143821) (235953424602673404002566216724423678748152361119620484996696113667476495507620250671928552785465234375) := rfl
  have hInt19 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (235953424602673404002566216724423678748152361119620484996696113667476495507620250671928552785465234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (444640078997302231373226235501682070264878779655777924195634346077883029585886647996949841524965927641419497522370629658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31915070063863744292649 : Int) * (78918629304452629502807971323776329693227702357041375073446279138023455452829051999978038157355143821 : Int) * (444640078997302231373226235501682070264878779655777924195634346077883029585886647996949841524965927641419497522370629658203125 : Int) = (839564527865232048030700113123082453216894426461284034598991327371304661637057220370414651252971701050805326926450436023943 : Int) * 5653320095854175983626025 * 235953424602673404002566216724423678748152361119620484996696113667476495507620250671928552785465234375 := rfl
  have hBridge23 : ((q11EdgeS000G006082P00LogY ^ 2) * q11EdgeS000G006082P00LogH1) = N3.frac (839564527865232048030700113123082453216894426461284034598991327371304661637057220370414651252971701050805326926450436023943) (444640078997302231373226235501682070264878779655777924195634346077883029585886647996949841524965927641419497522370629658203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (444640078997302231373226235501682070264878779655777924195634346077883029585886647996949841524965927641419497522370629658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (444640078997302231373226235501682070264878779655777924195634346077883029585886647996949841524965927641419497522370629658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 444640078997302231373226235501682070264878779655777924195634346077883029585886647996949841524965927641419497522370629658203125 + (839564527865232048030700113123082453216894426461284034598991327371304661637057220370414651252971701050805326926450436023943 : Int) * 1) * (444640078997302231373226235501682070264878779655777924195634346077883029585886647996949841524965927641419497522370629658203125 : Int) = (445479643525167463421256935614805152718095674082239208230233337405254334247523705217320256176218899342470302849297080094227068 : Int) * 1 * 444640078997302231373226235501682070264878779655777924195634346077883029585886647996949841524965927641419497522370629658203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082P00LogY ^ 2) * q11EdgeS000G006082P00LogH1)) = N3.frac (445479643525167463421256935614805152718095674082239208230233337405254334247523705217320256176218899342470302849297080094227068) (444640078997302231373226235501682070264878779655777924195634346077883029585886647996949841524965927641419497522370629658203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (444640078997302231373226235501682070264878779655777924195634346077883029585886647996949841524965927641419497522370629658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (444640078997302231373226235501682070264878779655777924195634346077883029585886647996949841524965927641419497522370629658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (445479643525167463421256935614805152718095674082239208230233337405254334247523705217320256176218899342470302849297080094227068 : Int) * 444640078997302231373226235501682070264878779655777924195634346077883029585886647996949841524965927641419497522370629658203125 = (445479643525167463421256935614805152718095674082239208230233337405254334247523705217320256176218899342470302849297080094227068 : Int) * 444640078997302231373226235501682070264878779655777924195634346077883029585886647996949841524965927641419497522370629658203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082P00LogY ^ 2) * q11EdgeS000G006082P00LogH1)) = q11EdgeS000G006082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P00LogY ^ 2) 0 5 q11EdgeS000G006082P00LogH1 q11EdgeS000G006082P00LogH0 q11EdgeS000G006082P00LogH1_exact hBridge32
theorem q11EdgeS000G006082P00LogP0_exact : (q11EdgeS000G006082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G006082P00LogP0 := by
  have hBridge1 : q11EdgeS000G006082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G006082P00LogP1_exact : (q11EdgeS000G006082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G006082P00LogP1 := by
  have hBridge1 : q11EdgeS000G006082P00LogP1 = N3.frac (31915070063863744292649) (5653320095854175983626025) := rfl
  have hBridge2 : q11EdgeS000G006082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082P00LogY = N3.frac (178647894093) (2377671149645) := rfl
  have hInt4 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178647894093 : Int) * (178647894093 : Int) * (5653320095854175983626025 : Int) = (31915070063863744292649 : Int) * 2377671149645 * 2377671149645 := rfl
  have hBridge8 : (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogY) = N3.frac (31915070063863744292649) (5653320095854175983626025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P00LogY ^ 2) = (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogY) := pow_two q11EdgeS000G006082P00LogY
  have hBridge10 : (q11EdgeS000G006082P00LogY ^ 2) = N3.frac (31915070063863744292649) (5653320095854175983626025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31915070063863744292649 : Int) * (5653320095854175983626025 : Int) = (31915070063863744292649 : Int) * 1 * 5653320095854175983626025 := rfl
  have hBridge15 : (q11EdgeS000G006082P00LogP0 * (q11EdgeS000G006082P00LogY ^ 2)) = N3.frac (31915070063863744292649) (5653320095854175983626025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31915070063863744292649 : Int) * 5653320095854175983626025 = (31915070063863744292649 : Int) * 5653320095854175983626025 := rfl
  have hBridge19 : (q11EdgeS000G006082P00LogP0 * (q11EdgeS000G006082P00LogY ^ 2)) = q11EdgeS000G006082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P00LogY ^ 2) 0 q11EdgeS000G006082P00LogP0 q11EdgeS000G006082P00LogP1 q11EdgeS000G006082P00LogP0_exact hBridge19
theorem q11EdgeS000G006082P00LogP2_exact : (q11EdgeS000G006082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G006082P00LogP2 := by
  have hBridge1 : q11EdgeS000G006082P00LogP2 = N3.frac (1018571697181331743202564475936857721355437201) (31960028106188669531528412805948237328907057300625) := rfl
  have hBridge2 : q11EdgeS000G006082P00LogP1 = N3.frac (31915070063863744292649) (5653320095854175983626025) := rfl
  have hBridge3 : q11EdgeS000G006082P00LogY = N3.frac (178647894093) (2377671149645) := rfl
  have hInt4 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178647894093 : Int) * (178647894093 : Int) * (5653320095854175983626025 : Int) = (31915070063863744292649 : Int) * 2377671149645 * 2377671149645 := rfl
  have hBridge8 : (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogY) = N3.frac (31915070063863744292649) (5653320095854175983626025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P00LogY ^ 2) = (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogY) := pow_two q11EdgeS000G006082P00LogY
  have hBridge10 : (q11EdgeS000G006082P00LogY ^ 2) = N3.frac (31915070063863744292649) (5653320095854175983626025) := hBridge9.trans hBridge8
  have hInt11 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31960028106188669531528412805948237328907057300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31915070063863744292649 : Int) * (31915070063863744292649 : Int) * (31960028106188669531528412805948237328907057300625 : Int) = (1018571697181331743202564475936857721355437201 : Int) * 5653320095854175983626025 * 5653320095854175983626025 := rfl
  have hBridge15 : (q11EdgeS000G006082P00LogP1 * (q11EdgeS000G006082P00LogY ^ 2)) = N3.frac (1018571697181331743202564475936857721355437201) (31960028106188669531528412805948237328907057300625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31960028106188669531528412805948237328907057300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31960028106188669531528412805948237328907057300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1018571697181331743202564475936857721355437201 : Int) * 31960028106188669531528412805948237328907057300625 = (1018571697181331743202564475936857721355437201 : Int) * 31960028106188669531528412805948237328907057300625 := rfl
  have hBridge19 : (q11EdgeS000G006082P00LogP1 * (q11EdgeS000G006082P00LogY ^ 2)) = q11EdgeS000G006082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P00LogY ^ 2) 1 q11EdgeS000G006082P00LogP1 q11EdgeS000G006082P00LogP2 q11EdgeS000G006082P00LogP1_exact hBridge19
theorem q11EdgeS000G006082P00LogP3_exact : (q11EdgeS000G006082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G006082P00LogP3 := by
  have hBridge1 : q11EdgeS000G006082P00LogP3 = N3.frac (32507787080610807690049950064420000908312206150031519709687885435449) (180680269156780687768222923955054698965765089919319993818602726435998765625) := rfl
  have hBridge2 : q11EdgeS000G006082P00LogP2 = N3.frac (1018571697181331743202564475936857721355437201) (31960028106188669531528412805948237328907057300625) := rfl
  have hBridge3 : q11EdgeS000G006082P00LogY = N3.frac (178647894093) (2377671149645) := rfl
  have hInt4 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178647894093 : Int) * (178647894093 : Int) * (5653320095854175983626025 : Int) = (31915070063863744292649 : Int) * 2377671149645 * 2377671149645 := rfl
  have hBridge8 : (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogY) = N3.frac (31915070063863744292649) (5653320095854175983626025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P00LogY ^ 2) = (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogY) := pow_two q11EdgeS000G006082P00LogY
  have hBridge10 : (q11EdgeS000G006082P00LogY ^ 2) = N3.frac (31915070063863744292649) (5653320095854175983626025) := hBridge9.trans hBridge8
  have hInt11 : (31960028106188669531528412805948237328907057300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180680269156780687768222923955054698965765089919319993818602726435998765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1018571697181331743202564475936857721355437201 : Int) * (31915070063863744292649 : Int) * (180680269156780687768222923955054698965765089919319993818602726435998765625 : Int) = (32507787080610807690049950064420000908312206150031519709687885435449 : Int) * 31960028106188669531528412805948237328907057300625 * 5653320095854175983626025 := rfl
  have hBridge15 : (q11EdgeS000G006082P00LogP2 * (q11EdgeS000G006082P00LogY ^ 2)) = N3.frac (32507787080610807690049950064420000908312206150031519709687885435449) (180680269156780687768222923955054698965765089919319993818602726435998765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180680269156780687768222923955054698965765089919319993818602726435998765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180680269156780687768222923955054698965765089919319993818602726435998765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32507787080610807690049950064420000908312206150031519709687885435449 : Int) * 180680269156780687768222923955054698965765089919319993818602726435998765625 = (32507787080610807690049950064420000908312206150031519709687885435449 : Int) * 180680269156780687768222923955054698965765089919319993818602726435998765625 := rfl
  have hBridge19 : (q11EdgeS000G006082P00LogP2 * (q11EdgeS000G006082P00LogY ^ 2)) = q11EdgeS000G006082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P00LogY ^ 2) 2 q11EdgeS000G006082P00LogP2 q11EdgeS000G006082P00LogP3 q11EdgeS000G006082P00LogP2_exact hBridge19
theorem q11EdgeS000G006082P00LogP4_exact : (q11EdgeS000G006082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G006082P00LogP4 := by
  have hBridge1 : q11EdgeS000G006082P00LogP4 = N3.frac (1037488302298858571820489827106722456201177924023353505198565926095370963301293445854714401) (1021443396548369714296823449023479128779880351167188246738944215010720759773247838406617111625390625) := rfl
  have hBridge2 : q11EdgeS000G006082P00LogP3 = N3.frac (32507787080610807690049950064420000908312206150031519709687885435449) (180680269156780687768222923955054698965765089919319993818602726435998765625) := rfl
  have hBridge3 : q11EdgeS000G006082P00LogY = N3.frac (178647894093) (2377671149645) := rfl
  have hInt4 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178647894093 : Int) * (178647894093 : Int) * (5653320095854175983626025 : Int) = (31915070063863744292649 : Int) * 2377671149645 * 2377671149645 := rfl
  have hBridge8 : (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogY) = N3.frac (31915070063863744292649) (5653320095854175983626025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P00LogY ^ 2) = (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogY) := pow_two q11EdgeS000G006082P00LogY
  have hBridge10 : (q11EdgeS000G006082P00LogY ^ 2) = N3.frac (31915070063863744292649) (5653320095854175983626025) := hBridge9.trans hBridge8
  have hInt11 : (180680269156780687768222923955054698965765089919319993818602726435998765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1021443396548369714296823449023479128779880351167188246738944215010720759773247838406617111625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32507787080610807690049950064420000908312206150031519709687885435449 : Int) * (31915070063863744292649 : Int) * (1021443396548369714296823449023479128779880351167188246738944215010720759773247838406617111625390625 : Int) = (1037488302298858571820489827106722456201177924023353505198565926095370963301293445854714401 : Int) * 180680269156780687768222923955054698965765089919319993818602726435998765625 * 5653320095854175983626025 := rfl
  have hBridge15 : (q11EdgeS000G006082P00LogP3 * (q11EdgeS000G006082P00LogY ^ 2)) = N3.frac (1037488302298858571820489827106722456201177924023353505198565926095370963301293445854714401) (1021443396548369714296823449023479128779880351167188246738944215010720759773247838406617111625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1021443396548369714296823449023479128779880351167188246738944215010720759773247838406617111625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1021443396548369714296823449023479128779880351167188246738944215010720759773247838406617111625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1037488302298858571820489827106722456201177924023353505198565926095370963301293445854714401 : Int) * 1021443396548369714296823449023479128779880351167188246738944215010720759773247838406617111625390625 = (1037488302298858571820489827106722456201177924023353505198565926095370963301293445854714401 : Int) * 1021443396548369714296823449023479128779880351167188246738944215010720759773247838406617111625390625 := rfl
  have hBridge19 : (q11EdgeS000G006082P00LogP3 * (q11EdgeS000G006082P00LogY ^ 2)) = q11EdgeS000G006082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P00LogY ^ 2) 3 q11EdgeS000G006082P00LogP3 q11EdgeS000G006082P00LogP4 q11EdgeS000G006082P00LogP3_exact hBridge19
theorem q11EdgeS000G006082P00LogP5_exact : (q11EdgeS000G006082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G006082P00LogP5 := by
  have hBridge1 : q11EdgeS000G006082P00LogP5 = N3.frac (33111511858307119884379789768806983117875038562498468276255011995962854383861021906185836472026637334513658738249) (5774546480484444563288652409112754159284139995529583431112134364647831553063462960999348591233323735602850617173644541015625) := rfl
  have hBridge2 : q11EdgeS000G006082P00LogP4 = N3.frac (1037488302298858571820489827106722456201177924023353505198565926095370963301293445854714401) (1021443396548369714296823449023479128779880351167188246738944215010720759773247838406617111625390625) := rfl
  have hBridge3 : q11EdgeS000G006082P00LogY = N3.frac (178647894093) (2377671149645) := rfl
  have hInt4 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178647894093 : Int) * (178647894093 : Int) * (5653320095854175983626025 : Int) = (31915070063863744292649 : Int) * 2377671149645 * 2377671149645 := rfl
  have hBridge8 : (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogY) = N3.frac (31915070063863744292649) (5653320095854175983626025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P00LogY ^ 2) = (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogY) := pow_two q11EdgeS000G006082P00LogY
  have hBridge10 : (q11EdgeS000G006082P00LogY ^ 2) = N3.frac (31915070063863744292649) (5653320095854175983626025) := hBridge9.trans hBridge8
  have hInt11 : (1021443396548369714296823449023479128779880351167188246738944215010720759773247838406617111625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5774546480484444563288652409112754159284139995529583431112134364647831553063462960999348591233323735602850617173644541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1037488302298858571820489827106722456201177924023353505198565926095370963301293445854714401 : Int) * (31915070063863744292649 : Int) * (5774546480484444563288652409112754159284139995529583431112134364647831553063462960999348591233323735602850617173644541015625 : Int) = (33111511858307119884379789768806983117875038562498468276255011995962854383861021906185836472026637334513658738249 : Int) * 1021443396548369714296823449023479128779880351167188246738944215010720759773247838406617111625390625 * 5653320095854175983626025 := rfl
  have hBridge15 : (q11EdgeS000G006082P00LogP4 * (q11EdgeS000G006082P00LogY ^ 2)) = N3.frac (33111511858307119884379789768806983117875038562498468276255011995962854383861021906185836472026637334513658738249) (5774546480484444563288652409112754159284139995529583431112134364647831553063462960999348591233323735602850617173644541015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5774546480484444563288652409112754159284139995529583431112134364647831553063462960999348591233323735602850617173644541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5774546480484444563288652409112754159284139995529583431112134364647831553063462960999348591233323735602850617173644541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33111511858307119884379789768806983117875038562498468276255011995962854383861021906185836472026637334513658738249 : Int) * 5774546480484444563288652409112754159284139995529583431112134364647831553063462960999348591233323735602850617173644541015625 = (33111511858307119884379789768806983117875038562498468276255011995962854383861021906185836472026637334513658738249 : Int) * 5774546480484444563288652409112754159284139995529583431112134364647831553063462960999348591233323735602850617173644541015625 := rfl
  have hBridge19 : (q11EdgeS000G006082P00LogP4 * (q11EdgeS000G006082P00LogY ^ 2)) = q11EdgeS000G006082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P00LogY ^ 2) 4 q11EdgeS000G006082P00LogP4 q11EdgeS000G006082P00LogP5 q11EdgeS000G006082P00LogP4_exact hBridge19
theorem q11EdgeS000G006082P00LogP6_exact : (q11EdgeS000G006082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G006082P00LogP6 := by
  have hBridge1 : q11EdgeS000G006082P00LogP6 = N3.frac (1056756220878326939070313908551819502308569558278726079138000384365479822465585155894165811190871649094368020201674567900984860345831601) (32645359662566714704515239161408659001507843017779284957642228675555771338721849848990877556831553553560069019393555303217913586615111126523681640625) := rfl
  have hBridge2 : q11EdgeS000G006082P00LogP5 = N3.frac (33111511858307119884379789768806983117875038562498468276255011995962854383861021906185836472026637334513658738249) (5774546480484444563288652409112754159284139995529583431112134364647831553063462960999348591233323735602850617173644541015625) := rfl
  have hBridge3 : q11EdgeS000G006082P00LogY = N3.frac (178647894093) (2377671149645) := rfl
  have hInt4 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178647894093 : Int) * (178647894093 : Int) * (5653320095854175983626025 : Int) = (31915070063863744292649 : Int) * 2377671149645 * 2377671149645 := rfl
  have hBridge8 : (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogY) = N3.frac (31915070063863744292649) (5653320095854175983626025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P00LogY ^ 2) = (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogY) := pow_two q11EdgeS000G006082P00LogY
  have hBridge10 : (q11EdgeS000G006082P00LogY ^ 2) = N3.frac (31915070063863744292649) (5653320095854175983626025) := hBridge9.trans hBridge8
  have hInt11 : (5774546480484444563288652409112754159284139995529583431112134364647831553063462960999348591233323735602850617173644541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32645359662566714704515239161408659001507843017779284957642228675555771338721849848990877556831553553560069019393555303217913586615111126523681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33111511858307119884379789768806983117875038562498468276255011995962854383861021906185836472026637334513658738249 : Int) * (31915070063863744292649 : Int) * (32645359662566714704515239161408659001507843017779284957642228675555771338721849848990877556831553553560069019393555303217913586615111126523681640625 : Int) = (1056756220878326939070313908551819502308569558278726079138000384365479822465585155894165811190871649094368020201674567900984860345831601 : Int) * 5774546480484444563288652409112754159284139995529583431112134364647831553063462960999348591233323735602850617173644541015625 * 5653320095854175983626025 := rfl
  have hBridge15 : (q11EdgeS000G006082P00LogP5 * (q11EdgeS000G006082P00LogY ^ 2)) = N3.frac (1056756220878326939070313908551819502308569558278726079138000384365479822465585155894165811190871649094368020201674567900984860345831601) (32645359662566714704515239161408659001507843017779284957642228675555771338721849848990877556831553553560069019393555303217913586615111126523681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32645359662566714704515239161408659001507843017779284957642228675555771338721849848990877556831553553560069019393555303217913586615111126523681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32645359662566714704515239161408659001507843017779284957642228675555771338721849848990877556831553553560069019393555303217913586615111126523681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1056756220878326939070313908551819502308569558278726079138000384365479822465585155894165811190871649094368020201674567900984860345831601 : Int) * 32645359662566714704515239161408659001507843017779284957642228675555771338721849848990877556831553553560069019393555303217913586615111126523681640625 = (1056756220878326939070313908551819502308569558278726079138000384365479822465585155894165811190871649094368020201674567900984860345831601 : Int) * 32645359662566714704515239161408659001507843017779284957642228675555771338721849848990877556831553553560069019393555303217913586615111126523681640625 := rfl
  have hBridge19 : (q11EdgeS000G006082P00LogP5 * (q11EdgeS000G006082P00LogY ^ 2)) = q11EdgeS000G006082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P00LogY ^ 2) 5 q11EdgeS000G006082P00LogP5 q11EdgeS000G006082P00LogP6 q11EdgeS000G006082P00LogP5_exact hBridge19
def q11EdgeS000G006082P00LogPositive : QI := ⟨((1689783812169 : Rat) / 1099511627776), ((1689783812171 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G006082P00LogPositive_exact : logPos q11EdgeS000G006082P00LogArgument q11EdgeS000G006082P00LogK = q11EdgeS000G006082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G006082P00LogArgument q11EdgeS000G006082P00LogK q11EdgeS000G006082P00LogDown q11EdgeS000G006082P00LogUp q11EdgeS000G006082P00LogY q11EdgeS000G006082P00LogH0 q11EdgeS000G006082P00LogP6 q11EdgeS000G006082P00LogPositive
    q11EdgeS000G006082P00LogDown_exact q11EdgeS000G006082P00LogUp_exact q11EdgeS000G006082P00LogY_exact q11EdgeS000G006082P00LogH0_exact q11EdgeS000G006082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P00LogDown = N3.frac (1278159521869) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G006082P00LogUp = N3.frac (639079760935) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G006082P00LogY = N3.frac (178647894093) (2377671149645) := rfl
  have hBridge7 : q11EdgeS000G006082P00LogH0 = N3.frac (445479643525167463421256935614805152718095674082239208230233337405254334247523705217320256176218899342470302849297080094227068) (444640078997302231373226235501682070264878779655777924195634346077883029585886647996949841524965927641419497522370629658203125) := rfl
  have hBridge8 : q11EdgeS000G006082P00LogP6 = N3.frac (1056756220878326939070313908551819502308569558278726079138000384365479822465585155894165811190871649094368020201674567900984860345831601) (32645359662566714704515239161408659001507843017779284957642228675555771338721849848990877556831553553560069019393555303217913586615111126523681640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1278159521869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1278159521868 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G006082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2377671149645 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2377671149644 rfl
  have hInt15 : (0 : Int) * 2377671149645 ≤ (178647894093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178647894093 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G006082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (444640078997302231373226235501682070264878779655777924195634346077883029585886647996949841524965927641419497522370629658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1057207887807759215322702610437959921337977997690718134389045577529047939663310654609563166152066297144627779993733204125202357623681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (178647894093 : Int) * (445479643525167463421256935614805152718095674082239208230233337405254334247523705217320256176218899342470302849297080094227068 : Int) * (1057207887807759215322702610437959921337977997690718134389045577529047939663310654609563166152066297144627779993733204125202357623681640625 : Int) = (79584000177071510185370160478655430765613047068085315044206899221451811726380837737170780674632783074918662000418860904167615704757909324 : Int) * 2377671149645 * 444640078997302231373226235501682070264878779655777924195634346077883029585886647996949841524965927641419497522370629658203125 := rfl
  have hBridge21 : (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogH0) = N3.frac (79584000177071510185370160478655430765613047068085315044206899221451811726380837737170780674632783074918662000418860904167615704757909324) (1057207887807759215322702610437959921337977997690718134389045577529047939663310654609563166152066297144627779993733204125202357623681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1057207887807759215322702610437959921337977997690718134389045577529047939663310654609563166152066297144627779993733204125202357623681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1057207887807759215322702610437959921337977997690718134389045577529047939663310654609563166152066297144627779993733204125202357623681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (79584000177071510185370160478655430765613047068085315044206899221451811726380837737170780674632783074918662000418860904167615704757909324 : Int) * (1057207887807759215322702610437959921337977997690718134389045577529047939663310654609563166152066297144627779993733204125202357623681640625 : Int) = (159168000354143020370740320957310861531226094136170630088413798442903623452761675474341561349265566149837324000837721808335231409515818648 : Int) * 1 * 1057207887807759215322702610437959921337977997690718134389045577529047939663310654609563166152066297144627779993733204125202357623681640625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogH0)) = N3.frac (159168000354143020370740320957310861531226094136170630088413798442903623452761675474341561349265566149837324000837721808335231409515818648) (1057207887807759215322702610437959921337977997690718134389045577529047939663310654609563166152066297144627779993733204125202357623681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32645359662566714704515239161408659001507843017779284957642228675555771338721849848990877556831553553560069019393555303217913586615111126523681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (77619929839469509822995475169328651965772930896567458640103252983608676548253521435331209483669108761304554387907022438506023165445416556330993178782823486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (178647894093 : Int) * (1056756220878326939070313908551819502308569558278726079138000384365479822465585155894165811190871649094368020201674567900984860345831601 : Int) * (77619929839469509822995475169328651965772930896567458640103252983608676548253521435331209483669108761304554387907022438506023165445416556330993178782823486328125 : Int) = (188787273429590266450062303015230337450873303453701647960802629397917532328960299067453828554208272575766917435754842707626680641458519209460632893 : Int) * 2377671149645 * 32645359662566714704515239161408659001507843017779284957642228675555771338721849848990877556831553553560069019393555303217913586615111126523681640625 := rfl
  have hBridge31 : (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogP6) = N3.frac (188787273429590266450062303015230337450873303453701647960802629397917532328960299067453828554208272575766917435754842707626680641458519209460632893) (77619929839469509822995475169328651965772930896567458640103252983608676548253521435331209483669108761304554387907022438506023165445416556330993178782823486328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2377671149645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (178647894093 : Int) * (178647894093 : Int) * (5653320095854175983626025 : Int) = (31915070063863744292649 : Int) * 2377671149645 * 2377671149645 := rfl
  have hBridge36 : (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogY) = N3.frac (31915070063863744292649) (5653320095854175983626025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G006082P00LogY ^ 2) = (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogY) := pow_two q11EdgeS000G006082P00LogY
  have hBridge38 : (q11EdgeS000G006082P00LogY ^ 2) = N3.frac (31915070063863744292649) (5653320095854175983626025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5653320095854175983626025 - (31915070063863744292649 : Int) * 1) * (5653320095854175983626025 : Int) = (5621405025790312239333376 : Int) * 1 * 5653320095854175983626025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G006082P00LogY ^ 2)) = N3.frac (5621405025790312239333376) (5653320095854175983626025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (77619929839469509822995475169328651965772930896567458640103252983608676548253521435331209483669108761304554387907022438506023165445416556330993178782823486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5653320095854175983626025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (77181736802957119743628002269310819432619537935588154679699534360271006853368100586314410789511308913592727455367371995897368670021227868178092969164800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5621405025790312239333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (188787273429590266450062303015230337450873303453701647960802629397917532328960299067453828554208272575766917435754842707626680641458519209460632893 : Int) * 5653320095854175983626025 * (77181736802957119743628002269310819432619537935588154679699534360271006853368100586314410789511308913592727455367371995897368670021227868178092969164800000000000 : Int) = (188787273429590266450062303015230337450873303453701647960802629397917532328960299067453828554208272575766917435754842707626680641458519209460632893 : Int) * 77619929839469509822995475169328651965772930896567458640103252983608676548253521435331209483669108761304554387907022438506023165445416556330993178782823486328125 * (5621405025790312239333376 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogP6) / ((1 : Rat) - (q11EdgeS000G006082P00LogY ^ 2))) = N3.frac (188787273429590266450062303015230337450873303453701647960802629397917532328960299067453828554208272575766917435754842707626680641458519209460632893) (77181736802957119743628002269310819432619537935588154679699534360271006853368100586314410789511308913592727455367371995897368670021227868178092969164800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77181736802957119743628002269310819432619537935588154679699534360271006853368100586314410789511308913592727455367371995897368670021227868178092969164800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38590868401478559871814001134655409716309768967794077339849767180135503426684050293157205394755654456796363727683685997948684335010613934089046484582400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (188787273429590266450062303015230337450873303453701647960802629397917532328960299067453828554208272575766917435754842707626680641458519209460632893 : Int) * (38590868401478559871814001134655409716309768967794077339849767180135503426684050293157205394755654456796363727683685997948684335010613934089046484582400000000000 : Int) = (188787273429590266450062303015230337450873303453701647960802629397917532328960299067453828554208272575766917435754842707626680641458519209460632893 : Int) * 1 * 77181736802957119743628002269310819432619537935588154679699534360271006853368100586314410789511308913592727455367371995897368670021227868178092969164800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogP6) / ((1 : Rat) - (q11EdgeS000G006082P00LogY ^ 2)))) = N3.frac (188787273429590266450062303015230337450873303453701647960802629397917532328960299067453828554208272575766917435754842707626680641458519209460632893) (38590868401478559871814001134655409716309768967794077339849767180135503426684050293157205394755654456796363727683685997948684335010613934089046484582400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G006082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G006082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G006082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G006082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((639079760935 : Int) * 1099511627776 - (1278159521869 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G006082P00LogUp - q11EdgeS000G006082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1278159521869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1278159521869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1278159521869 : Int) = (1 : Int) * 1099511627776 * (1278159521869 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G006082P00LogUp - q11EdgeS000G006082P00LogDown) / q11EdgeS000G006082P00LogDown) = N3.frac (1) (1278159521869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1057207887807759215322702610437959921337977997690718134389045577529047939663310654609563166152066297144627779993733204125202357623681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38590868401478559871814001134655409716309768967794077339849767180135503426684050293157205394755654456796363727683685997948684335010613934089046484582400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2971496866913849110129678087368466548155852210520143955168432072870433763854671872573104815396185393173320007031643821842048693795817272924856579312844800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((159168000354143020370740320957310861531226094136170630088413798442903623452761675474341561349265566149837324000837721808335231409515818648 : Int) * 38590868401478559871814001134655409716309768967794077339849767180135503426684050293157205394755654456796363727683685997948684335010613934089046484582400000000000 - (188787273429590266450062303015230337450873303453701647960802629397917532328960299067453828554208272575766917435754842707626680641458519209460632893 : Int) * 1057207887807759215322702610437959921337977997690718134389045577529047939663310654609563166152066297144627779993733204125202357623681640625) * (2971496866913849110129678087368466548155852210520143955168432072870433763854671872573104815396185393173320007031643821842048693795817272924856579312844800000000000 : Int) = (447373898567872349915373600469995977303258055075725954196754731351222368922697984060385340249378494224098055471369453937640658004160451599725130118019660746065063 : Int) * 1057207887807759215322702610437959921337977997690718134389045577529047939663310654609563166152066297144627779993733204125202357623681640625 * 38590868401478559871814001134655409716309768967794077339849767180135503426684050293157205394755654456796363727683685997948684335010613934089046484582400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogP6) / ((1 : Rat) - (q11EdgeS000G006082P00LogY ^ 2))))) = N3.frac (447373898567872349915373600469995977303258055075725954196754731351222368922697984060385340249378494224098055471369453937640658004160451599725130118019660746065063) (2971496866913849110129678087368466548155852210520143955168432072870433763854671872573104815396185393173320007031643821842048693795817272924856579312844800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G006082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2971496866913849110129678087368466548155852210520143955168432072870433763854671872573104815396185393173320007031643821842048693795817272924856579312844800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (29018524090955557716110137571957681134334494243360780812191719461625329725143280005596726712853372980208203193668396697676256775349778055906802532352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((447373898567872349915373600469995977303258055075725954196754731351222368922697984060385340249378494224098055471369453937640658004160451599725130118019660746065063 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2971496866913849110129678087368466548155852210520143955168432072870433763854671872573104815396185393173320007031643821842048693795817272924856579312844800000000000) * (29018524090955557716110137571957681134334494243360780812191719461625329725143280005596726712853372980208203193668396697676256775349778055906802532352000000000000000000000 : Int) = (44597102043515267991509842005005017637819002897511907999539998271396029817347313585589214239647064588998373774788657884561507852750328966244079023876103421179211216376943 : Int) * 2971496866913849110129678087368466548155852210520143955168432072870433763854671872573104815396185393173320007031643821842048693795817272924856579312844800000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogP6) / ((1 : Rat) - (q11EdgeS000G006082P00LogY ^ 2))))) + ((q11EdgeS000G006082P00LogK : Rat) * L2.lo)) = N3.frac (44597102043515267991509842005005017637819002897511907999539998271396029817347313585589214239647064588998373774788657884561507852750328966244079023876103421179211216376943) (29018524090955557716110137571957681134334494243360780812191719461625329725143280005596726712853372980208203193668396697676256775349778055906802532352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1057207887807759215322702610437959921337977997690718134389045577529047939663310654609563166152066297144627779993733204125202357623681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38590868401478559871814001134655409716309768967794077339849767180135503426684050293157205394755654456796363727683685997948684335010613934089046484582400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (594299373382769822025935617473693309631170442104028791033686414574086752770934374514620963079237078634664001406328764368409738759163454584971315862568960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((159168000354143020370740320957310861531226094136170630088413798442903623452761675474341561349265566149837324000837721808335231409515818648 : Int) * 38590868401478559871814001134655409716309768967794077339849767180135503426684050293157205394755654456796363727683685997948684335010613934089046484582400000000000 + (188787273429590266450062303015230337450873303453701647960802629397917532328960299067453828554208272575766917435754842707626680641458519209460632893 : Int) * 1057207887807759215322702610437959921337977997690718134389045577529047939663310654609563166152066297144627779993733204125202357623681640625) * (594299373382769822025935617473693309631170442104028791033686414574086752770934374514620963079237078634664001406328764368409738759163454584971315862568960000000000 : Int) = (89474779713580284631096351474205857379584480109538677737097320281001666505525052672072800027086976422739080709069224408585152849987485221708782945995583536706117 : Int) * 1057207887807759215322702610437959921337977997690718134389045577529047939663310654609563166152066297144627779993733204125202357623681640625 * 38590868401478559871814001134655409716309768967794077339849767180135503426684050293157205394755654456796363727683685997948684335010613934089046484582400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogP6) / ((1 : Rat) - (q11EdgeS000G006082P00LogY ^ 2))))) = N3.frac (89474779713580284631096351474205857379584480109538677737097320281001666505525052672072800027086976422739080709069224408585152849987485221708782945995583536706117) (594299373382769822025935617473693309631170442104028791033686414574086752770934374514620963079237078634664001406328764368409738759163454584971315862568960000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (594299373382769822025935617473693309631170442104028791033686414574086752770934374514620963079237078634664001406328764368409738759163454584971315862568960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1278159521869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (594299373382769822025935617473693309631170442104028791033686414574086752770934374514620963079237078634664001406328764368409738759163454584971315862568960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((89474779713580284631096351474205857379584480109538677737097320281001666505525052672072800027086976422739080709069224408585152849987485221708782945995583536706117 : Int) * 1278159521869 + (1 : Int) * 594299373382769822025935617473693309631170442104028791033686414574086752770934374514620963079237078634664001406328764368409738759163454584971315862568960000000000) * (594299373382769822025935617473693309631170442104028791033686414574086752770934374514620963079237078634664001406328764368409738759163454584971315862568960000000000 : Int) = (89474779714045249577344805921806869070916562398087065378733078146981067076009859675297898319580946388559941013356967845094968370926189750643265779567423536706117 : Int) * 594299373382769822025935617473693309631170442104028791033686414574086752770934374514620963079237078634664001406328764368409738759163454584971315862568960000000000 * 1278159521869 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogP6) / ((1 : Rat) - (q11EdgeS000G006082P00LogY ^ 2))))) + ((q11EdgeS000G006082P00LogUp - q11EdgeS000G006082P00LogDown) / q11EdgeS000G006082P00LogDown)) = N3.frac (89474779714045249577344805921806869070916562398087065378733078146981067076009859675297898319580946388559941013356967845094968370926189750643265779567423536706117) (594299373382769822025935617473693309631170442104028791033686414574086752770934374514620963079237078634664001406328764368409738759163454584971315862568960000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G006082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (594299373382769822025935617473693309631170442104028791033686414574086752770934374514620963079237078634664001406328764368409738759163454584971315862568960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (29018524090955557716110137571957681134334494243360780812191719461625329725143280005596726712853372980208203193668396697676256775349778055906802532352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((89474779714045249577344805921806869070916562398087065378733078146981067076009859675297898319580946388559941013356967845094968370926189750643265779567423536706117 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 594299373382769822025935617473693309631170442104028791033686414574086752770934374514620963079237078634664001406328764368409738759163454584971315862568960000000000) * (29018524090955557716110137571957681134334494243360780812191719461625329725143280005596726712853372980208203193668396697676256775349778055906802532352000000000000000000000 : Int) = (44597102043538255276444348087747850316252441501901032079551935417926530348281768453380669502110302689231263025044593002473429960802416708403994025510957830195961559722897 : Int) * 594299373382769822025935617473693309631170442104028791033686414574086752770934374514620963079237078634664001406328764368409738759163454584971315862568960000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogP6) / ((1 : Rat) - (q11EdgeS000G006082P00LogY ^ 2))))) + ((q11EdgeS000G006082P00LogUp - q11EdgeS000G006082P00LogDown) / q11EdgeS000G006082P00LogDown)) + ((q11EdgeS000G006082P00LogK : Rat) * L2.hi)) = N3.frac (44597102043538255276444348087747850316252441501901032079551935417926530348281768453380669502110302689231263025044593002473429960802416708403994025510957830195961559722897) (29018524090955557716110137571957681134334494243360780812191719461625329725143280005596726712853372980208203193668396697676256775349778055906802532352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (29018524090955557716110137571957681134334494243360780812191719461625329725143280005596726712853372980208203193668396697676256775349778055906802532352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689783812169 : Int) * 29018524090955557716110137571957681134334494243360780812191719461625329725143280005596726712853372980208203193668396697676256775349778055906802532352000000000000000000000 ≤ (44597102043515267991509842005005017637819002897511907999539998271396029817347313585589214239647064588998373774788657884561507852750328966244079023876103421179211216376943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25000682967765198637958502488888416967813045668027614642636996691172065242083524189693335963572190612002885579044441521857728496252293166726127777389037930329547124768768 rfl
  have hInt114 : (44597102043515267991509842005005017637819002897511907999539998271396029817347313585589214239647064588998373774788657884561507852750328966244079023876103421179211216376943 : Int) * 1099511627776 < ((1689783812169 : Int)+1) * 29018524090955557716110137571957681134334494243360780812191719461625329725143280005596726712853372980208203193668396697676256775349778055906802532352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4017841123190359078151635083069264166521448575333166169554722770453264483059755815903390749281182368205317614623955175818528279097484889180674754962962069670452875231231 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogP6) / ((1 : Rat) - (q11EdgeS000G006082P00LogY ^ 2))))) + ((q11EdgeS000G006082P00LogK : Rat) * L2.lo))) = N3.frac (1689783812169) 1099511627776 := root129_rdn_cert (1689783812169 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (29018524090955557716110137571957681134334494243360780812191719461625329725143280005596726712853372980208203193668396697676256775349778055906802532352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689783812171 : Int)-1) * 29018524090955557716110137571957681134334494243360780812191719461625329725143280005596726712853372980208203193668396697676256775349778055906802532352000000000000000000000 < (44597102043538255276444348087747850316252441501901032079551935417926530348281768453380669502110302689231263025044593002473429960802416708403994025510957830195961559722897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21256945953299145508993665978486785414322066749430311323196546829321449565530093918932844197644721872230128485756016045453821698327240656159797679814699592446319968387071 rfl
  have hInt118 : (44597102043538255276444348087747850316252441501901032079551935417926530348281768453380669502110302689231263025044593002473429960802416708403994025510957830195961559722897 : Int) * 1099511627776 ≤ (1689783812171 : Int) * 29018524090955557716110137571957681134334494243360780812191719461625329725143280005596726712853372980208203193668396697676256775349778055906802532352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7761578137656412207116471593470895720012427493930469488995172632303880159613186086663882515208651107978074707912380652222435077022537399747004852537300407553680031612928 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogP6) / ((1 : Rat) - (q11EdgeS000G006082P00LogY ^ 2))))) + ((q11EdgeS000G006082P00LogUp - q11EdgeS000G006082P00LogDown) / q11EdgeS000G006082P00LogDown)) + ((q11EdgeS000G006082P00LogK : Rat) * L2.hi))) = N3.frac (1689783812171) 1099511627776 := root129_rup_cert (1689783812171 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G006082P00LogPositive.lo = N3.frac (1689783812169) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G006082P00LogPositive.hi = N3.frac (1689783812171) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689783812169 : Int) * 1099511627776 = (1689783812169 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogP6) / ((1 : Rat) - (q11EdgeS000G006082P00LogY ^ 2))))) + ((q11EdgeS000G006082P00LogK : Rat) * L2.lo))) = q11EdgeS000G006082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689783812171 : Int) * 1099511627776 = (1689783812171 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082P00LogY * q11EdgeS000G006082P00LogP6) / ((1 : Rat) - (q11EdgeS000G006082P00LogY ^ 2))))) + ((q11EdgeS000G006082P00LogUp - q11EdgeS000G006082P00LogDown) / q11EdgeS000G006082P00LogDown)) + ((q11EdgeS000G006082P00LogK : Rat) * L2.hi))) = q11EdgeS000G006082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G006082P00LogValue : QI := ⟨((1689783812169 : Rat) / 1099511627776), ((1689783812171 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G006082P00LogValue_exact : logI q11EdgeS000G006082P00LogArgument = q11EdgeS000G006082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G006082P00LogArgument q11EdgeS000G006082P00LogK q11EdgeS000G006082P00LogPositive q11EdgeS000G006082P00LogValue q11EdgeS000G006082P00LogK_exact q11EdgeS000G006082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P00LogArgument = N3.frac (116253710072773426332201986368762733892756481) (25001242765487248743070321215970812025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25001242765487248743070321215970812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001242765487248743070321215970812024999999 rfl
  have hInt7 : (0 : Int) * 25001242765487248743070321215970812025000000 < (116253710072773426332201986368762733892756481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116253710072773426332201986368762733892756480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G006082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082P00LogPositive.lo = N3.frac (1689783812169) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G006082P00LogPositive.hi = N3.frac (1689783812171) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G006082P00LogValue.lo = N3.frac (1689783812169) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G006082P00LogValue.hi = N3.frac (1689783812171) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1689783812169 : Int) * 1099511627776 = (1689783812169 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G006082P00LogPositive.lo = q11EdgeS000G006082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1689783812171 : Int) * 1099511627776 = (1689783812171 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G006082P00LogPositive.hi = q11EdgeS000G006082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G006082P00AtanMagnitude : Rat := ((10781950265143280258559 : Rat) / 57083734550000000000)
def q11EdgeS000G006082P00AtanReduced : Rat := ((57083734550000000000 : Rat) / 10781950265143280258559)
def q11EdgeS000G006082P00AtanRatio : Rat := ((57083734550000000000 : Rat) / 10781950265143280258559)
def q11EdgeS000G006082P00AtanDown : Rat := ((5821231627 : Rat) / 1099511627776)
def q11EdgeS000G006082P00AtanUp : Rat := ((1455307907 : Rat) / 274877906944)
def q11EdgeS000G006082P00AtanIndex : Nat := 0
theorem q11EdgeS000G006082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G006082P00AtanArgument = q11EdgeS000G006082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G006082P00AtanArgument = N3.frac (10781950265143280258559) (57083734550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt5 : (0 : Int) * 57083734550000000000 ≤ (10781950265143280258559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781950265143280258559 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G006082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G006082P00AtanMagnitude = N3.frac (10781950265143280258559) (57083734550000000000) := rfl
  have hInt8 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10781950265143280258559 : Int) * 57083734550000000000 = (10781950265143280258559 : Int) * 57083734550000000000 := rfl
  have hBridge11 : q11EdgeS000G006082P00AtanArgument = q11EdgeS000G006082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G006082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G006082P00AtanMagnitude = q11EdgeS000G006082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G006082P00AtanMagnitude = N3.frac (10781950265143280258559) (57083734550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt5 : (1 : Int) * 57083734550000000000 < (10781950265143280258559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10724866530593280258558 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G006082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10781950265143280258559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10781950265143280258559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 57083734550000000000 * (10781950265143280258559 : Int) = (57083734550000000000 : Int) * 1 * (10781950265143280258559 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G006082P00AtanMagnitude) = N3.frac (57083734550000000000) (10781950265143280258559) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G006082P00AtanReduced = N3.frac (57083734550000000000) (10781950265143280258559) := rfl
  have hInt14 : (10781950265143280258559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10781950265143280258559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57083734550000000000 : Int) * 10781950265143280258559 = (57083734550000000000 : Int) * 10781950265143280258559 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G006082P00AtanMagnitude) = q11EdgeS000G006082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G006082P00AtanIndex_exact : atIdx q11EdgeS000G006082P00AtanReduced = q11EdgeS000G006082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G006082P00AtanReduced = N3.frac (57083734550000000000) (10781950265143280258559) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10781950265143280258559 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10781950265143280258558 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (57083734550000000000 : Int) * 8 < (1 : Int) * 10781950265143280258559 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10325280388743280258558 rfl
  have hBridge13 : q11EdgeS000G006082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G006082P00AtanIndex]
theorem q11EdgeS000G006082P00AtanRatio_exact : (q11EdgeS000G006082P00AtanReduced - (q11EdgeS000G006082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G006082P00AtanReduced * ((q11EdgeS000G006082P00AtanIndex : Rat) / 4)) = q11EdgeS000G006082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G006082P00AtanReduced = N3.frac (57083734550000000000) (10781950265143280258559) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G006082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G006082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G006082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G006082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10781950265143280258559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10781950265143280258559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((57083734550000000000 : Int) * 1 - (0 : Int) * 10781950265143280258559) * (10781950265143280258559 : Int) = (57083734550000000000 : Int) * 10781950265143280258559 * 1 := rfl
  have hBridge16 : (q11EdgeS000G006082P00AtanReduced - ((q11EdgeS000G006082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (57083734550000000000) (10781950265143280258559) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10781950265143280258559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57083734550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10781950265143280258559 * 1 := rfl
  have hBridge22 : (q11EdgeS000G006082P00AtanReduced * ((q11EdgeS000G006082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G006082P00AtanReduced * ((q11EdgeS000G006082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10781950265143280258559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10781950265143280258559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (57083734550000000000 : Int) * 1 * (10781950265143280258559 : Int) = (57083734550000000000 : Int) * 10781950265143280258559 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082P00AtanReduced - ((q11EdgeS000G006082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082P00AtanReduced * ((q11EdgeS000G006082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (57083734550000000000) (10781950265143280258559) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G006082P00AtanRatio = N3.frac (57083734550000000000) (10781950265143280258559) := rfl
  have hInt35 : (10781950265143280258559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10781950265143280258559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (57083734550000000000 : Int) * 10781950265143280258559 = (57083734550000000000 : Int) * 10781950265143280258559 := rfl
  have hBridge38 : ((q11EdgeS000G006082P00AtanReduced - ((q11EdgeS000G006082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082P00AtanReduced * ((q11EdgeS000G006082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G006082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G006082P00AtanDown_exact : rdn q11EdgeS000G006082P00AtanRatio = q11EdgeS000G006082P00AtanDown := by
  have hBridge1 : q11EdgeS000G006082P00AtanRatio = N3.frac (57083734550000000000) (10781950265143280258559) := rfl
  have hInt2 : 0 < (10781950265143280258559 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (5821231627 : Int) * 10781950265143280258559 ≤ (57083734550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10410492133151611754507 rfl
  have hInt4 : (57083734550000000000 : Int) * 1099511627776 < ((5821231627 : Int)+1) * 10781950265143280258559 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371458131991668504051 rfl
  have hBridge5 : (rdn q11EdgeS000G006082P00AtanRatio) = N3.frac (5821231627) 1099511627776 := root129_rdn_cert (5821231627 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082P00AtanDown = N3.frac (5821231627) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5821231627 : Int) * 1099511627776 = (5821231627 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G006082P00AtanRatio) = q11EdgeS000G006082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G006082P00AtanUp_exact : rup q11EdgeS000G006082P00AtanRatio = q11EdgeS000G006082P00AtanUp := by
  have hBridge1 : q11EdgeS000G006082P00AtanRatio = N3.frac (57083734550000000000) (10781950265143280258559) := rfl
  have hInt2 : 0 < (10781950265143280258559 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((5821231628 : Int)-1) * 10781950265143280258559 < (57083734550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10410492133151611754506 rfl
  have hInt4 : (57083734550000000000 : Int) * 1099511627776 ≤ (5821231628 : Int) * 10781950265143280258559 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 371458131991668504052 rfl
  have hBridge5 : (rup q11EdgeS000G006082P00AtanRatio) = N3.frac (5821231628) 1099511627776 := root129_rup_cert (5821231628 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082P00AtanUp = N3.frac (1455307907) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5821231628 : Int) * 274877906944 = (1455307907 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G006082P00AtanRatio) = q11EdgeS000G006082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G006082P00AtanH0 : Rat := ((8947412228191799910500314713248131371681895438363743240927363778541120838563985896814380934608828108404117904982932542771453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G006082P00AtanH1 : Rat := ((2467023535550078979189301359507664172785177754942474650265356235263474960856928128233692249211175003 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G006082P00AtanH2 : Rat := ((1224400501292203268694701066215629987357383279585946505487419301127890774413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G006082P00AtanH3 : Rat := ((144685507743591753943194566525128686516429570390799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G006082P00AtanH4 : Rat := ((13297879035122024256163775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G006082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082P00AtanP1 : Rat := ((33886737655185067129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G006082P00AtanP2 : Rat := ((1148310988911337541523008334832236302641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G006082P00AtanP3 : Rat := ((38912513227804623942659824663197971464533223316034344987689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G006082P00AtanP4 : Rat := ((1318618127254533970246089565996081106720874916079550092531795683621562143574881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G006082P00AtanP5 : Rat := ((44683666545645830930073166166648424441008096348929830021142893348181800428983871123250544023186649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G006082P00AtanP6 : Rat := ((1514183685704069833152670053225485210273932944170819288187264156021952166953244102155364369565840195091627357561560721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G006082P00AtanH6_exact : hsum (-q11EdgeS000G006082P00AtanDown ^ 2) 6 0 = q11EdgeS000G006082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G006082P00AtanDown = N3.frac (5821231627) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5821231627 : Int) * (5821231627 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (33886737655185067129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanDown) = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P00AtanDown ^ 2) = (q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanDown) := pow_two q11EdgeS000G006082P00AtanDown
  have hBridge8 : (q11EdgeS000G006082P00AtanDown ^ 2) = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P00AtanDown ^ 2)) = N3.frac (-33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G006082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G006082P00AtanH5_exact : hsum (-q11EdgeS000G006082P00AtanDown ^ 2) 5 1 = q11EdgeS000G006082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G006082P00AtanDown = N3.frac (5821231627) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5821231627 : Int) * (5821231627 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (33886737655185067129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanDown) = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P00AtanDown ^ 2) = (q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanDown) := pow_two q11EdgeS000G006082P00AtanDown
  have hBridge8 : (q11EdgeS000G006082P00AtanDown ^ 2) = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P00AtanDown ^ 2)) = N3.frac (-33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-33886737655185067129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P00AtanDown ^ 2)) * q11EdgeS000G006082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082P00AtanDown ^ 2)) * q11EdgeS000G006082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082P00AtanDown ^ 2)) * q11EdgeS000G006082P00AtanH6)) = q11EdgeS000G006082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P00AtanDown ^ 2) 5 0 q11EdgeS000G006082P00AtanH6 q11EdgeS000G006082P00AtanH5 q11EdgeS000G006082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3966b92b2cbdbb82 : q11EdgeS000G006082P00AtanH4 = N3.frac (13297879035122024256163775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G006082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P00AtanH4_exact : hsum (-q11EdgeS000G006082P00AtanDown ^ 2) 4 2 = q11EdgeS000G006082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G006082P00AtanDown = N3.frac (5821231627) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5821231627 : Int) * (5821231627 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (33886737655185067129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanDown) = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P00AtanDown ^ 2) = (q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanDown) := pow_two q11EdgeS000G006082P00AtanDown
  have hBridge8 : (q11EdgeS000G006082P00AtanDown ^ 2) = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P00AtanDown ^ 2)) = N3.frac (-33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P00AtanH4 = N3.frac (13297879035122024256163775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3966b92b2cbdbb82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-33886737655185067129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-33886737655185067129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P00AtanDown ^ 2)) * q11EdgeS000G006082P00AtanH5) = N3.frac (-33886737655185067129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-33886737655185067129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297879035122024256163775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082P00AtanDown ^ 2)) * q11EdgeS000G006082P00AtanH5)) = N3.frac (13297879035122024256163775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297879035122024256163775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297879035122024256163775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082P00AtanDown ^ 2)) * q11EdgeS000G006082P00AtanH5)) = q11EdgeS000G006082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P00AtanDown ^ 2) 4 1 q11EdgeS000G006082P00AtanH5 q11EdgeS000G006082P00AtanH4 q11EdgeS000G006082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5eb005760d39173a : q11EdgeS000G006082P00AtanH3 = N3.frac (144685507743591753943194566525128686516429570390799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G006082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P00AtanH3_exact : hsum (-q11EdgeS000G006082P00AtanDown ^ 2) 3 3 = q11EdgeS000G006082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G006082P00AtanDown = N3.frac (5821231627) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5821231627 : Int) * (5821231627 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (33886737655185067129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanDown) = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P00AtanDown ^ 2) = (q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanDown) := pow_two q11EdgeS000G006082P00AtanDown
  have hBridge8 : (q11EdgeS000G006082P00AtanDown ^ 2) = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P00AtanDown ^ 2)) = N3.frac (-33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P00AtanH3 = N3.frac (144685507743591753943194566525128686516429570390799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5eb005760d39173a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P00AtanH4 = N3.frac (13297879035122024256163775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3966b92b2cbdbb82
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-33886737655185067129 : Int) * (13297879035122024256163775 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-450621738233565567175987683333204215393051975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P00AtanDown ^ 2)) * q11EdgeS000G006082P00AtanH4) = N3.frac (-450621738233565567175987683333204215393051975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-450621738233565567175987683333204215393051975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144685507743591753943194566525128686516429570390799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082P00AtanDown ^ 2)) * q11EdgeS000G006082P00AtanH4)) = N3.frac (144685507743591753943194566525128686516429570390799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144685507743591753943194566525128686516429570390799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144685507743591753943194566525128686516429570390799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082P00AtanDown ^ 2)) * q11EdgeS000G006082P00AtanH4)) = q11EdgeS000G006082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P00AtanDown ^ 2) 3 2 q11EdgeS000G006082P00AtanH4 q11EdgeS000G006082P00AtanH3 q11EdgeS000G006082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8f068a60241a635e : q11EdgeS000G006082P00AtanH2 = N3.frac (1224400501292203268694701066215629987357383279585946505487419301127890774413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G006082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P00AtanH2_exact : hsum (-q11EdgeS000G006082P00AtanDown ^ 2) 2 4 = q11EdgeS000G006082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G006082P00AtanDown = N3.frac (5821231627) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5821231627 : Int) * (5821231627 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (33886737655185067129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanDown) = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P00AtanDown ^ 2) = (q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanDown) := pow_two q11EdgeS000G006082P00AtanDown
  have hBridge8 : (q11EdgeS000G006082P00AtanDown ^ 2) = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P00AtanDown ^ 2)) = N3.frac (-33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P00AtanH2 = N3.frac (1224400501292203268694701066215629987357383279585946505487419301127890774413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8f068a60241a635e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P00AtanH3 = N3.frac (144685507743591753943194566525128686516429570390799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5eb005760d39173a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-33886737655185067129 : Int) * (144685507743591753943194566525128686516429570390799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-4902919843414341304820359842508822212612189771486498170759273578946071 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P00AtanDown ^ 2)) * q11EdgeS000G006082P00AtanH3) = N3.frac (-4902919843414341304820359842508822212612189771486498170759273578946071) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-4902919843414341304820359842508822212612189771486498170759273578946071 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224400501292203268694701066215629987357383279585946505487419301127890774413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082P00AtanDown ^ 2)) * q11EdgeS000G006082P00AtanH3)) = N3.frac (1224400501292203268694701066215629987357383279585946505487419301127890774413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224400501292203268694701066215629987357383279585946505487419301127890774413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224400501292203268694701066215629987357383279585946505487419301127890774413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082P00AtanDown ^ 2)) * q11EdgeS000G006082P00AtanH3)) = q11EdgeS000G006082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P00AtanDown ^ 2) 2 3 q11EdgeS000G006082P00AtanH3 q11EdgeS000G006082P00AtanH2 q11EdgeS000G006082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b19cdd4b19c46115 : q11EdgeS000G006082P00AtanH1 = N3.frac (2467023535550078979189301359507664172785177754942474650265356235263474960856928128233692249211175003) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G006082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P00AtanH1_exact : hsum (-q11EdgeS000G006082P00AtanDown ^ 2) 1 5 = q11EdgeS000G006082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G006082P00AtanDown = N3.frac (5821231627) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5821231627 : Int) * (5821231627 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (33886737655185067129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanDown) = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P00AtanDown ^ 2) = (q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanDown) := pow_two q11EdgeS000G006082P00AtanDown
  have hBridge8 : (q11EdgeS000G006082P00AtanDown ^ 2) = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P00AtanDown ^ 2)) = N3.frac (-33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P00AtanH1 = N3.frac (2467023535550078979189301359507664172785177754942474650265356235263474960856928128233692249211175003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b19cdd4b19c46115
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P00AtanH2 = N3.frac (1224400501292203268694701066215629987357383279585946505487419301127890774413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8f068a60241a635e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-33886737655185067129 : Int) * (1224400501292203268694701066215629987357383279585946505487419301127890774413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-41490938572165976948711118168519580945968379459299023476821771188822419711707042828961200570277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P00AtanDown ^ 2)) * q11EdgeS000G006082P00AtanH2) = N3.frac (-41490938572165976948711118168519580945968379459299023476821771188822419711707042828961200570277) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-41490938572165976948711118168519580945968379459299023476821771188822419711707042828961200570277 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467023535550078979189301359507664172785177754942474650265356235263474960856928128233692249211175003 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082P00AtanDown ^ 2)) * q11EdgeS000G006082P00AtanH2)) = N3.frac (2467023535550078979189301359507664172785177754942474650265356235263474960856928128233692249211175003) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467023535550078979189301359507664172785177754942474650265356235263474960856928128233692249211175003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467023535550078979189301359507664172785177754942474650265356235263474960856928128233692249211175003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082P00AtanDown ^ 2)) * q11EdgeS000G006082P00AtanH2)) = q11EdgeS000G006082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P00AtanDown ^ 2) 1 4 q11EdgeS000G006082P00AtanH2 q11EdgeS000G006082P00AtanH1 q11EdgeS000G006082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5b22e7256cb28313 : q11EdgeS000G006082P00AtanH0 = N3.frac (8947412228191799910500314713248131371681895438363743240927363778541120838563985896814380934608828108404117904982932542771453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G006082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P00AtanH0_exact : hsum (-q11EdgeS000G006082P00AtanDown ^ 2) 0 6 = q11EdgeS000G006082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G006082P00AtanDown = N3.frac (5821231627) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5821231627 : Int) * (5821231627 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (33886737655185067129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanDown) = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P00AtanDown ^ 2) = (q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanDown) := pow_two q11EdgeS000G006082P00AtanDown
  have hBridge8 : (q11EdgeS000G006082P00AtanDown ^ 2) = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P00AtanDown ^ 2)) = N3.frac (-33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P00AtanH0 = N3.frac (8947412228191799910500314713248131371681895438363743240927363778541120838563985896814380934608828108404117904982932542771453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5b22e7256cb28313
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P00AtanH1 = N3.frac (2467023535550078979189301359507664172785177754942474650265356235263474960856928128233692249211175003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b19cdd4b19c46115
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-33886737655185067129 : Int) * (2467023535550078979189301359507664172785177754942474650265356235263474960856928128233692249211175003 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-83599379338352657445217742304772870535133789516231030870891872223171724368842577340214506849477521286585902637521776387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P00AtanDown ^ 2)) * q11EdgeS000G006082P00AtanH1) = N3.frac (-83599379338352657445217742304772870535133789516231030870891872223171724368842577340214506849477521286585902637521776387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-83599379338352657445217742304772870535133789516231030870891872223171724368842577340214506849477521286585902637521776387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947412228191799910500314713248131371681895438363743240927363778541120838563985896814380934608828108404117904982932542771453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082P00AtanDown ^ 2)) * q11EdgeS000G006082P00AtanH1)) = N3.frac (8947412228191799910500314713248131371681895438363743240927363778541120838563985896814380934608828108404117904982932542771453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947412228191799910500314713248131371681895438363743240927363778541120838563985896814380934608828108404117904982932542771453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947412228191799910500314713248131371681895438363743240927363778541120838563985896814380934608828108404117904982932542771453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082P00AtanDown ^ 2)) * q11EdgeS000G006082P00AtanH1)) = q11EdgeS000G006082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P00AtanDown ^ 2) 0 5 q11EdgeS000G006082P00AtanH1 q11EdgeS000G006082P00AtanH0 q11EdgeS000G006082P00AtanH1_exact hBridge33
theorem q11EdgeS000G006082P00AtanP0_exact : (q11EdgeS000G006082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G006082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G006082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ec7ee24c3d598c37 : q11EdgeS000G006082P00AtanP1 = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G006082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P00AtanP1_exact : (q11EdgeS000G006082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G006082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G006082P00AtanP1 = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ec7ee24c3d598c37
  have hBridge2 : q11EdgeS000G006082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082P00AtanDown = N3.frac (5821231627) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5821231627 : Int) * (5821231627 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (33886737655185067129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanDown) = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P00AtanDown ^ 2) = (q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanDown) := pow_two q11EdgeS000G006082P00AtanDown
  have hBridge10 : (q11EdgeS000G006082P00AtanDown ^ 2) = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (33886737655185067129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (33886737655185067129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P00AtanP0 * (q11EdgeS000G006082P00AtanDown ^ 2)) = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33886737655185067129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (33886737655185067129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P00AtanP0 * (q11EdgeS000G006082P00AtanDown ^ 2)) = q11EdgeS000G006082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P00AtanDown ^ 2) 0 q11EdgeS000G006082P00AtanP0 q11EdgeS000G006082P00AtanP1 q11EdgeS000G006082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7a368adc74bee90f : q11EdgeS000G006082P00AtanP2 = N3.frac (1148310988911337541523008334832236302641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G006082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P00AtanP2_exact : (q11EdgeS000G006082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G006082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G006082P00AtanP2 = N3.frac (1148310988911337541523008334832236302641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7a368adc74bee90f
  have hBridge2 : q11EdgeS000G006082P00AtanP1 = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ec7ee24c3d598c37
  have hBridge3 : q11EdgeS000G006082P00AtanDown = N3.frac (5821231627) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5821231627 : Int) * (5821231627 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (33886737655185067129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanDown) = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P00AtanDown ^ 2) = (q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanDown) := pow_two q11EdgeS000G006082P00AtanDown
  have hBridge10 : (q11EdgeS000G006082P00AtanDown ^ 2) = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33886737655185067129 : Int) * (33886737655185067129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1148310988911337541523008334832236302641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P00AtanP1 * (q11EdgeS000G006082P00AtanDown ^ 2)) = N3.frac (1148310988911337541523008334832236302641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1148310988911337541523008334832236302641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1148310988911337541523008334832236302641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P00AtanP1 * (q11EdgeS000G006082P00AtanDown ^ 2)) = q11EdgeS000G006082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P00AtanDown ^ 2) 1 q11EdgeS000G006082P00AtanP1 q11EdgeS000G006082P00AtanP2 q11EdgeS000G006082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c54e686259b24297 : q11EdgeS000G006082P00AtanP3 = N3.frac (38912513227804623942659824663197971464533223316034344987689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G006082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P00AtanP3_exact : (q11EdgeS000G006082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G006082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G006082P00AtanP3 = N3.frac (38912513227804623942659824663197971464533223316034344987689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c54e686259b24297
  have hBridge2 : q11EdgeS000G006082P00AtanP2 = N3.frac (1148310988911337541523008334832236302641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7a368adc74bee90f
  have hBridge3 : q11EdgeS000G006082P00AtanDown = N3.frac (5821231627) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5821231627 : Int) * (5821231627 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (33886737655185067129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanDown) = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P00AtanDown ^ 2) = (q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanDown) := pow_two q11EdgeS000G006082P00AtanDown
  have hBridge10 : (q11EdgeS000G006082P00AtanDown ^ 2) = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1148310988911337541523008334832236302641 : Int) * (33886737655185067129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (38912513227804623942659824663197971464533223316034344987689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P00AtanP2 * (q11EdgeS000G006082P00AtanDown ^ 2)) = N3.frac (38912513227804623942659824663197971464533223316034344987689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38912513227804623942659824663197971464533223316034344987689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (38912513227804623942659824663197971464533223316034344987689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P00AtanP2 * (q11EdgeS000G006082P00AtanDown ^ 2)) = q11EdgeS000G006082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P00AtanDown ^ 2) 2 q11EdgeS000G006082P00AtanP2 q11EdgeS000G006082P00AtanP3 q11EdgeS000G006082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2ef90a43fe059e00 : q11EdgeS000G006082P00AtanP4 = N3.frac (1318618127254533970246089565996081106720874916079550092531795683621562143574881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G006082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P00AtanP4_exact : (q11EdgeS000G006082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G006082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G006082P00AtanP4 = N3.frac (1318618127254533970246089565996081106720874916079550092531795683621562143574881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2ef90a43fe059e00
  have hBridge2 : q11EdgeS000G006082P00AtanP3 = N3.frac (38912513227804623942659824663197971464533223316034344987689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c54e686259b24297
  have hBridge3 : q11EdgeS000G006082P00AtanDown = N3.frac (5821231627) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5821231627 : Int) * (5821231627 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (33886737655185067129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanDown) = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P00AtanDown ^ 2) = (q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanDown) := pow_two q11EdgeS000G006082P00AtanDown
  have hBridge10 : (q11EdgeS000G006082P00AtanDown ^ 2) = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38912513227804623942659824663197971464533223316034344987689 : Int) * (33886737655185067129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1318618127254533970246089565996081106720874916079550092531795683621562143574881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P00AtanP3 * (q11EdgeS000G006082P00AtanDown ^ 2)) = N3.frac (1318618127254533970246089565996081106720874916079550092531795683621562143574881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1318618127254533970246089565996081106720874916079550092531795683621562143574881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1318618127254533970246089565996081106720874916079550092531795683621562143574881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P00AtanP3 * (q11EdgeS000G006082P00AtanDown ^ 2)) = q11EdgeS000G006082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P00AtanDown ^ 2) 3 q11EdgeS000G006082P00AtanP3 q11EdgeS000G006082P00AtanP4 q11EdgeS000G006082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c4b4de34132d1732 : q11EdgeS000G006082P00AtanP5 = N3.frac (44683666545645830930073166166648424441008096348929830021142893348181800428983871123250544023186649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G006082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P00AtanP5_exact : (q11EdgeS000G006082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G006082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G006082P00AtanP5 = N3.frac (44683666545645830930073166166648424441008096348929830021142893348181800428983871123250544023186649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c4b4de34132d1732
  have hBridge2 : q11EdgeS000G006082P00AtanP4 = N3.frac (1318618127254533970246089565996081106720874916079550092531795683621562143574881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2ef90a43fe059e00
  have hBridge3 : q11EdgeS000G006082P00AtanDown = N3.frac (5821231627) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5821231627 : Int) * (5821231627 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (33886737655185067129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanDown) = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P00AtanDown ^ 2) = (q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanDown) := pow_two q11EdgeS000G006082P00AtanDown
  have hBridge10 : (q11EdgeS000G006082P00AtanDown ^ 2) = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1318618127254533970246089565996081106720874916079550092531795683621562143574881 : Int) * (33886737655185067129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (44683666545645830930073166166648424441008096348929830021142893348181800428983871123250544023186649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P00AtanP4 * (q11EdgeS000G006082P00AtanDown ^ 2)) = N3.frac (44683666545645830930073166166648424441008096348929830021142893348181800428983871123250544023186649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44683666545645830930073166166648424441008096348929830021142893348181800428983871123250544023186649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (44683666545645830930073166166648424441008096348929830021142893348181800428983871123250544023186649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P00AtanP4 * (q11EdgeS000G006082P00AtanDown ^ 2)) = q11EdgeS000G006082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P00AtanDown ^ 2) 4 q11EdgeS000G006082P00AtanP4 q11EdgeS000G006082P00AtanP5 q11EdgeS000G006082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_40d66ce26b5e72ca : q11EdgeS000G006082P00AtanP6 = N3.frac (1514183685704069833152670053225485210273932944170819288187264156021952166953244102155364369565840195091627357561560721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G006082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P00AtanP6_exact : (q11EdgeS000G006082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G006082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G006082P00AtanP6 = N3.frac (1514183685704069833152670053225485210273932944170819288187264156021952166953244102155364369565840195091627357561560721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_40d66ce26b5e72ca
  have hBridge2 : q11EdgeS000G006082P00AtanP5 = N3.frac (44683666545645830930073166166648424441008096348929830021142893348181800428983871123250544023186649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c4b4de34132d1732
  have hBridge3 : q11EdgeS000G006082P00AtanDown = N3.frac (5821231627) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5821231627 : Int) * (5821231627 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (33886737655185067129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanDown) = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P00AtanDown ^ 2) = (q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanDown) := pow_two q11EdgeS000G006082P00AtanDown
  have hBridge10 : (q11EdgeS000G006082P00AtanDown ^ 2) = N3.frac (33886737655185067129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44683666545645830930073166166648424441008096348929830021142893348181800428983871123250544023186649 : Int) * (33886737655185067129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1514183685704069833152670053225485210273932944170819288187264156021952166953244102155364369565840195091627357561560721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P00AtanP5 * (q11EdgeS000G006082P00AtanDown ^ 2)) = N3.frac (1514183685704069833152670053225485210273932944170819288187264156021952166953244102155364369565840195091627357561560721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1514183685704069833152670053225485210273932944170819288187264156021952166953244102155364369565840195091627357561560721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1514183685704069833152670053225485210273932944170819288187264156021952166953244102155364369565840195091627357561560721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P00AtanP5 * (q11EdgeS000G006082P00AtanDown ^ 2)) = q11EdgeS000G006082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P00AtanDown ^ 2) 5 q11EdgeS000G006082P00AtanP5 q11EdgeS000G006082P00AtanP6 q11EdgeS000G006082P00AtanP5_exact hBridge19
def q11EdgeS000G006082P00AtanSeries : QI := ⟨((818569073401523409024116070109983186862713890521310287298346685962613104821038202294920469693639702310382801150002877870310875977888707301123677888923377233773 : Rat) / (45045 * 2 ^ 520)), ((818569073542142572473099940233651122823681223156034897345680848781542661120173954089175306205173352414485199959083201717945942759506114529176277139708451066003 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G006082P00AtanShifted : QI := ⟨((818569073401523409024116070109983186862713890521310287298346685962613104821038202294920469693639702310382801150002877870310875977888707301123677888923377233773 : Rat) / (45045 * 2 ^ 520)), ((818569073542142572473099940233651122823681223156034897345680848781542661120173954089175306205173352414485199959083201717945942759506114529176277139708451066003 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G006082P00AtanPositive : QI := ⟨((4616661629659267381972508536893696392076658023831535402799448233813269031325218262610779582900016735883912109279940888624669249640265165371071170252280673706741055143938968057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4616661629661949479678770093454691994159661385273553492164970398073300112271464786812969730648046486560520273997482933739568233550791260672770961190169833183661631101445780999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G006082P00AtanValue : QI := ⟨((430321912235 : Rat) / 274877906944), ((860643824471 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_4efb1718400e32d0 : q11EdgeS000G006082P00AtanSeries.lo = N3.frac (818569073401523409024116070109983186862713890521310287298346685962613104821038202294920469693639702310382801150002877870310875977888707301123677888923377233773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5576a0c2866be6e2 : q11EdgeS000G006082P00AtanSeries.hi = N3.frac (818569073542142572473099940233651122823681223156034897345680848781542661120173954089175306205173352414485199959083201717945942759506114529176277139708451066003) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P00AtanSeries_exact : atser q11EdgeS000G006082P00AtanRatio = q11EdgeS000G006082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G006082P00AtanRatio q11EdgeS000G006082P00AtanDown q11EdgeS000G006082P00AtanUp q11EdgeS000G006082P00AtanH0 q11EdgeS000G006082P00AtanP6 q11EdgeS000G006082P00AtanSeries
    q11EdgeS000G006082P00AtanDown_exact q11EdgeS000G006082P00AtanUp_exact q11EdgeS000G006082P00AtanH0_exact q11EdgeS000G006082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P00AtanDown = N3.frac (5821231627) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G006082P00AtanUp = N3.frac (1455307907) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G006082P00AtanH0 = N3.frac (8947412228191799910500314713248131371681895438363743240927363778541120838563985896814380934608828108404117904982932542771453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5b22e7256cb28313
  have hBridge7 : q11EdgeS000G006082P00AtanP6 = N3.frac (1514183685704069833152670053225485210273932944170819288187264156021952166953244102155364369565840195091627357561560721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_40d66ce26b5e72ca
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (5821231627 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5821231627 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G006082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5821231627 : Int) * (8947412228191799910500314713248131371681895438363743240927363778541120838563985896814380934608828108404117904982932542771453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (52084959042556646661060201402213458239485541909110051284193850837377796545477435965717832844970729058048635645523627813188712436344031 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanH0) = N3.frac (52084959042556646661060201402213458239485541909110051284193850837377796545477435965717832844970729058048635645523627813188712436344031) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5821231627 : Int) * (1514183685704069833152670053225485210273932944170819288187264156021952166953244102155364369565840195091627357561560721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (8814413960307959075364936033331967868467363788284398530897329603638450460549408797718025935825585202495231336735794868566123067 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanP6) = N3.frac (8814413960307959075364936033331967868467363788284398530897329603638450460549408797718025935825585202495231336735794868566123067) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8814413960307959075364936033331967868467363788284398530897329603638450460549408797718025935825585202495231336735794868566123067 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (8814413960307959075364936033331967868467363788284398530897329603638450460549408797718025935825585202495231336735794868566123067 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanP6) / (13 : Rat)) = N3.frac (8814413960307959075364936033331967868467363788284398530897329603638450460549408797718025935825585202495231336735794868566123067) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((52084959042556646661060201402213458239485541909110051284193850837377796545477435965717832844970729058048635645523627813188712436344031 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (8814413960307959075364936033331967868467363788284398530897329603638450460549408797718025935825585202495231336735794868566123067 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (818569073401523409024116070109983186862713890521310287298346685962613104821038202294920469693639702310382801150002877870310875977888707301123677888923377233773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanH0) - ((q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanP6) / (13 : Rat))) = N3.frac (818569073401523409024116070109983186862713890521310287298346685962613104821038202294920469693639702310382801150002877870310875977888707301123677888923377233773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((52084959042556646661060201402213458239485541909110051284193850837377796545477435965717832844970729058048635645523627813188712436344031 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (8814413960307959075364936033331967868467363788284398530897329603638450460549408797718025935825585202495231336735794868566123067 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (818569073401523409024116070171067075607648046913589294009337223291091935873849084114038963846854164001990204118188797605582181431180660464702736328086610088083 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanH0) + ((q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanP6) / (13 : Rat))) = N3.frac (818569073401523409024116070171067075607648046913589294009337223291091935873849084114038963846854164001990204118188797605582181431180660464702736328086610088083) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1455307907 : Int) * 1099511627776 - (5821231627 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G006082P00AtanUp - q11EdgeS000G006082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((818569073401523409024116070171067075607648046913589294009337223291091935873849084114038963846854164001990204118188797605582181431180660464702736328086610088083 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (818569073542142572473099940233651122823681223156034897345680848781542661120173954089175306205173352414485199959083201717945942759506114529176277139708451066003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanH0) + ((q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G006082P00AtanUp - q11EdgeS000G006082P00AtanDown)) = N3.frac (818569073542142572473099940233651122823681223156034897345680848781542661120173954089175306205173352414485199959083201717945942759506114529176277139708451066003) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G006082P00AtanSeries.lo = N3.frac (818569073401523409024116070109983186862713890521310287298346685962613104821038202294920469693639702310382801150002877870310875977888707301123677888923377233773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4efb1718400e32d0
  have hBridge52 : q11EdgeS000G006082P00AtanSeries.hi = N3.frac (818569073542142572473099940233651122823681223156034897345680848781542661120173954089175306205173352414485199959083201717945942759506114529176277139708451066003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5576a0c2866be6e2
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (818569073401523409024116070109983186862713890521310287298346685962613104821038202294920469693639702310382801150002877870310875977888707301123677888923377233773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (818569073401523409024116070109983186862713890521310287298346685962613104821038202294920469693639702310382801150002877870310875977888707301123677888923377233773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanH0) - ((q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanP6) / (13 : Rat))) = q11EdgeS000G006082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (818569073542142572473099940233651122823681223156034897345680848781542661120173954089175306205173352414485199959083201717945942759506114529176277139708451066003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (818569073542142572473099940233651122823681223156034897345680848781542661120173954089175306205173352414485199959083201717945942759506114529176277139708451066003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanH0) + ((q11EdgeS000G006082P00AtanDown * q11EdgeS000G006082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G006082P00AtanUp - q11EdgeS000G006082P00AtanDown)) = q11EdgeS000G006082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1a4e076d053fe0b5 : q11EdgeS000G006082P00AtanShifted.lo = N3.frac (818569073401523409024116070109983186862713890521310287298346685962613104821038202294920469693639702310382801150002877870310875977888707301123677888923377233773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_074580728790c322 : q11EdgeS000G006082P00AtanShifted.hi = N3.frac (818569073542142572473099940233651122823681223156034897345680848781542661120173954089175306205173352414485199959083201717945942759506114529176277139708451066003) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P00AtanShifted_exact : atanS q11EdgeS000G006082P00AtanReduced = q11EdgeS000G006082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G006082P00AtanReduced q11EdgeS000G006082P00AtanRatio q11EdgeS000G006082P00AtanIndex q11EdgeS000G006082P00AtanSeries q11EdgeS000G006082P00AtanShifted
    q11EdgeS000G006082P00AtanIndex_exact q11EdgeS000G006082P00AtanRatio_exact q11EdgeS000G006082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P00AtanSeries.lo = N3.frac (818569073401523409024116070109983186862713890521310287298346685962613104821038202294920469693639702310382801150002877870310875977888707301123677888923377233773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4efb1718400e32d0
  have hBridge5 : q11EdgeS000G006082P00AtanSeries.hi = N3.frac (818569073542142572473099940233651122823681223156034897345680848781542661120173954089175306205173352414485199959083201717945942759506114529176277139708451066003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5576a0c2866be6e2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (818569073401523409024116070109983186862713890521310287298346685962613104821038202294920469693639702310382801150002877870310875977888707301123677888923377233773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (818569073401523409024116070109983186862713890521310287298346685962613104821038202294920469693639702310382801150002877870310875977888707301123677888923377233773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G006082P00AtanSeries.lo) = N3.frac (818569073401523409024116070109983186862713890521310287298346685962613104821038202294920469693639702310382801150002877870310875977888707301123677888923377233773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (818569073542142572473099940233651122823681223156034897345680848781542661120173954089175306205173352414485199959083201717945942759506114529176277139708451066003 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (818569073542142572473099940233651122823681223156034897345680848781542661120173954089175306205173352414485199959083201717945942759506114529176277139708451066003 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G006082P00AtanSeries.hi) = N3.frac (818569073542142572473099940233651122823681223156034897345680848781542661120173954089175306205173352414485199959083201717945942759506114529176277139708451066003) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G006082P00AtanShifted.lo = N3.frac (818569073401523409024116070109983186862713890521310287298346685962613104821038202294920469693639702310382801150002877870310875977888707301123677888923377233773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a4e076d053fe0b5
  have hBridge17 : q11EdgeS000G006082P00AtanShifted.hi = N3.frac (818569073542142572473099940233651122823681223156034897345680848781542661120173954089175306205173352414485199959083201717945942759506114529176277139708451066003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_074580728790c322
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (818569073401523409024116070109983186862713890521310287298346685962613104821038202294920469693639702310382801150002877870310875977888707301123677888923377233773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (818569073401523409024116070109983186862713890521310287298346685962613104821038202294920469693639702310382801150002877870310875977888707301123677888923377233773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G006082P00AtanSeries.lo) = q11EdgeS000G006082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (818569073542142572473099940233651122823681223156034897345680848781542661120173954089175306205173352414485199959083201717945942759506114529176277139708451066003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (818569073542142572473099940233651122823681223156034897345680848781542661120173954089175306205173352414485199959083201717945942759506114529176277139708451066003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G006082P00AtanSeries.hi) = q11EdgeS000G006082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G006082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a7a368a3facfe939 : q11EdgeS000G006082P00AtanPositive.lo = N3.frac (4616661629659267381972508536893696392076658023831535402799448233813269031325218262610779582900016735883912109279940888624669249640265165371071170252280673706741055143938968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5bb4f4944e41304d : q11EdgeS000G006082P00AtanPositive.hi = N3.frac (4616661629661949479678770093454691994159661385273553492164970398073300112271464786812969730648046486560520273997482933739568233550791260672770961190169833183661631101445780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P00AtanPositive_exact : atanP q11EdgeS000G006082P00AtanMagnitude = q11EdgeS000G006082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G006082P00AtanMagnitude q11EdgeS000G006082P00AtanReduced q11EdgeS000G006082P00AtanShifted q11EdgeS000G006082P00AtanPositive
    q11EdgeS000G006082P00AtanReduced_exact q11EdgeS000G006082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P00AtanMagnitude = N3.frac (10781950265143280258559) (57083734550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt7 : (1 : Int) * 57083734550000000000 < (10781950265143280258559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10724866530593280258558 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G006082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G006082P00AtanShifted.lo = N3.frac (818569073401523409024116070109983186862713890521310287298346685962613104821038202294920469693639702310382801150002877870310875977888707301123677888923377233773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a4e076d053fe0b5
  have hBridge24 : q11EdgeS000G006082P00AtanShifted.hi = N3.frac (818569073542142572473099940233651122823681223156034897345680848781542661120173954089175306205173352414485199959083201717945942759506114529176277139708451066003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_074580728790c322
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (818569073542142572473099940233651122823681223156034897345680848781542661120173954089175306205173352414485199959083201717945942759506114529176277139708451066003 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4616661629659267381972508536893696392076658023831535402799448233813269031325218262610779582900016735883912109279940888624669249640265165371071170252280673706741055143938968057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082P00AtanShifted.hi) = N3.frac (4616661629659267381972508536893696392076658023831535402799448233813269031325218262610779582900016735883912109279940888624669249640265165371071170252280673706741055143938968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (818569073401523409024116070109983186862713890521310287298346685962613104821038202294920469693639702310382801150002877870310875977888707301123677888923377233773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4616661629661949479678770093454691994159661385273553492164970398073300112271464786812969730648046486560520273997482933739568233550791260672770961190169833183661631101445780999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082P00AtanShifted.lo) = N3.frac (4616661629661949479678770093454691994159661385273553492164970398073300112271464786812969730648046486560520273997482933739568233550791260672770961190169833183661631101445780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G006082P00AtanPositive.lo = N3.frac (4616661629659267381972508536893696392076658023831535402799448233813269031325218262610779582900016735883912109279940888624669249640265165371071170252280673706741055143938968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7a368a3facfe939
  have hBridge46 : q11EdgeS000G006082P00AtanPositive.hi = N3.frac (4616661629661949479678770093454691994159661385273553492164970398073300112271464786812969730648046486560520273997482933739568233550791260672770961190169833183661631101445780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5bb4f4944e41304d
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4616661629659267381972508536893696392076658023831535402799448233813269031325218262610779582900016735883912109279940888624669249640265165371071170252280673706741055143938968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4616661629659267381972508536893696392076658023831535402799448233813269031325218262610779582900016735883912109279940888624669249640265165371071170252280673706741055143938968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082P00AtanShifted.hi) = q11EdgeS000G006082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4616661629661949479678770093454691994159661385273553492164970398073300112271464786812969730648046486560520273997482933739568233550791260672770961190169833183661631101445780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4616661629661949479678770093454691994159661385273553492164970398073300112271464786812969730648046486560520273997482933739568233550791260672770961190169833183661631101445780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082P00AtanShifted.lo) = q11EdgeS000G006082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G006082P00AtanValue_exact : atanI q11EdgeS000G006082P00AtanArgument = q11EdgeS000G006082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G006082P00AtanArgument q11EdgeS000G006082P00AtanMagnitude q11EdgeS000G006082P00AtanPositive q11EdgeS000G006082P00AtanValue
    q11EdgeS000G006082P00AtanMagnitude_exact q11EdgeS000G006082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P00AtanArgument = N3.frac (10781950265143280258559) (57083734550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt7 : (0 : Int) * 57083734550000000000 ≤ (10781950265143280258559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781950265143280258559 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G006082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082P00AtanPositive.lo = N3.frac (4616661629659267381972508536893696392076658023831535402799448233813269031325218262610779582900016735883912109279940888624669249640265165371071170252280673706741055143938968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7a368a3facfe939
  have hBridge10 : q11EdgeS000G006082P00AtanPositive.hi = N3.frac (4616661629661949479678770093454691994159661385273553492164970398073300112271464786812969730648046486560520273997482933739568233550791260672770961190169833183661631101445780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5bb4f4944e41304d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1721287648940 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4616661629659267381972508536893696392076658023831535402799448233813269031325218262610779582900016735883912109279940888624669249640265165371071170252280673706741055143938968057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1442219482467748501657353055294344600308975400447970499041565335145094900421644219915858226912827196430688738585018928860360809814280596290131391543989909440112748749737951232 rfl
  have hInt13 : (4616661629659267381972508536893696392076658023831535402799448233813269031325218262610779582900016735883912109279940888624669249640265165371071170252280673706741055143938968057 : Int) * 1099511627776 < ((1721287648940 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1506778116185885709037529542577639475922997418832226569803931858372712036759327086578479799263579858746545075145499939111843016607907554311612278961278928959887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G006082P00AtanPositive.lo) = N3.frac (1721287648940) 1099511627776 := root129_rdn_cert (1721287648940 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1721287648942 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4616661629661949479678770093454691994159661385273553492164970398073300112271464786812969730648046486560520273997482933739568233550791260672770961190169833183661631101445780999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1442219498680034252954237534882562726069986661890483307949292489187622146172942008127652064049300696370040210857110810159137969089335399485791170972120245945878453218101428223 rfl
  have hInt17 : (4616661629661949479678770093454691994159661385273553492164970398073300112271464786812969730648046486560520273997482933739568233550791260672770961190169833183661631101445780999 : Int) * 1099511627776 ≤ (1721287648942 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1506778099973599957740645062989421350161986157389713760896204704330184791008029298366685962127106358807193602873408057813065857332852751115952499533148592454121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G006082P00AtanPositive.hi) = N3.frac (1721287648942) 1099511627776 := root129_rup_cert (1721287648942 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G006082P00AtanValue.lo = N3.frac (430321912235) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G006082P00AtanValue.hi = N3.frac (860643824471) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1721287648940 : Int) * 274877906944 = (430321912235 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G006082P00AtanPositive.lo) = q11EdgeS000G006082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1721287648942 : Int) * 549755813888 = (860643824471 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G006082P00AtanPositive.hi) = q11EdgeS000G006082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G006082P00 : EV := ⟨⟨((-264697385803 : Rat) / 549755813888), ((-529394771603 : Rat) / 1099511627776)⟩, ⟨((1689783812169 : Rat) / 2199023255552), ((1689783812171 : Rat) / 2199023255552)⟩, ⟨((430321912235 : Rat) / 274877906944), ((860643824471 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G006082P00AtU_exact : edge q11EdgeS000G006082P00U q11EdgeS000G006082Y = q11EdgeS000G006082P00 := by
  refine q11Edge082_exact q11EdgeS000G006082P00U q11EdgeS000G006082Y q11EdgeS000G006082P00LogArgument q11EdgeS000G006082P00AtanArgument q11EdgeS000G006082P00LogValue q11EdgeS000G006082P00AtanValue q11EdgeS000G006082P00
    q11EdgeS000G006082P00LogArgument_exact q11EdgeS000G006082P00AtanArgument_exact q11EdgeS000G006082P00LogValue_exact q11EdgeS000G006082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P00U = N3.frac (10781950265143280258559) (5000124275004297205000) := rfl
  have hBridge5 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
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
  have hInt17 : 0 < (5000124275004297205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000124275004297204999 rfl
  have hInt18 : (0 : Int) * 5000124275004297205000 ≤ (10781950265143280258559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781950265143280258559 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G006082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000024855000859441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000024855000859440 rfl
  have hInt22 : (0 : Int) * 1000024855000859441 ≤ (11416746910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11416746910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G006082P00LogValue.lo = N3.frac (1689783812169) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G006082P00LogValue.hi = N3.frac (1689783812171) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1689783812169 : Int) * (2199023255552 : Int) = (1689783812169 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P00LogValue.lo) = N3.frac (1689783812169) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1689783812171 : Int) * (2199023255552 : Int) = (1689783812171 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P00LogValue.hi) = N3.frac (1689783812171) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G006082P00AtanValue.lo = N3.frac (430321912235) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G006082P00AtanValue.hi = N3.frac (860643824471) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1689783812169 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-509239443383 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P00LogValue.lo) - (1 : Rat)) = N3.frac (-509239443383) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10995389561384533378528874332160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10781950265143280258559 : Int) * (-509239443383 : Int) * (10995389561384533378528874332160000 : Int) = (-5490594351604753305611357481665097 : Int) * 5000124275004297205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P00LogValue.lo) - (1 : Rat))) = N3.frac (-5490594351604753305611357481665097) (10995389561384533378528874332160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147537023707916675493920768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11416746910000000 : Int) * (430321912235 : Int) * (2147537023707916675493920768 : Int) = (38381846576673651905078125 : Int) * 1000024855000859441 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G006082Y * q11EdgeS000G006082P00AtanValue.lo) = N3.frac (38381846576673651905078125) (2147537023707916675493920768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995389561384533378528874332160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147537023707916675493920768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10995389561384533378528874332160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5490594351604753305611357481665097 : Int) * 2147537023707916675493920768 + (38381846576673651905078125 : Int) * 10995389561384533378528874332160000) * (10995389561384533378528874332160000 : Int) = (-5294079297132184207857357481665097 : Int) * 10995389561384533378528874332160000 * 2147537023707916675493920768 := rfl
  have hBridge57 : ((q11EdgeS000G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P00AtanValue.lo)) = N3.frac (-5294079297132184207857357481665097) (10995389561384533378528874332160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1689783812171 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-509239443381 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P00LogValue.hi) - (1 : Rat)) = N3.frac (-509239443381) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10995389561384533378528874332160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10781950265143280258559 : Int) * (-509239443381 : Int) * (10995389561384533378528874332160000 : Int) = (-5490594351583189405081070921147979 : Int) * 5000124275004297205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P00LogValue.hi) - (1 : Rat))) = N3.frac (-5490594351583189405081070921147979) (10995389561384533378528874332160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295074047415833350987841536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11416746910000000 : Int) * (860643824471 : Int) * (4295074047415833350987841536 : Int) = (76763693153436497145390625 : Int) * 1000024855000859441 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G006082Y * q11EdgeS000G006082P00AtanValue.hi) = N3.frac (76763693153436497145390625) (4295074047415833350987841536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10995389561384533378528874332160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295074047415833350987841536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10995389561384533378528874332160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5490594351583189405081070921147979 : Int) * 4295074047415833350987841536 + (76763693153436497145390625 : Int) * 10995389561384533378528874332160000) * (10995389561384533378528874332160000 : Int) = (-5294079297110391972388870921147979 : Int) * 10995389561384533378528874332160000 * 4295074047415833350987841536 := rfl
  have hBridge77 : ((q11EdgeS000G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P00AtanValue.hi)) = N3.frac (-5294079297110391972388870921147979) (10995389561384533378528874332160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995389561384533378528874332160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-529394771606 : Int) * 10995389561384533378528874332160000 ≤ (-5294079297132184207857357481665097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3131738047652717466596103294025728 rfl
  have hInt80 : (-5294079297132184207857357481665097 : Int) * 1099511627776 < ((-529394771606 : Int)+1) * 10995389561384533378528874332160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7863651513731815911932771038134271 rfl
  have hBridge81 : (rdn ((q11EdgeS000G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P00AtanValue.lo))) = N3.frac (-529394771606) 1099511627776 := root129_rdn_cert (-529394771606 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10995389561384533378528874332160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-529394771603 : Int)-1) * 10995389561384533378528874332160000 < (-5294079297110391972388870921147979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5101775217717190814894299121975295 rfl
  have hInt84 : (-5294079297110391972388870921147979 : Int) * 1099511627776 ≤ (-529394771603 : Int) * 10995389561384533378528874332160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5893614343667342563634575210184704 rfl
  have hBridge85 : (rup ((q11EdgeS000G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P00AtanValue.hi))) = N3.frac (-529394771603) 1099511627776 := root129_rup_cert (-529394771603 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G006082P00.g.lo = N3.frac (-264697385803) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-529394771606 : Int) * 549755813888 = (-264697385803 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P00AtanValue.lo))) = q11EdgeS000G006082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G006082P00.g.hi = N3.frac (-529394771603) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-529394771603 : Int) * 1099511627776 = (-529394771603 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P00AtanValue.hi))) = q11EdgeS000G006082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G006082P00.l.lo = N3.frac (1689783812169) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1689783812169 : Int) * 2199023255552 = (1689783812169 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P00LogValue.lo) = q11EdgeS000G006082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G006082P00.l.hi = N3.frac (1689783812171) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1689783812171 : Int) * 2199023255552 = (1689783812171 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P00LogValue.hi) = q11EdgeS000G006082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G006082P00.a.lo = N3.frac (430321912235) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (430321912235 : Int) * 274877906944 = (430321912235 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G006082P00AtanValue.lo = q11EdgeS000G006082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G006082P00.a.hi = N3.frac (860643824471) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (860643824471 : Int) * 549755813888 = (860643824471 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G006082P00AtanValue.hi = q11EdgeS000G006082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G006082P00_exact : edge (q11EdgeS000G006082X - pinnedEdge 0) q11EdgeS000G006082Y = q11EdgeS000G006082P00 := by
  rw [q11EdgeS000G006082P00U_exact]
  exact q11EdgeS000G006082P00AtU_exact

end Li2Lean.P0.Q11Data
end
