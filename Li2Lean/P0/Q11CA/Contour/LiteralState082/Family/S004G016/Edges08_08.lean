/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G016.Coordinates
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
def q11EdgeS004G016082P08U : Rat := ((9285461459682257 : Rat) / 10781442732152500)
def q11EdgeS004G016082P08LogArgument : Rat := ((148469254787463249340318314676549 : Rat) / 116239507386683963857283256250000)
def q11EdgeS004G016082P08AtanArgument : Rat := ((9285461459682257 : Rat) / 7889832714843750)
theorem q11EdgeS004G016082P08U_exact : q11EdgeS004G016082X - pinnedEdge 8 = q11EdgeS004G016082P08U := by
  have hBridge1 : q11EdgeS004G016082X = N3.frac (11381132437436441) (5390721366076250) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10781442732152500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11381132437436441 : Int) * 32 - (40 : Int) * 5390721366076250) * (10781442732152500 : Int) = (9285461459682257 : Int) * 5390721366076250 * 32 := rfl
  have hBridge7 : (q11EdgeS004G016082X - pinnedEdge 8) = N3.frac (9285461459682257) (10781442732152500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G016082P08U = N3.frac (9285461459682257) (10781442732152500) := rfl
  have hInt9 : (10781442732152500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10781442732152500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9285461459682257 : Int) * 10781442732152500 = (9285461459682257 : Int) * 10781442732152500 := rfl
  have hBridge12 : (q11EdgeS004G016082X - pinnedEdge 8) = q11EdgeS004G016082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G016082P08LogArgument_exact : q11EdgeS004G016082P08U ^ 2 + q11EdgeS004G016082Y ^ 2 = q11EdgeS004G016082P08LogArgument := by
  have hBridge1 : q11EdgeS004G016082P08U = N3.frac (9285461459682257) (10781442732152500) := rfl
  have hInt2 : (10781442732152500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (10781442732152500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9285461459682257 : Int) * (9285461459682257 : Int) * (116239507386683963857283256250000 : Int) = (86219794519244550838731400614049 : Int) * 10781442732152500 * 10781442732152500 := rfl
  have hBridge6 : (q11EdgeS004G016082P08U * q11EdgeS004G016082P08U) = N3.frac (86219794519244550838731400614049) (116239507386683963857283256250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P08U ^ 2) = (q11EdgeS004G016082P08U * q11EdgeS004G016082P08U) := pow_two q11EdgeS004G016082P08U
  have hBridge8 : (q11EdgeS004G016082P08U ^ 2) = N3.frac (86219794519244550838731400614049) (116239507386683963857283256250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
  have hInt10 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74393284727477736868661284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6311866171875 : Int) * (6311866171875 : Int) * (74393284727477736868661284 : Int) = (39839654571659967041015625 : Int) * 8625154185722 * 8625154185722 := rfl
  have hBridge14 : (q11EdgeS004G016082Y * q11EdgeS004G016082Y) = N3.frac (39839654571659967041015625) (74393284727477736868661284) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G016082Y ^ 2) = (q11EdgeS004G016082Y * q11EdgeS004G016082Y) := pow_two q11EdgeS004G016082Y
  have hBridge16 : (q11EdgeS004G016082Y ^ 2) = N3.frac (39839654571659967041015625) (74393284727477736868661284) := hBridge15.trans hBridge14
  have hInt17 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74393284727477736868661284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((86219794519244550838731400614049 : Int) * 74393284727477736868661284 + (39839654571659967041015625 : Int) * 116239507386683963857283256250000) * (116239507386683963857283256250000 : Int) = (148469254787463249340318314676549 : Int) * 116239507386683963857283256250000 * 74393284727477736868661284 := rfl
  have hBridge21 : ((q11EdgeS004G016082P08U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = N3.frac (148469254787463249340318314676549) (116239507386683963857283256250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G016082P08LogArgument = N3.frac (148469254787463249340318314676549) (116239507386683963857283256250000) := rfl
  have hInt23 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148469254787463249340318314676549 : Int) * 116239507386683963857283256250000 = (148469254787463249340318314676549 : Int) * 116239507386683963857283256250000 := rfl
  have hBridge26 : ((q11EdgeS004G016082P08U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = q11EdgeS004G016082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G016082P08AtanArgument_exact : q11EdgeS004G016082P08U / q11EdgeS004G016082Y = q11EdgeS004G016082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G016082P08U = N3.frac (9285461459682257) (10781442732152500) := rfl
  have hBridge2 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
  have hInt3 : (10781442732152500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7889832714843750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6311866171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9285461459682257 : Int) * 8625154185722 * (7889832714843750 : Int) = (9285461459682257 : Int) * 10781442732152500 * (6311866171875 : Int) := rfl
  have hBridge8 : (q11EdgeS004G016082P08U / q11EdgeS004G016082Y) = N3.frac (9285461459682257) (7889832714843750) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G016082P08AtanArgument = N3.frac (9285461459682257) (7889832714843750) := rfl
  have hInt10 : (7889832714843750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7889832714843750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9285461459682257 : Int) * 7889832714843750 = (9285461459682257 : Int) * 7889832714843750 := rfl
  have hBridge13 : (q11EdgeS004G016082P08U / q11EdgeS004G016082Y) = q11EdgeS004G016082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G016082P08LogK : Int := 0
def q11EdgeS004G016082P08LogDown : Rat := ((702186699153 : Rat) / 549755813888)
def q11EdgeS004G016082P08LogUp : Rat := ((1404373398307 : Rat) / 1099511627776)
def q11EdgeS004G016082P08LogY : Rat := ((152430885265 : Rat) / 1251942513041)
theorem q11EdgeS004G016082P08LogK_exact : logRed q11EdgeS004G016082P08LogArgument = q11EdgeS004G016082P08LogK := by
  have hBridge1 : q11EdgeS004G016082P08LogArgument = N3.frac (148469254787463249340318314676549) (116239507386683963857283256250000) := rfl
  have hInt2 : (116239507386683963857283256250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (40246543772301072972358766545949 : Int) * 148469254787463249340318314676549 + (-51405709607550182962452603787141 : Int) * 116239507386683963857283256250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G016082P08LogArgument.num = (148469254787463249340318314676549 : Int) ∧ q11EdgeS004G016082P08LogArgument.den = (116239507386683963857283256250000 : Nat) := N3.canonical hInt2 (40246543772301072972358766545949) (-51405709607550182962452603787141) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 106 ≤ 148469254787463249340318314676549 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (148469254787463249340318314676549 : Nat) < 2 ^ (106 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 148469254787463249340318314676549 = 106 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 106 ≤ 116239507386683963857283256250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (116239507386683963857283256250000 : Nat) < 2 ^ (106 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 116239507386683963857283256250000 = 106 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148469254787463249340318314676549 : Int) * 1 * (116239507386683963857283256250000 : Int) = (148469254787463249340318314676549 : Int) * 116239507386683963857283256250000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G016082P08LogArgument / pow2z (0 : Int)) = N3.frac (148469254787463249340318314676549) (116239507386683963857283256250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (116239507386683963857283256250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116239507386683963857283256249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (148469254787463249340318314676549 : Int) * 3 ≤ (4 : Int) * 116239507386683963857283256250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19550265184346107408178080970353 rfl
  have hBridge42 : (q11EdgeS004G016082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (116239507386683963857283256250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116239507386683963857283256249999 rfl
  have hInt45 : (2 : Int) * 116239507386683963857283256250000 ≤ (148469254787463249340318314676549 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212928749589021820306388431529647 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G016082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (106 : Int) - 106 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G016082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G016082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 148469254787463249340318314676549 : Int) - (Nat.log2 116239507386683963857283256250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G016082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G016082P08LogDown_exact : rdn (q11EdgeS004G016082P08LogArgument / pow2z q11EdgeS004G016082P08LogK) = q11EdgeS004G016082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G016082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G016082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P08LogArgument = N3.frac (148469254787463249340318314676549) (116239507386683963857283256250000) := rfl
  have hInt10 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148469254787463249340318314676549 : Int) * 1 * (116239507386683963857283256250000 : Int) = (148469254787463249340318314676549 : Int) * 116239507386683963857283256250000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P08LogArgument / pow2z q11EdgeS004G016082P08LogK) = N3.frac (148469254787463249340318314676549) (116239507386683963857283256250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (116239507386683963857283256250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1404373398306 : Int) * 116239507386683963857283256250000 ≤ (148469254787463249340318314676549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 650665264181787351468011725024 rfl
  have hInt18 : (148469254787463249340318314676549 : Int) * 1099511627776 < ((1404373398306 : Int)+1) * 116239507386683963857283256250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115588842122502176505815244524975 rfl
  have hBridge19 : (rdn (q11EdgeS004G016082P08LogArgument / pow2z q11EdgeS004G016082P08LogK)) = N3.frac (1404373398306) 1099511627776 := root129_rdn_cert (1404373398306 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082P08LogDown = N3.frac (702186699153) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1404373398306 : Int) * 549755813888 = (702186699153 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G016082P08LogArgument / pow2z q11EdgeS004G016082P08LogK)) = q11EdgeS004G016082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082P08LogUp_exact : rup (q11EdgeS004G016082P08LogArgument / pow2z q11EdgeS004G016082P08LogK) = q11EdgeS004G016082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G016082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G016082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P08LogArgument = N3.frac (148469254787463249340318314676549) (116239507386683963857283256250000) := rfl
  have hInt10 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148469254787463249340318314676549 : Int) * 1 * (116239507386683963857283256250000 : Int) = (148469254787463249340318314676549 : Int) * 116239507386683963857283256250000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P08LogArgument / pow2z q11EdgeS004G016082P08LogK) = N3.frac (148469254787463249340318314676549) (116239507386683963857283256250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (116239507386683963857283256250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1404373398307 : Int)-1) * 116239507386683963857283256250000 < (148469254787463249340318314676549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 650665264181787351468011725023 rfl
  have hInt18 : (148469254787463249340318314676549 : Int) * 1099511627776 ≤ (1404373398307 : Int) * 116239507386683963857283256250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115588842122502176505815244524976 rfl
  have hBridge19 : (rup (q11EdgeS004G016082P08LogArgument / pow2z q11EdgeS004G016082P08LogK)) = N3.frac (1404373398307) 1099511627776 := root129_rup_cert (1404373398307 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082P08LogUp = N3.frac (1404373398307) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1404373398307 : Int) * 1099511627776 = (1404373398307 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G016082P08LogArgument / pow2z q11EdgeS004G016082P08LogK)) = q11EdgeS004G016082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082P08LogY_exact : logCoordinate q11EdgeS004G016082P08LogDown = q11EdgeS004G016082P08LogY := by
  have hBridge1 : q11EdgeS004G016082P08LogDown = N3.frac (702186699153) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((702186699153 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (152430885265 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G016082P08LogDown - (1 : Rat)) = N3.frac (152430885265) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((702186699153 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1251942513041 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G016082P08LogDown + (1 : Rat)) = N3.frac (1251942513041) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (152430885265 : Int) * 549755813888 * (1251942513041 : Int) = (152430885265 : Int) * 549755813888 * (1251942513041 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G016082P08LogDown - (1 : Rat)) / (q11EdgeS004G016082P08LogDown + (1 : Rat))) = N3.frac (152430885265) (1251942513041) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G016082P08LogDown = ((q11EdgeS004G016082P08LogDown - (1 : Rat)) / (q11EdgeS004G016082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G016082P08LogDown = N3.frac (152430885265) (1251942513041) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G016082P08LogY = N3.frac (152430885265) (1251942513041) := rfl
  have hInt23 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (152430885265 : Int) * 1251942513041 = (152430885265 : Int) * 1251942513041 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G016082P08LogDown = q11EdgeS004G016082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G016082P08LogH0 : Rat := ((6587749432222817965306648797554785283338944954331229188538901455693864657710822602599270006249894593182260956956980670703868 : Rat) / 6555066587437721272795227628070581310801490481700036372387568649669264009193279300614104345455818521553966204404986472103893)
def q11EdgeS004G016082P08LogH1 : Rat := ((1406610670709092884822664256355052026355234653742002086770853610745421548069440556108626190604067911 : Rat) / 4182234045402685393280427312863399678870165405859940624873834904443553404935092857261354528671212853)
def q11EdgeS004G016082P08LogH2 : Rat := ((2696914417921888396382685395627397580118832471441338542137508051675628161888 : Rat) / 13341650597452066959014252216683344608266152635940118016966951033966905465065)
def q11EdgeS004G016082P08LogH3 : Rat := ((246043326110830013416782861730080634985727284261039 : Rat) / 1702435958696849476747758206881903622132367467408373)
def q11EdgeS004G016082P08LogH4 : Rat := ((17450077188597603352826516 : Rat) / 155168645539982031051700419)
def q11EdgeS004G016082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082P08LogP1 : Rat := ((23235174782671594120225 : Rat) / 1567360055959414455067681)
def q11EdgeS004G016082P08LogP2 : Rat := ((539873347181297961056433830994220791754050625 : Rat) / 2456617545017098812045827138357725284462290717761)
def q11EdgeS004G016082P08LogP3 : Rat := ((12544051582263400932399619216497850918606280678048803314076986390625 : Rat) / 3850404212828879353250866440601253855199466850199168258864920933323782241)
def q11EdgeS004G016082P08LogP4 : Rat := ((291463230996738283112494127128984830987025065390698008883653222321338799251681095062890625 : Rat) / 6034969762485837508341164953626839363449012129668023989716933484045531608852947845975980560853121)
def q11EdgeS004G016082P08LogP5 : Rat := ((6772199114931399072228590408882002874224926841231948770572160248488687089079706914239011607415245370342275390625 : Rat) / 9458970544643176439819953287259136090622641387734540219895481456954204919470821501607654178146924273526646759603155082401)
def q11EdgeS004G016082P08LogP6 : Rat := ((157353230098484932489604817029003923402587519683338504957416320406681876196435270873133121191189191957174692665496723966841465087890625 : Rat) / 14825612602170382050680985053326605948095424944315422971878302492133087670672127912915490083603236854641172013340173638724294921053936645586982081)
theorem q11EdgeS004G016082P08LogH6_exact : hsum (q11EdgeS004G016082P08LogY ^ 2) 6 0 = q11EdgeS004G016082P08LogH6 := by
  have hBridge1 : q11EdgeS004G016082P08LogY = N3.frac (152430885265) (1251942513041) := rfl
  have hInt2 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152430885265 : Int) * (152430885265 : Int) * (1567360055959414455067681 : Int) = (23235174782671594120225 : Int) * 1251942513041 * 1251942513041 := rfl
  have hBridge6 : (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogY) = N3.frac (23235174782671594120225) (1567360055959414455067681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P08LogY ^ 2) = (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogY) := pow_two q11EdgeS004G016082P08LogY
  have hBridge8 : (q11EdgeS004G016082P08LogY ^ 2) = N3.frac (23235174782671594120225) (1567360055959414455067681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G016082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G016082P08LogH5_exact : hsum (q11EdgeS004G016082P08LogY ^ 2) 5 1 = q11EdgeS004G016082P08LogH5 := by
  have hBridge1 : q11EdgeS004G016082P08LogY = N3.frac (152430885265) (1251942513041) := rfl
  have hInt2 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152430885265 : Int) * (152430885265 : Int) * (1567360055959414455067681 : Int) = (23235174782671594120225 : Int) * 1251942513041 * 1251942513041 := rfl
  have hBridge6 : (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogY) = N3.frac (23235174782671594120225) (1567360055959414455067681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P08LogY ^ 2) = (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogY) := pow_two q11EdgeS004G016082P08LogY
  have hBridge8 : (q11EdgeS004G016082P08LogY ^ 2) = N3.frac (23235174782671594120225) (1567360055959414455067681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23235174782671594120225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1567360055959414455067681 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G016082P08LogY ^ 2) * q11EdgeS004G016082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082P08LogY ^ 2) * q11EdgeS004G016082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082P08LogY ^ 2) * q11EdgeS004G016082P08LogH6)) = q11EdgeS004G016082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P08LogY ^ 2) 5 0 q11EdgeS004G016082P08LogH6 q11EdgeS004G016082P08LogH5 q11EdgeS004G016082P08LogH6_exact hBridge32
theorem q11EdgeS004G016082P08LogH4_exact : hsum (q11EdgeS004G016082P08LogY ^ 2) 4 2 = q11EdgeS004G016082P08LogH4 := by
  have hBridge1 : q11EdgeS004G016082P08LogY = N3.frac (152430885265) (1251942513041) := rfl
  have hInt2 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152430885265 : Int) * (152430885265 : Int) * (1567360055959414455067681 : Int) = (23235174782671594120225 : Int) * 1251942513041 * 1251942513041 := rfl
  have hBridge6 : (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogY) = N3.frac (23235174782671594120225) (1567360055959414455067681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P08LogY ^ 2) = (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogY) := pow_two q11EdgeS004G016082P08LogY
  have hBridge8 : (q11EdgeS004G016082P08LogY ^ 2) = N3.frac (23235174782671594120225) (1567360055959414455067681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P08LogH4 = N3.frac (17450077188597603352826516) (155168645539982031051700419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17240960615553559005744491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23235174782671594120225 : Int) * (1 : Int) * (17240960615553559005744491 : Int) = (23235174782671594120225 : Int) * 1567360055959414455067681 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G016082P08LogY ^ 2) * q11EdgeS004G016082P08LogH5) = N3.frac (23235174782671594120225) (17240960615553559005744491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17240960615553559005744491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (155168645539982031051700419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17240960615553559005744491 + (23235174782671594120225 : Int) * 9) * (155168645539982031051700419 : Int) = (17450077188597603352826516 : Int) * 9 * 17240960615553559005744491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082P08LogY ^ 2) * q11EdgeS004G016082P08LogH5)) = N3.frac (17450077188597603352826516) (155168645539982031051700419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (155168645539982031051700419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (155168645539982031051700419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17450077188597603352826516 : Int) * 155168645539982031051700419 = (17450077188597603352826516 : Int) * 155168645539982031051700419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082P08LogY ^ 2) * q11EdgeS004G016082P08LogH5)) = q11EdgeS004G016082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P08LogY ^ 2) 4 1 q11EdgeS004G016082P08LogH5 q11EdgeS004G016082P08LogH4 q11EdgeS004G016082P08LogH5_exact hBridge32
theorem q11EdgeS004G016082P08LogH3_exact : hsum (q11EdgeS004G016082P08LogY ^ 2) 3 3 = q11EdgeS004G016082P08LogH3 := by
  have hBridge1 : q11EdgeS004G016082P08LogY = N3.frac (152430885265) (1251942513041) := rfl
  have hInt2 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152430885265 : Int) * (152430885265 : Int) * (1567360055959414455067681 : Int) = (23235174782671594120225 : Int) * 1251942513041 * 1251942513041 := rfl
  have hBridge6 : (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogY) = N3.frac (23235174782671594120225) (1567360055959414455067681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P08LogY ^ 2) = (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogY) := pow_two q11EdgeS004G016082P08LogY
  have hBridge8 : (q11EdgeS004G016082P08LogY ^ 2) = N3.frac (23235174782671594120225) (1567360055959414455067681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P08LogH3 = N3.frac (246043326110830013416782861730080634985727284261039) (1702435958696849476747758206881903622132367467408373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P08LogH4 = N3.frac (17450077188597603352826516) (155168645539982031051700419) := rfl
  have hInt19 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (155168645539982031051700419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (243205136956692782392536886697414803161766781058339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23235174782671594120225 : Int) * (17450077188597603352826516 : Int) * (243205136956692782392536886697414803161766781058339 : Int) = (405455593448175860606567861809404546280071886100 : Int) * 1567360055959414455067681 * 155168645539982031051700419 := rfl
  have hBridge23 : ((q11EdgeS004G016082P08LogY ^ 2) * q11EdgeS004G016082P08LogH4) = N3.frac (405455593448175860606567861809404546280071886100) (243205136956692782392536886697414803161766781058339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (243205136956692782392536886697414803161766781058339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1702435958696849476747758206881903622132367467408373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 243205136956692782392536886697414803161766781058339 + (405455593448175860606567861809404546280071886100 : Int) * 7) * (1702435958696849476747758206881903622132367467408373 : Int) = (246043326110830013416782861730080634985727284261039 : Int) * 7 * 243205136956692782392536886697414803161766781058339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082P08LogY ^ 2) * q11EdgeS004G016082P08LogH4)) = N3.frac (246043326110830013416782861730080634985727284261039) (1702435958696849476747758206881903622132367467408373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1702435958696849476747758206881903622132367467408373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1702435958696849476747758206881903622132367467408373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (246043326110830013416782861730080634985727284261039 : Int) * 1702435958696849476747758206881903622132367467408373 = (246043326110830013416782861730080634985727284261039 : Int) * 1702435958696849476747758206881903622132367467408373 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082P08LogY ^ 2) * q11EdgeS004G016082P08LogH4)) = q11EdgeS004G016082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P08LogY ^ 2) 3 2 q11EdgeS004G016082P08LogH4 q11EdgeS004G016082P08LogH3 q11EdgeS004G016082P08LogH4_exact hBridge32
theorem q11EdgeS004G016082P08LogH2_exact : hsum (q11EdgeS004G016082P08LogY ^ 2) 2 4 = q11EdgeS004G016082P08LogH2 := by
  have hBridge1 : q11EdgeS004G016082P08LogY = N3.frac (152430885265) (1251942513041) := rfl
  have hInt2 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152430885265 : Int) * (152430885265 : Int) * (1567360055959414455067681 : Int) = (23235174782671594120225 : Int) * 1251942513041 * 1251942513041 := rfl
  have hBridge6 : (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogY) = N3.frac (23235174782671594120225) (1567360055959414455067681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P08LogY ^ 2) = (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogY) := pow_two q11EdgeS004G016082P08LogY
  have hBridge8 : (q11EdgeS004G016082P08LogY ^ 2) = N3.frac (23235174782671594120225) (1567360055959414455067681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P08LogH2 = N3.frac (2696914417921888396382685395627397580118832471441338542137508051675628161888) (13341650597452066959014252216683344608266152635940118016966951033966905465065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P08LogH3 = N3.frac (246043326110830013416782861730080634985727284261039) (1702435958696849476747758206881903622132367467408373) := rfl
  have hInt19 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1702435958696849476747758206881903622132367467408373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2668330119490413391802850443336668921653230527188023603393390206793381093013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23235174782671594120225 : Int) * (246043326110830013416782861730080634985727284261039 : Int) * (2668330119490413391802850443336668921653230527188023603393390206793381093013 : Int) = (5716859686295000915966990458145731693120388850662987748823568976449413775 : Int) * 1567360055959414455067681 * 1702435958696849476747758206881903622132367467408373 := rfl
  have hBridge23 : ((q11EdgeS004G016082P08LogY ^ 2) * q11EdgeS004G016082P08LogH3) = N3.frac (5716859686295000915966990458145731693120388850662987748823568976449413775) (2668330119490413391802850443336668921653230527188023603393390206793381093013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2668330119490413391802850443336668921653230527188023603393390206793381093013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13341650597452066959014252216683344608266152635940118016966951033966905465065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2668330119490413391802850443336668921653230527188023603393390206793381093013 + (5716859686295000915966990458145731693120388850662987748823568976449413775 : Int) * 5) * (13341650597452066959014252216683344608266152635940118016966951033966905465065 : Int) = (2696914417921888396382685395627397580118832471441338542137508051675628161888 : Int) * 5 * 2668330119490413391802850443336668921653230527188023603393390206793381093013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082P08LogY ^ 2) * q11EdgeS004G016082P08LogH3)) = N3.frac (2696914417921888396382685395627397580118832471441338542137508051675628161888) (13341650597452066959014252216683344608266152635940118016966951033966905465065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13341650597452066959014252216683344608266152635940118016966951033966905465065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13341650597452066959014252216683344608266152635940118016966951033966905465065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2696914417921888396382685395627397580118832471441338542137508051675628161888 : Int) * 13341650597452066959014252216683344608266152635940118016966951033966905465065 = (2696914417921888396382685395627397580118832471441338542137508051675628161888 : Int) * 13341650597452066959014252216683344608266152635940118016966951033966905465065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082P08LogY ^ 2) * q11EdgeS004G016082P08LogH3)) = q11EdgeS004G016082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P08LogY ^ 2) 2 3 q11EdgeS004G016082P08LogH3 q11EdgeS004G016082P08LogH2 q11EdgeS004G016082P08LogH3_exact hBridge32
theorem q11EdgeS004G016082P08LogH1_exact : hsum (q11EdgeS004G016082P08LogY ^ 2) 1 5 = q11EdgeS004G016082P08LogH1 := by
  have hBridge1 : q11EdgeS004G016082P08LogY = N3.frac (152430885265) (1251942513041) := rfl
  have hInt2 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152430885265 : Int) * (152430885265 : Int) * (1567360055959414455067681 : Int) = (23235174782671594120225 : Int) * 1251942513041 * 1251942513041 := rfl
  have hBridge6 : (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogY) = N3.frac (23235174782671594120225) (1567360055959414455067681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P08LogY ^ 2) = (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogY) := pow_two q11EdgeS004G016082P08LogY
  have hBridge8 : (q11EdgeS004G016082P08LogY ^ 2) = N3.frac (23235174782671594120225) (1567360055959414455067681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P08LogH1 = N3.frac (1406610670709092884822664256355052026355234653742002086770853610745421548069440556108626190604067911) (4182234045402685393280427312863399678870165405859940624873834904443553404935092857261354528671212853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P08LogH2 = N3.frac (2696914417921888396382685395627397580118832471441338542137508051675628161888) (13341650597452066959014252216683344608266152635940118016966951033966905465065) := rfl
  have hInt19 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13341650597452066959014252216683344608266152635940118016966951033966905465065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4182234045402685393280427312863399678870165405859940624873834904443553404935092857261354528671212853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23235174782671594120225 : Int) * (2696914417921888396382685395627397580118832471441338542137508051675628161888 : Int) * (4182234045402685393280427312863399678870165405859940624873834904443553404935092857261354528671212853 : Int) = (12532655574864420395855152067252133398512851788688545146241975930903746424409603688174681046996960 : Int) * 1567360055959414455067681 * 13341650597452066959014252216683344608266152635940118016966951033966905465065 := rfl
  have hBridge23 : ((q11EdgeS004G016082P08LogY ^ 2) * q11EdgeS004G016082P08LogH2) = N3.frac (12532655574864420395855152067252133398512851788688545146241975930903746424409603688174681046996960) (4182234045402685393280427312863399678870165405859940624873834904443553404935092857261354528671212853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4182234045402685393280427312863399678870165405859940624873834904443553404935092857261354528671212853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4182234045402685393280427312863399678870165405859940624873834904443553404935092857261354528671212853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4182234045402685393280427312863399678870165405859940624873834904443553404935092857261354528671212853 + (12532655574864420395855152067252133398512851788688545146241975930903746424409603688174681046996960 : Int) * 3) * (4182234045402685393280427312863399678870165405859940624873834904443553404935092857261354528671212853 : Int) = (1406610670709092884822664256355052026355234653742002086770853610745421548069440556108626190604067911 : Int) * 3 * 4182234045402685393280427312863399678870165405859940624873834904443553404935092857261354528671212853 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082P08LogY ^ 2) * q11EdgeS004G016082P08LogH2)) = N3.frac (1406610670709092884822664256355052026355234653742002086770853610745421548069440556108626190604067911) (4182234045402685393280427312863399678870165405859940624873834904443553404935092857261354528671212853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4182234045402685393280427312863399678870165405859940624873834904443553404935092857261354528671212853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4182234045402685393280427312863399678870165405859940624873834904443553404935092857261354528671212853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1406610670709092884822664256355052026355234653742002086770853610745421548069440556108626190604067911 : Int) * 4182234045402685393280427312863399678870165405859940624873834904443553404935092857261354528671212853 = (1406610670709092884822664256355052026355234653742002086770853610745421548069440556108626190604067911 : Int) * 4182234045402685393280427312863399678870165405859940624873834904443553404935092857261354528671212853 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082P08LogY ^ 2) * q11EdgeS004G016082P08LogH2)) = q11EdgeS004G016082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P08LogY ^ 2) 1 4 q11EdgeS004G016082P08LogH2 q11EdgeS004G016082P08LogH1 q11EdgeS004G016082P08LogH2_exact hBridge32
theorem q11EdgeS004G016082P08LogH0_exact : hsum (q11EdgeS004G016082P08LogY ^ 2) 0 6 = q11EdgeS004G016082P08LogH0 := by
  have hBridge1 : q11EdgeS004G016082P08LogY = N3.frac (152430885265) (1251942513041) := rfl
  have hInt2 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152430885265 : Int) * (152430885265 : Int) * (1567360055959414455067681 : Int) = (23235174782671594120225 : Int) * 1251942513041 * 1251942513041 := rfl
  have hBridge6 : (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogY) = N3.frac (23235174782671594120225) (1567360055959414455067681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P08LogY ^ 2) = (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogY) := pow_two q11EdgeS004G016082P08LogY
  have hBridge8 : (q11EdgeS004G016082P08LogY ^ 2) = N3.frac (23235174782671594120225) (1567360055959414455067681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P08LogH0 = N3.frac (6587749432222817965306648797554785283338944954331229188538901455693864657710822602599270006249894593182260956956980670703868) (6555066587437721272795227628070581310801490481700036372387568649669264009193279300614104345455818521553966204404986472103893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P08LogH1 = N3.frac (1406610670709092884822664256355052026355234653742002086770853610745421548069440556108626190604067911) (4182234045402685393280427312863399678870165405859940624873834904443553404935092857261354528671212853) := rfl
  have hInt19 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4182234045402685393280427312863399678870165405859940624873834904443553404935092857261354528671212853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6555066587437721272795227628070581310801490481700036372387568649669264009193279300614104345455818521553966204404986472103893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23235174782671594120225 : Int) * (1406610670709092884822664256355052026355234653742002086770853610745421548069440556108626190604067911 : Int) * (6555066587437721272795227628070581310801490481700036372387568649669264009193279300614104345455818521553966204404986472103893 : Int) = (32682844785096692511421169484203972537454472631192816151332806024600648517543301985165660794076071628294752551994198599975 : Int) * 1567360055959414455067681 * 4182234045402685393280427312863399678870165405859940624873834904443553404935092857261354528671212853 := rfl
  have hBridge23 : ((q11EdgeS004G016082P08LogY ^ 2) * q11EdgeS004G016082P08LogH1) = N3.frac (32682844785096692511421169484203972537454472631192816151332806024600648517543301985165660794076071628294752551994198599975) (6555066587437721272795227628070581310801490481700036372387568649669264009193279300614104345455818521553966204404986472103893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6555066587437721272795227628070581310801490481700036372387568649669264009193279300614104345455818521553966204404986472103893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6555066587437721272795227628070581310801490481700036372387568649669264009193279300614104345455818521553966204404986472103893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6555066587437721272795227628070581310801490481700036372387568649669264009193279300614104345455818521553966204404986472103893 + (32682844785096692511421169484203972537454472631192816151332806024600648517543301985165660794076071628294752551994198599975 : Int) * 1) * (6555066587437721272795227628070581310801490481700036372387568649669264009193279300614104345455818521553966204404986472103893 : Int) = (6587749432222817965306648797554785283338944954331229188538901455693864657710822602599270006249894593182260956956980670703868 : Int) * 1 * 6555066587437721272795227628070581310801490481700036372387568649669264009193279300614104345455818521553966204404986472103893 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082P08LogY ^ 2) * q11EdgeS004G016082P08LogH1)) = N3.frac (6587749432222817965306648797554785283338944954331229188538901455693864657710822602599270006249894593182260956956980670703868) (6555066587437721272795227628070581310801490481700036372387568649669264009193279300614104345455818521553966204404986472103893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6555066587437721272795227628070581310801490481700036372387568649669264009193279300614104345455818521553966204404986472103893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6555066587437721272795227628070581310801490481700036372387568649669264009193279300614104345455818521553966204404986472103893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6587749432222817965306648797554785283338944954331229188538901455693864657710822602599270006249894593182260956956980670703868 : Int) * 6555066587437721272795227628070581310801490481700036372387568649669264009193279300614104345455818521553966204404986472103893 = (6587749432222817965306648797554785283338944954331229188538901455693864657710822602599270006249894593182260956956980670703868 : Int) * 6555066587437721272795227628070581310801490481700036372387568649669264009193279300614104345455818521553966204404986472103893 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082P08LogY ^ 2) * q11EdgeS004G016082P08LogH1)) = q11EdgeS004G016082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P08LogY ^ 2) 0 5 q11EdgeS004G016082P08LogH1 q11EdgeS004G016082P08LogH0 q11EdgeS004G016082P08LogH1_exact hBridge32
theorem q11EdgeS004G016082P08LogP0_exact : (q11EdgeS004G016082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G016082P08LogP0 := by
  have hBridge1 : q11EdgeS004G016082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G016082P08LogP1_exact : (q11EdgeS004G016082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G016082P08LogP1 := by
  have hBridge1 : q11EdgeS004G016082P08LogP1 = N3.frac (23235174782671594120225) (1567360055959414455067681) := rfl
  have hBridge2 : q11EdgeS004G016082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082P08LogY = N3.frac (152430885265) (1251942513041) := rfl
  have hInt4 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152430885265 : Int) * (152430885265 : Int) * (1567360055959414455067681 : Int) = (23235174782671594120225 : Int) * 1251942513041 * 1251942513041 := rfl
  have hBridge8 : (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogY) = N3.frac (23235174782671594120225) (1567360055959414455067681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P08LogY ^ 2) = (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogY) := pow_two q11EdgeS004G016082P08LogY
  have hBridge10 : (q11EdgeS004G016082P08LogY ^ 2) = N3.frac (23235174782671594120225) (1567360055959414455067681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23235174782671594120225 : Int) * (1567360055959414455067681 : Int) = (23235174782671594120225 : Int) * 1 * 1567360055959414455067681 := rfl
  have hBridge15 : (q11EdgeS004G016082P08LogP0 * (q11EdgeS004G016082P08LogY ^ 2)) = N3.frac (23235174782671594120225) (1567360055959414455067681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23235174782671594120225 : Int) * 1567360055959414455067681 = (23235174782671594120225 : Int) * 1567360055959414455067681 := rfl
  have hBridge19 : (q11EdgeS004G016082P08LogP0 * (q11EdgeS004G016082P08LogY ^ 2)) = q11EdgeS004G016082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P08LogY ^ 2) 0 q11EdgeS004G016082P08LogP0 q11EdgeS004G016082P08LogP1 q11EdgeS004G016082P08LogP0_exact hBridge19
theorem q11EdgeS004G016082P08LogP2_exact : (q11EdgeS004G016082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G016082P08LogP2 := by
  have hBridge1 : q11EdgeS004G016082P08LogP2 = N3.frac (539873347181297961056433830994220791754050625) (2456617545017098812045827138357725284462290717761) := rfl
  have hBridge2 : q11EdgeS004G016082P08LogP1 = N3.frac (23235174782671594120225) (1567360055959414455067681) := rfl
  have hBridge3 : q11EdgeS004G016082P08LogY = N3.frac (152430885265) (1251942513041) := rfl
  have hInt4 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152430885265 : Int) * (152430885265 : Int) * (1567360055959414455067681 : Int) = (23235174782671594120225 : Int) * 1251942513041 * 1251942513041 := rfl
  have hBridge8 : (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogY) = N3.frac (23235174782671594120225) (1567360055959414455067681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P08LogY ^ 2) = (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogY) := pow_two q11EdgeS004G016082P08LogY
  have hBridge10 : (q11EdgeS004G016082P08LogY ^ 2) = N3.frac (23235174782671594120225) (1567360055959414455067681) := hBridge9.trans hBridge8
  have hInt11 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2456617545017098812045827138357725284462290717761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23235174782671594120225 : Int) * (23235174782671594120225 : Int) * (2456617545017098812045827138357725284462290717761 : Int) = (539873347181297961056433830994220791754050625 : Int) * 1567360055959414455067681 * 1567360055959414455067681 := rfl
  have hBridge15 : (q11EdgeS004G016082P08LogP1 * (q11EdgeS004G016082P08LogY ^ 2)) = N3.frac (539873347181297961056433830994220791754050625) (2456617545017098812045827138357725284462290717761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2456617545017098812045827138357725284462290717761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2456617545017098812045827138357725284462290717761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (539873347181297961056433830994220791754050625 : Int) * 2456617545017098812045827138357725284462290717761 = (539873347181297961056433830994220791754050625 : Int) * 2456617545017098812045827138357725284462290717761 := rfl
  have hBridge19 : (q11EdgeS004G016082P08LogP1 * (q11EdgeS004G016082P08LogY ^ 2)) = q11EdgeS004G016082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P08LogY ^ 2) 1 q11EdgeS004G016082P08LogP1 q11EdgeS004G016082P08LogP2 q11EdgeS004G016082P08LogP1_exact hBridge19
theorem q11EdgeS004G016082P08LogP3_exact : (q11EdgeS004G016082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G016082P08LogP3 := by
  have hBridge1 : q11EdgeS004G016082P08LogP3 = N3.frac (12544051582263400932399619216497850918606280678048803314076986390625) (3850404212828879353250866440601253855199466850199168258864920933323782241) := rfl
  have hBridge2 : q11EdgeS004G016082P08LogP2 = N3.frac (539873347181297961056433830994220791754050625) (2456617545017098812045827138357725284462290717761) := rfl
  have hBridge3 : q11EdgeS004G016082P08LogY = N3.frac (152430885265) (1251942513041) := rfl
  have hInt4 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152430885265 : Int) * (152430885265 : Int) * (1567360055959414455067681 : Int) = (23235174782671594120225 : Int) * 1251942513041 * 1251942513041 := rfl
  have hBridge8 : (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogY) = N3.frac (23235174782671594120225) (1567360055959414455067681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P08LogY ^ 2) = (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogY) := pow_two q11EdgeS004G016082P08LogY
  have hBridge10 : (q11EdgeS004G016082P08LogY ^ 2) = N3.frac (23235174782671594120225) (1567360055959414455067681) := hBridge9.trans hBridge8
  have hInt11 : (2456617545017098812045827138357725284462290717761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3850404212828879353250866440601253855199466850199168258864920933323782241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (539873347181297961056433830994220791754050625 : Int) * (23235174782671594120225 : Int) * (3850404212828879353250866440601253855199466850199168258864920933323782241 : Int) = (12544051582263400932399619216497850918606280678048803314076986390625 : Int) * 2456617545017098812045827138357725284462290717761 * 1567360055959414455067681 := rfl
  have hBridge15 : (q11EdgeS004G016082P08LogP2 * (q11EdgeS004G016082P08LogY ^ 2)) = N3.frac (12544051582263400932399619216497850918606280678048803314076986390625) (3850404212828879353250866440601253855199466850199168258864920933323782241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3850404212828879353250866440601253855199466850199168258864920933323782241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3850404212828879353250866440601253855199466850199168258864920933323782241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12544051582263400932399619216497850918606280678048803314076986390625 : Int) * 3850404212828879353250866440601253855199466850199168258864920933323782241 = (12544051582263400932399619216497850918606280678048803314076986390625 : Int) * 3850404212828879353250866440601253855199466850199168258864920933323782241 := rfl
  have hBridge19 : (q11EdgeS004G016082P08LogP2 * (q11EdgeS004G016082P08LogY ^ 2)) = q11EdgeS004G016082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P08LogY ^ 2) 2 q11EdgeS004G016082P08LogP2 q11EdgeS004G016082P08LogP3 q11EdgeS004G016082P08LogP2_exact hBridge19
theorem q11EdgeS004G016082P08LogP4_exact : (q11EdgeS004G016082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G016082P08LogP4 := by
  have hBridge1 : q11EdgeS004G016082P08LogP4 = N3.frac (291463230996738283112494127128984830987025065390698008883653222321338799251681095062890625) (6034969762485837508341164953626839363449012129668023989716933484045531608852947845975980560853121) := rfl
  have hBridge2 : q11EdgeS004G016082P08LogP3 = N3.frac (12544051582263400932399619216497850918606280678048803314076986390625) (3850404212828879353250866440601253855199466850199168258864920933323782241) := rfl
  have hBridge3 : q11EdgeS004G016082P08LogY = N3.frac (152430885265) (1251942513041) := rfl
  have hInt4 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152430885265 : Int) * (152430885265 : Int) * (1567360055959414455067681 : Int) = (23235174782671594120225 : Int) * 1251942513041 * 1251942513041 := rfl
  have hBridge8 : (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogY) = N3.frac (23235174782671594120225) (1567360055959414455067681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P08LogY ^ 2) = (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogY) := pow_two q11EdgeS004G016082P08LogY
  have hBridge10 : (q11EdgeS004G016082P08LogY ^ 2) = N3.frac (23235174782671594120225) (1567360055959414455067681) := hBridge9.trans hBridge8
  have hInt11 : (3850404212828879353250866440601253855199466850199168258864920933323782241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6034969762485837508341164953626839363449012129668023989716933484045531608852947845975980560853121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12544051582263400932399619216497850918606280678048803314076986390625 : Int) * (23235174782671594120225 : Int) * (6034969762485837508341164953626839363449012129668023989716933484045531608852947845975980560853121 : Int) = (291463230996738283112494127128984830987025065390698008883653222321338799251681095062890625 : Int) * 3850404212828879353250866440601253855199466850199168258864920933323782241 * 1567360055959414455067681 := rfl
  have hBridge15 : (q11EdgeS004G016082P08LogP3 * (q11EdgeS004G016082P08LogY ^ 2)) = N3.frac (291463230996738283112494127128984830987025065390698008883653222321338799251681095062890625) (6034969762485837508341164953626839363449012129668023989716933484045531608852947845975980560853121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6034969762485837508341164953626839363449012129668023989716933484045531608852947845975980560853121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6034969762485837508341164953626839363449012129668023989716933484045531608852947845975980560853121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (291463230996738283112494127128984830987025065390698008883653222321338799251681095062890625 : Int) * 6034969762485837508341164953626839363449012129668023989716933484045531608852947845975980560853121 = (291463230996738283112494127128984830987025065390698008883653222321338799251681095062890625 : Int) * 6034969762485837508341164953626839363449012129668023989716933484045531608852947845975980560853121 := rfl
  have hBridge19 : (q11EdgeS004G016082P08LogP3 * (q11EdgeS004G016082P08LogY ^ 2)) = q11EdgeS004G016082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P08LogY ^ 2) 3 q11EdgeS004G016082P08LogP3 q11EdgeS004G016082P08LogP4 q11EdgeS004G016082P08LogP3_exact hBridge19
theorem q11EdgeS004G016082P08LogP5_exact : (q11EdgeS004G016082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G016082P08LogP5 := by
  have hBridge1 : q11EdgeS004G016082P08LogP5 = N3.frac (6772199114931399072228590408882002874224926841231948770572160248488687089079706914239011607415245370342275390625) (9458970544643176439819953287259136090622641387734540219895481456954204919470821501607654178146924273526646759603155082401) := rfl
  have hBridge2 : q11EdgeS004G016082P08LogP4 = N3.frac (291463230996738283112494127128984830987025065390698008883653222321338799251681095062890625) (6034969762485837508341164953626839363449012129668023989716933484045531608852947845975980560853121) := rfl
  have hBridge3 : q11EdgeS004G016082P08LogY = N3.frac (152430885265) (1251942513041) := rfl
  have hInt4 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152430885265 : Int) * (152430885265 : Int) * (1567360055959414455067681 : Int) = (23235174782671594120225 : Int) * 1251942513041 * 1251942513041 := rfl
  have hBridge8 : (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogY) = N3.frac (23235174782671594120225) (1567360055959414455067681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P08LogY ^ 2) = (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogY) := pow_two q11EdgeS004G016082P08LogY
  have hBridge10 : (q11EdgeS004G016082P08LogY ^ 2) = N3.frac (23235174782671594120225) (1567360055959414455067681) := hBridge9.trans hBridge8
  have hInt11 : (6034969762485837508341164953626839363449012129668023989716933484045531608852947845975980560853121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9458970544643176439819953287259136090622641387734540219895481456954204919470821501607654178146924273526646759603155082401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (291463230996738283112494127128984830987025065390698008883653222321338799251681095062890625 : Int) * (23235174782671594120225 : Int) * (9458970544643176439819953287259136090622641387734540219895481456954204919470821501607654178146924273526646759603155082401 : Int) = (6772199114931399072228590408882002874224926841231948770572160248488687089079706914239011607415245370342275390625 : Int) * 6034969762485837508341164953626839363449012129668023989716933484045531608852947845975980560853121 * 1567360055959414455067681 := rfl
  have hBridge15 : (q11EdgeS004G016082P08LogP4 * (q11EdgeS004G016082P08LogY ^ 2)) = N3.frac (6772199114931399072228590408882002874224926841231948770572160248488687089079706914239011607415245370342275390625) (9458970544643176439819953287259136090622641387734540219895481456954204919470821501607654178146924273526646759603155082401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9458970544643176439819953287259136090622641387734540219895481456954204919470821501607654178146924273526646759603155082401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9458970544643176439819953287259136090622641387734540219895481456954204919470821501607654178146924273526646759603155082401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6772199114931399072228590408882002874224926841231948770572160248488687089079706914239011607415245370342275390625 : Int) * 9458970544643176439819953287259136090622641387734540219895481456954204919470821501607654178146924273526646759603155082401 = (6772199114931399072228590408882002874224926841231948770572160248488687089079706914239011607415245370342275390625 : Int) * 9458970544643176439819953287259136090622641387734540219895481456954204919470821501607654178146924273526646759603155082401 := rfl
  have hBridge19 : (q11EdgeS004G016082P08LogP4 * (q11EdgeS004G016082P08LogY ^ 2)) = q11EdgeS004G016082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P08LogY ^ 2) 4 q11EdgeS004G016082P08LogP4 q11EdgeS004G016082P08LogP5 q11EdgeS004G016082P08LogP4_exact hBridge19
theorem q11EdgeS004G016082P08LogP6_exact : (q11EdgeS004G016082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G016082P08LogP6 := by
  have hBridge1 : q11EdgeS004G016082P08LogP6 = N3.frac (157353230098484932489604817029003923402587519683338504957416320406681876196435270873133121191189191957174692665496723966841465087890625) (14825612602170382050680985053326605948095424944315422971878302492133087670672127912915490083603236854641172013340173638724294921053936645586982081) := rfl
  have hBridge2 : q11EdgeS004G016082P08LogP5 = N3.frac (6772199114931399072228590408882002874224926841231948770572160248488687089079706914239011607415245370342275390625) (9458970544643176439819953287259136090622641387734540219895481456954204919470821501607654178146924273526646759603155082401) := rfl
  have hBridge3 : q11EdgeS004G016082P08LogY = N3.frac (152430885265) (1251942513041) := rfl
  have hInt4 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152430885265 : Int) * (152430885265 : Int) * (1567360055959414455067681 : Int) = (23235174782671594120225 : Int) * 1251942513041 * 1251942513041 := rfl
  have hBridge8 : (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogY) = N3.frac (23235174782671594120225) (1567360055959414455067681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P08LogY ^ 2) = (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogY) := pow_two q11EdgeS004G016082P08LogY
  have hBridge10 : (q11EdgeS004G016082P08LogY ^ 2) = N3.frac (23235174782671594120225) (1567360055959414455067681) := hBridge9.trans hBridge8
  have hInt11 : (9458970544643176439819953287259136090622641387734540219895481456954204919470821501607654178146924273526646759603155082401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14825612602170382050680985053326605948095424944315422971878302492133087670672127912915490083603236854641172013340173638724294921053936645586982081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6772199114931399072228590408882002874224926841231948770572160248488687089079706914239011607415245370342275390625 : Int) * (23235174782671594120225 : Int) * (14825612602170382050680985053326605948095424944315422971878302492133087670672127912915490083603236854641172013340173638724294921053936645586982081 : Int) = (157353230098484932489604817029003923402587519683338504957416320406681876196435270873133121191189191957174692665496723966841465087890625 : Int) * 9458970544643176439819953287259136090622641387734540219895481456954204919470821501607654178146924273526646759603155082401 * 1567360055959414455067681 := rfl
  have hBridge15 : (q11EdgeS004G016082P08LogP5 * (q11EdgeS004G016082P08LogY ^ 2)) = N3.frac (157353230098484932489604817029003923402587519683338504957416320406681876196435270873133121191189191957174692665496723966841465087890625) (14825612602170382050680985053326605948095424944315422971878302492133087670672127912915490083603236854641172013340173638724294921053936645586982081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14825612602170382050680985053326605948095424944315422971878302492133087670672127912915490083603236854641172013340173638724294921053936645586982081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14825612602170382050680985053326605948095424944315422971878302492133087670672127912915490083603236854641172013340173638724294921053936645586982081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (157353230098484932489604817029003923402587519683338504957416320406681876196435270873133121191189191957174692665496723966841465087890625 : Int) * 14825612602170382050680985053326605948095424944315422971878302492133087670672127912915490083603236854641172013340173638724294921053936645586982081 = (157353230098484932489604817029003923402587519683338504957416320406681876196435270873133121191189191957174692665496723966841465087890625 : Int) * 14825612602170382050680985053326605948095424944315422971878302492133087670672127912915490083603236854641172013340173638724294921053936645586982081 := rfl
  have hBridge19 : (q11EdgeS004G016082P08LogP5 * (q11EdgeS004G016082P08LogY ^ 2)) = q11EdgeS004G016082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P08LogY ^ 2) 5 q11EdgeS004G016082P08LogP5 q11EdgeS004G016082P08LogP6 q11EdgeS004G016082P08LogP5_exact hBridge19
def q11EdgeS004G016082P08LogPositive : QI := ⟨((134539055865 : Rat) / 549755813888), ((269078111737 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G016082P08LogPositive_exact : logPos q11EdgeS004G016082P08LogArgument q11EdgeS004G016082P08LogK = q11EdgeS004G016082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G016082P08LogArgument q11EdgeS004G016082P08LogK q11EdgeS004G016082P08LogDown q11EdgeS004G016082P08LogUp q11EdgeS004G016082P08LogY q11EdgeS004G016082P08LogH0 q11EdgeS004G016082P08LogP6 q11EdgeS004G016082P08LogPositive
    q11EdgeS004G016082P08LogDown_exact q11EdgeS004G016082P08LogUp_exact q11EdgeS004G016082P08LogY_exact q11EdgeS004G016082P08LogH0_exact q11EdgeS004G016082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P08LogDown = N3.frac (702186699153) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G016082P08LogUp = N3.frac (1404373398307) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G016082P08LogY = N3.frac (152430885265) (1251942513041) := rfl
  have hBridge7 : q11EdgeS004G016082P08LogH0 = N3.frac (6587749432222817965306648797554785283338944954331229188538901455693864657710822602599270006249894593182260956956980670703868) (6555066587437721272795227628070581310801490481700036372387568649669264009193279300614104345455818521553966204404986472103893) := rfl
  have hBridge8 : q11EdgeS004G016082P08LogP6 = N3.frac (157353230098484932489604817029003923402587519683338504957416320406681876196435270873133121191189191957174692665496723966841465087890625) (14825612602170382050680985053326605948095424944315422971878302492133087670672127912915490083603236854641172013340173638724294921053936645586982081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (702186699153 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 702186699152 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G016082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1251942513041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251942513040 rfl
  have hInt15 : (0 : Int) * 1251942513041 ≤ (152430885265 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152430885265 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G016082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6555066587437721272795227628070581310801490481700036372387568649669264009193279300614104345455818521553966204404986472103893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8206566536627872731341762383278317240366545871547985157987997996494845317166329014698628688819355848509905674443563047997356644859368613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (152430885265 : Int) * (6587749432222817965306648797554785283338944954331229188538901455693864657710822602599270006249894593182260956956980670703868 : Int) * (8206566536627872731341762383278317240366545871547985157987997996494845317166329014698628688819355848509905674443563047997356644859368613 : Int) = (1004176477857725259184638533401723688076349234439814261244592340782012964603956897685578017095433515651709071163198624156884049899705020 : Int) * 1251942513041 * 6555066587437721272795227628070581310801490481700036372387568649669264009193279300614104345455818521553966204404986472103893 := rfl
  have hBridge21 : (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogH0) = N3.frac (1004176477857725259184638533401723688076349234439814261244592340782012964603956897685578017095433515651709071163198624156884049899705020) (8206566536627872731341762383278317240366545871547985157987997996494845317166329014698628688819355848509905674443563047997356644859368613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (8206566536627872731341762383278317240366545871547985157987997996494845317166329014698628688819355848509905674443563047997356644859368613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8206566536627872731341762383278317240366545871547985157987997996494845317166329014698628688819355848509905674443563047997356644859368613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1004176477857725259184638533401723688076349234439814261244592340782012964603956897685578017095433515651709071163198624156884049899705020 : Int) * (8206566536627872731341762383278317240366545871547985157987997996494845317166329014698628688819355848509905674443563047997356644859368613 : Int) = (2008352955715450518369277066803447376152698468879628522489184681564025929207913795371156034190867031303418142326397248313768099799410040 : Int) * 1 * 8206566536627872731341762383278317240366545871547985157987997996494845317166329014698628688819355848509905674443563047997356644859368613 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogH0)) = N3.frac (2008352955715450518369277066803447376152698468879628522489184681564025929207913795371156034190867031303418142326397248313768099799410040) (8206566536627872731341762383278317240366545871547985157987997996494845317166329014698628688819355848509905674443563047997356644859368613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14825612602170382050680985053326605948095424944315422971878302492133087670672127912915490083603236854641172013340173638724294921053936645586982081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (18560814698533507475388631453055070447605724712461048122788182694022270911048036812850421056322351536161417314686654561667795016805098144382168109042175818321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (152430885265 : Int) * (157353230098484932489604817029003923402587519683338504957416320406681876196435270873133121191189191957174692665496723966841465087890625 : Int) * (18560814698533507475388631453055070447605724712461048122788182694022270911048036812850421056322351536161417314686654561667795016805098144382168109042175818321 : Int) = (23985492163219301394654222669739415225414666616971900781320560846749403209853759376461751167365499848132156371255968155222987029256759000244140625 : Int) * 1251942513041 * 14825612602170382050680985053326605948095424944315422971878302492133087670672127912915490083603236854641172013340173638724294921053936645586982081 := rfl
  have hBridge31 : (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogP6) = N3.frac (23985492163219301394654222669739415225414666616971900781320560846749403209853759376461751167365499848132156371255968155222987029256759000244140625) (18560814698533507475388631453055070447605724712461048122788182694022270911048036812850421056322351536161417314686654561667795016805098144382168109042175818321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1251942513041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (152430885265 : Int) * (152430885265 : Int) * (1567360055959414455067681 : Int) = (23235174782671594120225 : Int) * 1251942513041 * 1251942513041 := rfl
  have hBridge36 : (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogY) = N3.frac (23235174782671594120225) (1567360055959414455067681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G016082P08LogY ^ 2) = (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogY) := pow_two q11EdgeS004G016082P08LogY
  have hBridge38 : (q11EdgeS004G016082P08LogY ^ 2) = N3.frac (23235174782671594120225) (1567360055959414455067681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1567360055959414455067681 - (23235174782671594120225 : Int) * 1) * (1567360055959414455067681 : Int) = (1544124881176742860947456 : Int) * 1 * 1567360055959414455067681 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G016082P08LogY ^ 2)) = N3.frac (1544124881176742860947456) (1567360055959414455067681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (18560814698533507475388631453055070447605724712461048122788182694022270911048036812850421056322351536161417314686654561667795016805098144382168109042175818321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1567360055959414455067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (18285661729061397071869422073868052678597991090831321750094218203606868513570433785582931494323712807456419979637504494577346392405486837430869692305528324096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1544124881176742860947456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (23985492163219301394654222669739415225414666616971900781320560846749403209853759376461751167365499848132156371255968155222987029256759000244140625 : Int) * 1567360055959414455067681 * (18285661729061397071869422073868052678597991090831321750094218203606868513570433785582931494323712807456419979637504494577346392405486837430869692305528324096 : Int) = (23985492163219301394654222669739415225414666616971900781320560846749403209853759376461751167365499848132156371255968155222987029256759000244140625 : Int) * 18560814698533507475388631453055070447605724712461048122788182694022270911048036812850421056322351536161417314686654561667795016805098144382168109042175818321 * (1544124881176742860947456 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogP6) / ((1 : Rat) - (q11EdgeS004G016082P08LogY ^ 2))) = N3.frac (23985492163219301394654222669739415225414666616971900781320560846749403209853759376461751167365499848132156371255968155222987029256759000244140625) (18285661729061397071869422073868052678597991090831321750094218203606868513570433785582931494323712807456419979637504494577346392405486837430869692305528324096) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18285661729061397071869422073868052678597991090831321750094218203606868513570433785582931494323712807456419979637504494577346392405486837430869692305528324096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (9142830864530698535934711036934026339298995545415660875047109101803434256785216892791465747161856403728209989818752247288673196202743418715434846152764162048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (23985492163219301394654222669739415225414666616971900781320560846749403209853759376461751167365499848132156371255968155222987029256759000244140625 : Int) * (9142830864530698535934711036934026339298995545415660875047109101803434256785216892791465747161856403728209989818752247288673196202743418715434846152764162048 : Int) = (23985492163219301394654222669739415225414666616971900781320560846749403209853759376461751167365499848132156371255968155222987029256759000244140625 : Int) * 1 * 18285661729061397071869422073868052678597991090831321750094218203606868513570433785582931494323712807456419979637504494577346392405486837430869692305528324096 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogP6) / ((1 : Rat) - (q11EdgeS004G016082P08LogY ^ 2)))) = N3.frac (23985492163219301394654222669739415225414666616971900781320560846749403209853759376461751167365499848132156371255968155222987029256759000244140625) (9142830864530698535934711036934026339298995545415660875047109101803434256785216892791465747161856403728209989818752247288673196202743418715434846152764162048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G016082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G016082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G016082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G016082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1404373398307 : Int) * 549755813888 - (702186699153 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G016082P08LogUp - q11EdgeS004G016082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1404373398306 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (702186699153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1404373398306 : Int) = (1 : Int) * 1099511627776 * (702186699153 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G016082P08LogUp - q11EdgeS004G016082P08LogDown) / q11EdgeS004G016082P08LogDown) = N3.frac (1) (1404373398306) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (8206566536627872731341762383278317240366545871547985157987997996494845317166329014698628688819355848509905674443563047997356644859368613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (9142830864530698535934711036934026339298995545415660875047109101803434256785216892791465747161856403728209989818752247288673196202743418715434846152764162048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2008352955715450518369277066803447376152698468879628522489184681564025929207913795371156034190867031303418142326397248313768099799410040 : Int) * 9142830864530698535934711036934026339298995545415660875047109101803434256785216892791465747161856403728209989818752247288673196202743418715434846152764162048 - (23985492163219301394654222669739415225414666616971900781320560846749403209853759376461751167365499848132156371255968155222987029256759000244140625 : Int) * 8206566536627872731341762383278317240366545871547985157987997996494845317166329014698628688819355848509905674443563047997356644859368613) * (2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088 : Int) = (516857961511972742764259073652719654787103841885210771501538781176215712596136303030862886873765758462761811274349301623654948086720945749389666261920976658665 : Int) * 8206566536627872731341762383278317240366545871547985157987997996494845317166329014698628688819355848509905674443563047997356644859368613 * 9142830864530698535934711036934026339298995545415660875047109101803434256785216892791465747161856403728209989818752247288673196202743418715434846152764162048 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogP6) / ((1 : Rat) - (q11EdgeS004G016082P08LogY ^ 2))))) = N3.frac (516857961511972742764259073652719654787103841885210771501538781176215712596136303030862886873765758462761811274349301623654948086720945749389666261920976658665) (2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G016082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((516857961511972742764259073652719654787103841885210771501538781176215712596136303030862886873765758462761811274349301623654948086720945749389666261920976658665 : Int) * 1 + (0 : Int) * 2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088) * (2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088 : Int) = (516857961511972742764259073652719654787103841885210771501538781176215712596136303030862886873765758462761811274349301623654948086720945749389666261920976658665 : Int) * 2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogP6) / ((1 : Rat) - (q11EdgeS004G016082P08LogY ^ 2))))) + ((q11EdgeS004G016082P08LogK : Rat) * L2.lo)) = N3.frac (516857961511972742764259073652719654787103841885210771501538781176215712596136303030862886873765758462761811274349301623654948086720945749389666261920976658665) (2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (8206566536627872731341762383278317240366545871547985157987997996494845317166329014698628688819355848509905674443563047997356644859368613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (9142830864530698535934711036934026339298995545415660875047109101803434256785216892791465747161856403728209989818752247288673196202743418715434846152764162048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2008352955715450518369277066803447376152698468879628522489184681564025929207913795371156034190867031303418142326397248313768099799410040 : Int) * 9142830864530698535934711036934026339298995545415660875047109101803434256785216892791465747161856403728209989818752247288673196202743418715434846152764162048 + (23985492163219301394654222669739415225414666616971900781320560846749403209853759376461751167365499848132156371255968155222987029256759000244140625 : Int) * 8206566536627872731341762383278317240366545871547985157987997996494845317166329014698628688819355848509905674443563047997356644859368613) * (2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088 : Int) = (516857961523054040143666390897049905660523451719352347478579799337185811707334527313815323705691087502084672204186357867175205374433965756906288920033769627415 : Int) * 8206566536627872731341762383278317240366545871547985157987997996494845317166329014698628688819355848509905674443563047997356644859368613 * 9142830864530698535934711036934026339298995545415660875047109101803434256785216892791465747161856403728209989818752247288673196202743418715434846152764162048 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogP6) / ((1 : Rat) - (q11EdgeS004G016082P08LogY ^ 2))))) = N3.frac (516857961523054040143666390897049905660523451719352347478579799337185811707334527313815323705691087502084672204186357867175205374433965756906288920033769627415) (2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1404373398306 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((516857961523054040143666390897049905660523451719352347478579799337185811707334527313815323705691087502084672204186357867175205374433965756906288920033769627415 : Int) * 1404373398306 + (1 : Int) * 2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088) * (2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088 : Int) = (516857961524557909365523018075851529708957943018052604996266515631511223741700772999993803940806032078704469290954843209203148896092108693828711307747641859863 : Int) * 2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088 * 1404373398306 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogP6) / ((1 : Rat) - (q11EdgeS004G016082P08LogY ^ 2))))) + ((q11EdgeS004G016082P08LogUp - q11EdgeS004G016082P08LogDown) / q11EdgeS004G016082P08LogDown)) = N3.frac (516857961524557909365523018075851529708957943018052604996266515631511223741700772999993803940806032078704469290954843209203148896092108693828711307747641859863) (2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G016082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((516857961524557909365523018075851529708957943018052604996266515631511223741700772999993803940806032078704469290954843209203148896092108693828711307747641859863 : Int) * 1 + (0 : Int) * 2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088) * (2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088 : Int) = (516857961524557909365523018075851529708957943018052604996266515631511223741700772999993803940806032078704469290954843209203148896092108693828711307747641859863 : Int) * 2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogP6) / ((1 : Rat) - (q11EdgeS004G016082P08LogY ^ 2))))) + ((q11EdgeS004G016082P08LogUp - q11EdgeS004G016082P08LogDown) / q11EdgeS004G016082P08LogDown)) + ((q11EdgeS004G016082P08LogK : Rat) * L2.hi)) = N3.frac (516857961524557909365523018075851529708957943018052604996266515631511223741700772999993803940806032078704469290954843209203148896092108693828711307747641859863) (2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (269078111730 : Int) * 2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088 ≤ (516857961511972742764259073652719654787103841885210771501538781176215712596136303030862886873765758462761811274349301623654948086720945749389666261920976658665 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 342351941553485142376701596521334864095974595903395248973623312499367943250175722319683597308977794165509845408576475737484634496177519564861130709503102156800 rfl
  have hInt114 : (516857961511972742764259073652719654787103841885210771501538781176215712596136303030862886873765758462761811274349301623654948086720945749389666261920976658665 : Int) * 1099511627776 < ((269078111730 : Int)+1) * 2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1769641988153106219424216653010425220282093375087622413162258890017225370067209379915144990285411035095706662239555293386198873826656210158404318751785419276287 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogP6) / ((1 : Rat) - (q11EdgeS004G016082P08LogY ^ 2))))) + ((q11EdgeS004G016082P08LogK : Rat) * L2.lo))) = N3.frac (269078111730) 1099511627776 := root129_rdn_cert (269078111730 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((269078111737 : Int)-1) * 2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088 < (516857961524557909365523018075851529708957943018052604996266515631511223741700772999993803940806032078704469290954843209203148896092108693828711307747641859863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1507925378901806043267317202569409890379816728493739301032978260165348921455668205339823033756182199112265466347948090215191628553482606773133604856759498833919 rfl
  have hInt118 : (516857961524557909365523018075851529708957943018052604996266515631511223741700772999993803940806032078704469290954843209203148896092108693828711307747641859863 : Int) * 1099511627776 ≤ (269078111737 : Int) * 2111993929706591361800918249531760084378067970991017662135882202516593313317385102234828587594388829261216507648131769123683508322833729723265449461288521433088 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 604068550804785318533601046962350193998251242497278361102903942351244391861716896895005553838206630148951041300183678908491879769351122950131844604529022599168 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogP6) / ((1 : Rat) - (q11EdgeS004G016082P08LogY ^ 2))))) + ((q11EdgeS004G016082P08LogUp - q11EdgeS004G016082P08LogDown) / q11EdgeS004G016082P08LogDown)) + ((q11EdgeS004G016082P08LogK : Rat) * L2.hi))) = N3.frac (269078111737) 1099511627776 := root129_rup_cert (269078111737 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G016082P08LogPositive.lo = N3.frac (134539055865) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G016082P08LogPositive.hi = N3.frac (269078111737) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (269078111730 : Int) * 549755813888 = (134539055865 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogP6) / ((1 : Rat) - (q11EdgeS004G016082P08LogY ^ 2))))) + ((q11EdgeS004G016082P08LogK : Rat) * L2.lo))) = q11EdgeS004G016082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (269078111737 : Int) * 1099511627776 = (269078111737 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082P08LogY * q11EdgeS004G016082P08LogP6) / ((1 : Rat) - (q11EdgeS004G016082P08LogY ^ 2))))) + ((q11EdgeS004G016082P08LogUp - q11EdgeS004G016082P08LogDown) / q11EdgeS004G016082P08LogDown)) + ((q11EdgeS004G016082P08LogK : Rat) * L2.hi))) = q11EdgeS004G016082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G016082P08LogValue : QI := ⟨((134539055865 : Rat) / 549755813888), ((269078111737 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G016082P08LogValue_exact : logI q11EdgeS004G016082P08LogArgument = q11EdgeS004G016082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G016082P08LogArgument q11EdgeS004G016082P08LogK q11EdgeS004G016082P08LogPositive q11EdgeS004G016082P08LogValue q11EdgeS004G016082P08LogK_exact q11EdgeS004G016082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P08LogArgument = N3.frac (148469254787463249340318314676549) (116239507386683963857283256250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (116239507386683963857283256250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116239507386683963857283256249999 rfl
  have hInt7 : (0 : Int) * 116239507386683963857283256250000 < (148469254787463249340318314676549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148469254787463249340318314676548 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G016082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082P08LogPositive.lo = N3.frac (134539055865) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G016082P08LogPositive.hi = N3.frac (269078111737) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G016082P08LogValue.lo = N3.frac (134539055865) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G016082P08LogValue.hi = N3.frac (269078111737) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (134539055865 : Int) * 549755813888 = (134539055865 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G016082P08LogPositive.lo = q11EdgeS004G016082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (269078111737 : Int) * 1099511627776 = (269078111737 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G016082P08LogPositive.hi = q11EdgeS004G016082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G016082P08AtanMagnitude : Rat := ((9285461459682257 : Rat) / 7889832714843750)
def q11EdgeS004G016082P08AtanReduced : Rat := ((7889832714843750 : Rat) / 9285461459682257)
def q11EdgeS004G016082P08AtanRatio : Rat := ((3702946480328229 : Rat) / 60811343983260278)
def q11EdgeS004G016082P08AtanDown : Rat := ((16737965507 : Rat) / 274877906944)
def q11EdgeS004G016082P08AtanUp : Rat := ((66951862029 : Rat) / 1099511627776)
def q11EdgeS004G016082P08AtanIndex : Nat := 3
theorem q11EdgeS004G016082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G016082P08AtanArgument = q11EdgeS004G016082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G016082P08AtanArgument = N3.frac (9285461459682257) (7889832714843750) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7889832714843750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7889832714843749 rfl
  have hInt5 : (0 : Int) * 7889832714843750 ≤ (9285461459682257 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9285461459682257 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G016082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G016082P08AtanMagnitude = N3.frac (9285461459682257) (7889832714843750) := rfl
  have hInt8 : (7889832714843750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7889832714843750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9285461459682257 : Int) * 7889832714843750 = (9285461459682257 : Int) * 7889832714843750 := rfl
  have hBridge11 : q11EdgeS004G016082P08AtanArgument = q11EdgeS004G016082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G016082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G016082P08AtanMagnitude = q11EdgeS004G016082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G016082P08AtanMagnitude = N3.frac (9285461459682257) (7889832714843750) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7889832714843750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7889832714843749 rfl
  have hInt5 : (1 : Int) * 7889832714843750 < (9285461459682257 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1395628744838506 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G016082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7889832714843750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9285461459682257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9285461459682257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7889832714843750 * (9285461459682257 : Int) = (7889832714843750 : Int) * 1 * (9285461459682257 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G016082P08AtanMagnitude) = N3.frac (7889832714843750) (9285461459682257) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G016082P08AtanReduced = N3.frac (7889832714843750) (9285461459682257) := rfl
  have hInt14 : (9285461459682257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9285461459682257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7889832714843750 : Int) * 9285461459682257 = (7889832714843750 : Int) * 9285461459682257 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G016082P08AtanMagnitude) = q11EdgeS004G016082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G016082P08AtanIndex_exact : atIdx q11EdgeS004G016082P08AtanReduced = q11EdgeS004G016082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G016082P08AtanReduced = N3.frac (7889832714843750) (9285461459682257) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (9285461459682257 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9285461459682256 rfl
  have hInt12 : (1 : Int) * 9285461459682257 ≤ (7889832714843750 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53833200259067743 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G016082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (9285461459682257 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9285461459682256 rfl
  have hInt24 : (3 : Int) * 9285461459682257 ≤ (7889832714843750 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35262277339703229 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G016082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (9285461459682257 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9285461459682256 rfl
  have hInt36 : (5 : Int) * 9285461459682257 ≤ (7889832714843750 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16691354420338715 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G016082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G016082P08AtanIndex]
theorem q11EdgeS004G016082P08AtanRatio_exact : (q11EdgeS004G016082P08AtanReduced - (q11EdgeS004G016082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G016082P08AtanReduced * ((q11EdgeS004G016082P08AtanIndex : Rat) / 4)) = q11EdgeS004G016082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G016082P08AtanReduced = N3.frac (7889832714843750) (9285461459682257) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G016082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G016082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G016082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G016082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9285461459682257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37141845838729028 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7889832714843750 : Int) * 4 - (3 : Int) * 9285461459682257) * (37141845838729028 : Int) = (3702946480328229 : Int) * 9285461459682257 * 4 := rfl
  have hBridge16 : (q11EdgeS004G016082P08AtanReduced - ((q11EdgeS004G016082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (3702946480328229) (37141845838729028) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9285461459682257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18570922919364514 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7889832714843750 : Int) * (3 : Int) * (18570922919364514 : Int) = (11834749072265625 : Int) * 9285461459682257 * 4 := rfl
  have hBridge22 : (q11EdgeS004G016082P08AtanReduced * ((q11EdgeS004G016082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (11834749072265625) (18570922919364514) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (18570922919364514 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18570922919364514 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 18570922919364514 + (11834749072265625 : Int) * 1) * (18570922919364514 : Int) = (30405671991630139 : Int) * 1 * 18570922919364514 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G016082P08AtanReduced * ((q11EdgeS004G016082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (30405671991630139) (18570922919364514) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (37141845838729028 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (18570922919364514 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60811343983260278 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30405671991630139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3702946480328229 : Int) * 18570922919364514 * (60811343983260278 : Int) = (3702946480328229 : Int) * 37141845838729028 * (30405671991630139 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G016082P08AtanReduced - ((q11EdgeS004G016082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082P08AtanReduced * ((q11EdgeS004G016082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3702946480328229) (60811343983260278) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G016082P08AtanRatio = N3.frac (3702946480328229) (60811343983260278) := rfl
  have hInt35 : (60811343983260278 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (60811343983260278 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3702946480328229 : Int) * 60811343983260278 = (3702946480328229 : Int) * 60811343983260278 := rfl
  have hBridge38 : ((q11EdgeS004G016082P08AtanReduced - ((q11EdgeS004G016082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082P08AtanReduced * ((q11EdgeS004G016082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G016082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G016082P08AtanDown_exact : rdn q11EdgeS004G016082P08AtanRatio = q11EdgeS004G016082P08AtanDown := by
  have hBridge1 : q11EdgeS004G016082P08AtanRatio = N3.frac (3702946480328229) (60811343983260278) := rfl
  have hInt2 : 0 < (60811343983260278 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (66951862028 : Int) * 60811343983260278 ≤ (3702946480328229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48610956284364920 rfl
  have hInt4 : (3702946480328229 : Int) * 1099511627776 < ((66951862028 : Int)+1) * 60811343983260278 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12200387698895357 rfl
  have hBridge5 : (rdn q11EdgeS004G016082P08AtanRatio) = N3.frac (66951862028) 1099511627776 := root129_rdn_cert (66951862028 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082P08AtanDown = N3.frac (16737965507) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66951862028 : Int) * 274877906944 = (16737965507 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G016082P08AtanRatio) = q11EdgeS004G016082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G016082P08AtanUp_exact : rup q11EdgeS004G016082P08AtanRatio = q11EdgeS004G016082P08AtanUp := by
  have hBridge1 : q11EdgeS004G016082P08AtanRatio = N3.frac (3702946480328229) (60811343983260278) := rfl
  have hInt2 : 0 < (60811343983260278 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((66951862029 : Int)-1) * 60811343983260278 < (3702946480328229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48610956284364919 rfl
  have hInt4 : (3702946480328229 : Int) * 1099511627776 ≤ (66951862029 : Int) * 60811343983260278 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12200387698895358 rfl
  have hBridge5 : (rup q11EdgeS004G016082P08AtanRatio) = N3.frac (66951862029) 1099511627776 := root129_rup_cert (66951862029 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082P08AtanUp = N3.frac (66951862029) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66951862029 : Int) * 1099511627776 = (66951862029 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G016082P08AtanRatio) = q11EdgeS004G016082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G016082P08AtanH0 : Rat := ((8522473925071074324904672297805956213161337492117259444262307886175183288755464660018440371538646484173034012284152973 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G016082P08AtanH1 : Rat := ((37560897406651539750730097928432423043335134123487468998571721148948911427448619369101519808283 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G016082P08AtanH2 : Rat := ((298142448126356256817302948842212157292423485333248771890952676333923453 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G016082P08AtanH3 : Rat := ((563565075696285007193099816913198300467238848239 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G016082P08AtanH4 : Rat := ((828615065581235861707055 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G016082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082P08AtanP1 : Rat := ((280159489313521767049 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G016082P08AtanP2 : Rat := ((78489339452413317191945654335527422168401 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G016082P08AtanP3 : Rat := ((21989533257543771160919822687930529397837601444721896770818649 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G016082P08AtanP4 : Rat := ((6160576407676165647064110638056092524929400587503035070908307185480390812802896801 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G016082P08AtanP5 : Rat := ((1725943940251485046535847648025629281353925624467255847581080409021005991880270149056964266595509310249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G016082P08AtanP6 : Rat := ((483539572884623576103783566489031109099598919425031044446472216032834571087936112875672183992483715876776705038397646185201 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G016082P08AtanH6_exact : hsum (-q11EdgeS004G016082P08AtanDown ^ 2) 6 0 = q11EdgeS004G016082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G016082P08AtanDown = N3.frac (16737965507) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16737965507 : Int) * (16737965507 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (280159489313521767049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanDown) = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P08AtanDown ^ 2) = (q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanDown) := pow_two q11EdgeS004G016082P08AtanDown
  have hBridge8 : (q11EdgeS004G016082P08AtanDown ^ 2) = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P08AtanDown ^ 2)) = N3.frac (-280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G016082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G016082P08AtanH5_exact : hsum (-q11EdgeS004G016082P08AtanDown ^ 2) 5 1 = q11EdgeS004G016082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G016082P08AtanDown = N3.frac (16737965507) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16737965507 : Int) * (16737965507 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (280159489313521767049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanDown) = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P08AtanDown ^ 2) = (q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanDown) := pow_two q11EdgeS004G016082P08AtanDown
  have hBridge8 : (q11EdgeS004G016082P08AtanDown ^ 2) = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P08AtanDown ^ 2)) = N3.frac (-280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-280159489313521767049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P08AtanDown ^ 2)) * q11EdgeS004G016082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082P08AtanDown ^ 2)) * q11EdgeS004G016082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082P08AtanDown ^ 2)) * q11EdgeS004G016082P08AtanH6)) = q11EdgeS004G016082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P08AtanDown ^ 2) 5 0 q11EdgeS004G016082P08AtanH6 q11EdgeS004G016082P08AtanH5 q11EdgeS004G016082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c0050a42d7f60e9f : q11EdgeS004G016082P08AtanH4 = N3.frac (828615065581235861707055) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G016082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P08AtanH4_exact : hsum (-q11EdgeS004G016082P08AtanDown ^ 2) 4 2 = q11EdgeS004G016082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G016082P08AtanDown = N3.frac (16737965507) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16737965507 : Int) * (16737965507 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (280159489313521767049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanDown) = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P08AtanDown ^ 2) = (q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanDown) := pow_two q11EdgeS004G016082P08AtanDown
  have hBridge8 : (q11EdgeS004G016082P08AtanDown ^ 2) = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P08AtanDown ^ 2)) = N3.frac (-280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P08AtanH4 = N3.frac (828615065581235861707055) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c0050a42d7f60e9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-280159489313521767049 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-280159489313521767049 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P08AtanDown ^ 2)) * q11EdgeS004G016082P08AtanH5) = N3.frac (-280159489313521767049) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-280159489313521767049 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828615065581235861707055 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082P08AtanDown ^ 2)) * q11EdgeS004G016082P08AtanH5)) = N3.frac (828615065581235861707055) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828615065581235861707055 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828615065581235861707055 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082P08AtanDown ^ 2)) * q11EdgeS004G016082P08AtanH5)) = q11EdgeS004G016082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P08AtanDown ^ 2) 4 1 q11EdgeS004G016082P08AtanH5 q11EdgeS004G016082P08AtanH4 q11EdgeS004G016082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9decd0ea072c5b69 : q11EdgeS004G016082P08AtanH3 = N3.frac (563565075696285007193099816913198300467238848239) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G016082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P08AtanH3_exact : hsum (-q11EdgeS004G016082P08AtanDown ^ 2) 3 3 = q11EdgeS004G016082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G016082P08AtanDown = N3.frac (16737965507) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16737965507 : Int) * (16737965507 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (280159489313521767049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanDown) = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P08AtanDown ^ 2) = (q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanDown) := pow_two q11EdgeS004G016082P08AtanDown
  have hBridge8 : (q11EdgeS004G016082P08AtanDown ^ 2) = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P08AtanDown ^ 2)) = N3.frac (-280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P08AtanH3 = N3.frac (563565075696285007193099816913198300467238848239) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9decd0ea072c5b69
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P08AtanH4 = N3.frac (828615065581235861707055) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c0050a42d7f60e9f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-280159489313521767049 : Int) * (828615065581235861707055 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-232144373610729386568775284114539077189830695 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P08AtanDown ^ 2)) * q11EdgeS004G016082P08AtanH4) = N3.frac (-232144373610729386568775284114539077189830695) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-232144373610729386568775284114539077189830695 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563565075696285007193099816913198300467238848239 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082P08AtanDown ^ 2)) * q11EdgeS004G016082P08AtanH4)) = N3.frac (563565075696285007193099816913198300467238848239) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563565075696285007193099816913198300467238848239 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563565075696285007193099816913198300467238848239 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082P08AtanDown ^ 2)) * q11EdgeS004G016082P08AtanH4)) = q11EdgeS004G016082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P08AtanDown ^ 2) 3 2 q11EdgeS004G016082P08AtanH4 q11EdgeS004G016082P08AtanH3 q11EdgeS004G016082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f54344387bb042cd : q11EdgeS004G016082P08AtanH2 = N3.frac (298142448126356256817302948842212157292423485333248771890952676333923453) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G016082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P08AtanH2_exact : hsum (-q11EdgeS004G016082P08AtanDown ^ 2) 2 4 = q11EdgeS004G016082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G016082P08AtanDown = N3.frac (16737965507) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16737965507 : Int) * (16737965507 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (280159489313521767049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanDown) = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P08AtanDown ^ 2) = (q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanDown) := pow_two q11EdgeS004G016082P08AtanDown
  have hBridge8 : (q11EdgeS004G016082P08AtanDown ^ 2) = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P08AtanDown ^ 2)) = N3.frac (-280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P08AtanH2 = N3.frac (298142448126356256817302948842212157292423485333248771890952676333923453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f54344387bb042cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P08AtanH3 = N3.frac (563565075696285007193099816913198300467238848239) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9decd0ea072c5b69
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-280159489313521767049 : Int) * (563565075696285007193099816913198300467238848239 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-157888103802007445192982888532301523373034404776219155904830821876711 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P08AtanDown ^ 2)) * q11EdgeS004G016082P08AtanH3) = N3.frac (-157888103802007445192982888532301523373034404776219155904830821876711) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-157888103802007445192982888532301523373034404776219155904830821876711 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298142448126356256817302948842212157292423485333248771890952676333923453 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082P08AtanDown ^ 2)) * q11EdgeS004G016082P08AtanH3)) = N3.frac (298142448126356256817302948842212157292423485333248771890952676333923453) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298142448126356256817302948842212157292423485333248771890952676333923453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298142448126356256817302948842212157292423485333248771890952676333923453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082P08AtanDown ^ 2)) * q11EdgeS004G016082P08AtanH3)) = q11EdgeS004G016082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P08AtanDown ^ 2) 2 3 q11EdgeS004G016082P08AtanH3 q11EdgeS004G016082P08AtanH2 q11EdgeS004G016082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_42b169f03fc9e2ee : q11EdgeS004G016082P08AtanH1 = N3.frac (37560897406651539750730097928432423043335134123487468998571721148948911427448619369101519808283) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G016082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P08AtanH1_exact : hsum (-q11EdgeS004G016082P08AtanDown ^ 2) 1 5 = q11EdgeS004G016082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G016082P08AtanDown = N3.frac (16737965507) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16737965507 : Int) * (16737965507 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (280159489313521767049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanDown) = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P08AtanDown ^ 2) = (q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanDown) := pow_two q11EdgeS004G016082P08AtanDown
  have hBridge8 : (q11EdgeS004G016082P08AtanDown ^ 2) = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P08AtanDown ^ 2)) = N3.frac (-280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P08AtanH1 = N3.frac (37560897406651539750730097928432423043335134123487468998571721148948911427448619369101519808283) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_42b169f03fc9e2ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P08AtanH2 = N3.frac (298142448126356256817302948842212157292423485333248771890952676333923453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f54344387bb042cd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-280159489313521767049 : Int) * (298142448126356256817302948842212157292423485333248771890952676333923453 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-83527436009763123510778393372885372896001791459032913184154355120054992177842961167663700197 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P08AtanDown ^ 2)) * q11EdgeS004G016082P08AtanH2) = N3.frac (-83527436009763123510778393372885372896001791459032913184154355120054992177842961167663700197) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-83527436009763123510778393372885372896001791459032913184154355120054992177842961167663700197 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37560897406651539750730097928432423043335134123487468998571721148948911427448619369101519808283 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082P08AtanDown ^ 2)) * q11EdgeS004G016082P08AtanH2)) = N3.frac (37560897406651539750730097928432423043335134123487468998571721148948911427448619369101519808283) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37560897406651539750730097928432423043335134123487468998571721148948911427448619369101519808283 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37560897406651539750730097928432423043335134123487468998571721148948911427448619369101519808283 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082P08AtanDown ^ 2)) * q11EdgeS004G016082P08AtanH2)) = q11EdgeS004G016082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P08AtanDown ^ 2) 1 4 q11EdgeS004G016082P08AtanH2 q11EdgeS004G016082P08AtanH1 q11EdgeS004G016082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_967170e42f77114e : q11EdgeS004G016082P08AtanH0 = N3.frac (8522473925071074324904672297805956213161337492117259444262307886175183288755464660018440371538646484173034012284152973) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G016082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P08AtanH0_exact : hsum (-q11EdgeS004G016082P08AtanDown ^ 2) 0 6 = q11EdgeS004G016082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G016082P08AtanDown = N3.frac (16737965507) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16737965507 : Int) * (16737965507 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (280159489313521767049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanDown) = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P08AtanDown ^ 2) = (q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanDown) := pow_two q11EdgeS004G016082P08AtanDown
  have hBridge8 : (q11EdgeS004G016082P08AtanDown ^ 2) = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P08AtanDown ^ 2)) = N3.frac (-280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P08AtanH0 = N3.frac (8522473925071074324904672297805956213161337492117259444262307886175183288755464660018440371538646484173034012284152973) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_967170e42f77114e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P08AtanH1 = N3.frac (37560897406651539750730097928432423043335134123487468998571721148948911427448619369101519808283) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_42b169f03fc9e2ee
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-280159489313521767049 : Int) * (37560897406651539750730097928432423043335134123487468998571721148948911427448619369101519808283 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-10523041835605079504507323881395151501243543642913849765244404181780832384400013015961664284868059289151361866666867 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P08AtanDown ^ 2)) * q11EdgeS004G016082P08AtanH1) = N3.frac (-10523041835605079504507323881395151501243543642913849765244404181780832384400013015961664284868059289151361866666867) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-10523041835605079504507323881395151501243543642913849765244404181780832384400013015961664284868059289151361866666867 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8522473925071074324904672297805956213161337492117259444262307886175183288755464660018440371538646484173034012284152973 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082P08AtanDown ^ 2)) * q11EdgeS004G016082P08AtanH1)) = N3.frac (8522473925071074324904672297805956213161337492117259444262307886175183288755464660018440371538646484173034012284152973) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8522473925071074324904672297805956213161337492117259444262307886175183288755464660018440371538646484173034012284152973 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8522473925071074324904672297805956213161337492117259444262307886175183288755464660018440371538646484173034012284152973 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082P08AtanDown ^ 2)) * q11EdgeS004G016082P08AtanH1)) = q11EdgeS004G016082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P08AtanDown ^ 2) 0 5 q11EdgeS004G016082P08AtanH1 q11EdgeS004G016082P08AtanH0 q11EdgeS004G016082P08AtanH1_exact hBridge33
theorem q11EdgeS004G016082P08AtanP0_exact : (q11EdgeS004G016082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G016082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G016082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9ba2b0b25bbb73b8 : q11EdgeS004G016082P08AtanP1 = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G016082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P08AtanP1_exact : (q11EdgeS004G016082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G016082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G016082P08AtanP1 = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9ba2b0b25bbb73b8
  have hBridge2 : q11EdgeS004G016082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082P08AtanDown = N3.frac (16737965507) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16737965507 : Int) * (16737965507 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (280159489313521767049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanDown) = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P08AtanDown ^ 2) = (q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanDown) := pow_two q11EdgeS004G016082P08AtanDown
  have hBridge10 : (q11EdgeS004G016082P08AtanDown ^ 2) = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (280159489313521767049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (280159489313521767049 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P08AtanP0 * (q11EdgeS004G016082P08AtanDown ^ 2)) = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (280159489313521767049 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (280159489313521767049 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P08AtanP0 * (q11EdgeS004G016082P08AtanDown ^ 2)) = q11EdgeS004G016082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P08AtanDown ^ 2) 0 q11EdgeS004G016082P08AtanP0 q11EdgeS004G016082P08AtanP1 q11EdgeS004G016082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cb63d432623dfc1f : q11EdgeS004G016082P08AtanP2 = N3.frac (78489339452413317191945654335527422168401) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G016082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P08AtanP2_exact : (q11EdgeS004G016082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G016082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G016082P08AtanP2 = N3.frac (78489339452413317191945654335527422168401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cb63d432623dfc1f
  have hBridge2 : q11EdgeS004G016082P08AtanP1 = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9ba2b0b25bbb73b8
  have hBridge3 : q11EdgeS004G016082P08AtanDown = N3.frac (16737965507) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16737965507 : Int) * (16737965507 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (280159489313521767049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanDown) = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P08AtanDown ^ 2) = (q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanDown) := pow_two q11EdgeS004G016082P08AtanDown
  have hBridge10 : (q11EdgeS004G016082P08AtanDown ^ 2) = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (280159489313521767049 : Int) * (280159489313521767049 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (78489339452413317191945654335527422168401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P08AtanP1 * (q11EdgeS004G016082P08AtanDown ^ 2)) = N3.frac (78489339452413317191945654335527422168401) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78489339452413317191945654335527422168401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (78489339452413317191945654335527422168401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P08AtanP1 * (q11EdgeS004G016082P08AtanDown ^ 2)) = q11EdgeS004G016082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P08AtanDown ^ 2) 1 q11EdgeS004G016082P08AtanP1 q11EdgeS004G016082P08AtanP2 q11EdgeS004G016082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_07932534b4b4830d : q11EdgeS004G016082P08AtanP3 = N3.frac (21989533257543771160919822687930529397837601444721896770818649) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G016082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P08AtanP3_exact : (q11EdgeS004G016082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G016082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G016082P08AtanP3 = N3.frac (21989533257543771160919822687930529397837601444721896770818649) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_07932534b4b4830d
  have hBridge2 : q11EdgeS004G016082P08AtanP2 = N3.frac (78489339452413317191945654335527422168401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cb63d432623dfc1f
  have hBridge3 : q11EdgeS004G016082P08AtanDown = N3.frac (16737965507) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16737965507 : Int) * (16737965507 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (280159489313521767049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanDown) = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P08AtanDown ^ 2) = (q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanDown) := pow_two q11EdgeS004G016082P08AtanDown
  have hBridge10 : (q11EdgeS004G016082P08AtanDown ^ 2) = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78489339452413317191945654335527422168401 : Int) * (280159489313521767049 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (21989533257543771160919822687930529397837601444721896770818649 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P08AtanP2 * (q11EdgeS004G016082P08AtanDown ^ 2)) = N3.frac (21989533257543771160919822687930529397837601444721896770818649) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21989533257543771160919822687930529397837601444721896770818649 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (21989533257543771160919822687930529397837601444721896770818649 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P08AtanP2 * (q11EdgeS004G016082P08AtanDown ^ 2)) = q11EdgeS004G016082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P08AtanDown ^ 2) 2 q11EdgeS004G016082P08AtanP2 q11EdgeS004G016082P08AtanP3 q11EdgeS004G016082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a7c91e7e0928ebed : q11EdgeS004G016082P08AtanP4 = N3.frac (6160576407676165647064110638056092524929400587503035070908307185480390812802896801) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G016082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P08AtanP4_exact : (q11EdgeS004G016082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G016082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G016082P08AtanP4 = N3.frac (6160576407676165647064110638056092524929400587503035070908307185480390812802896801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a7c91e7e0928ebed
  have hBridge2 : q11EdgeS004G016082P08AtanP3 = N3.frac (21989533257543771160919822687930529397837601444721896770818649) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_07932534b4b4830d
  have hBridge3 : q11EdgeS004G016082P08AtanDown = N3.frac (16737965507) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16737965507 : Int) * (16737965507 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (280159489313521767049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanDown) = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P08AtanDown ^ 2) = (q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanDown) := pow_two q11EdgeS004G016082P08AtanDown
  have hBridge10 : (q11EdgeS004G016082P08AtanDown ^ 2) = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21989533257543771160919822687930529397837601444721896770818649 : Int) * (280159489313521767049 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (6160576407676165647064110638056092524929400587503035070908307185480390812802896801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P08AtanP3 * (q11EdgeS004G016082P08AtanDown ^ 2)) = N3.frac (6160576407676165647064110638056092524929400587503035070908307185480390812802896801) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6160576407676165647064110638056092524929400587503035070908307185480390812802896801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (6160576407676165647064110638056092524929400587503035070908307185480390812802896801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P08AtanP3 * (q11EdgeS004G016082P08AtanDown ^ 2)) = q11EdgeS004G016082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P08AtanDown ^ 2) 3 q11EdgeS004G016082P08AtanP3 q11EdgeS004G016082P08AtanP4 q11EdgeS004G016082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e27cb631d5cd8ebf : q11EdgeS004G016082P08AtanP5 = N3.frac (1725943940251485046535847648025629281353925624467255847581080409021005991880270149056964266595509310249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G016082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P08AtanP5_exact : (q11EdgeS004G016082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G016082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G016082P08AtanP5 = N3.frac (1725943940251485046535847648025629281353925624467255847581080409021005991880270149056964266595509310249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e27cb631d5cd8ebf
  have hBridge2 : q11EdgeS004G016082P08AtanP4 = N3.frac (6160576407676165647064110638056092524929400587503035070908307185480390812802896801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a7c91e7e0928ebed
  have hBridge3 : q11EdgeS004G016082P08AtanDown = N3.frac (16737965507) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16737965507 : Int) * (16737965507 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (280159489313521767049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanDown) = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P08AtanDown ^ 2) = (q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanDown) := pow_two q11EdgeS004G016082P08AtanDown
  have hBridge10 : (q11EdgeS004G016082P08AtanDown ^ 2) = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6160576407676165647064110638056092524929400587503035070908307185480390812802896801 : Int) * (280159489313521767049 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1725943940251485046535847648025629281353925624467255847581080409021005991880270149056964266595509310249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P08AtanP4 * (q11EdgeS004G016082P08AtanDown ^ 2)) = N3.frac (1725943940251485046535847648025629281353925624467255847581080409021005991880270149056964266595509310249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1725943940251485046535847648025629281353925624467255847581080409021005991880270149056964266595509310249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1725943940251485046535847648025629281353925624467255847581080409021005991880270149056964266595509310249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P08AtanP4 * (q11EdgeS004G016082P08AtanDown ^ 2)) = q11EdgeS004G016082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P08AtanDown ^ 2) 4 q11EdgeS004G016082P08AtanP4 q11EdgeS004G016082P08AtanP5 q11EdgeS004G016082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_476ac210ba55b009 : q11EdgeS004G016082P08AtanP6 = N3.frac (483539572884623576103783566489031109099598919425031044446472216032834571087936112875672183992483715876776705038397646185201) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G016082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P08AtanP6_exact : (q11EdgeS004G016082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G016082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G016082P08AtanP6 = N3.frac (483539572884623576103783566489031109099598919425031044446472216032834571087936112875672183992483715876776705038397646185201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_476ac210ba55b009
  have hBridge2 : q11EdgeS004G016082P08AtanP5 = N3.frac (1725943940251485046535847648025629281353925624467255847581080409021005991880270149056964266595509310249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e27cb631d5cd8ebf
  have hBridge3 : q11EdgeS004G016082P08AtanDown = N3.frac (16737965507) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16737965507 : Int) * (16737965507 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (280159489313521767049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanDown) = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P08AtanDown ^ 2) = (q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanDown) := pow_two q11EdgeS004G016082P08AtanDown
  have hBridge10 : (q11EdgeS004G016082P08AtanDown ^ 2) = N3.frac (280159489313521767049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1725943940251485046535847648025629281353925624467255847581080409021005991880270149056964266595509310249 : Int) * (280159489313521767049 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (483539572884623576103783566489031109099598919425031044446472216032834571087936112875672183992483715876776705038397646185201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P08AtanP5 * (q11EdgeS004G016082P08AtanDown ^ 2)) = N3.frac (483539572884623576103783566489031109099598919425031044446472216032834571087936112875672183992483715876776705038397646185201) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (483539572884623576103783566489031109099598919425031044446472216032834571087936112875672183992483715876776705038397646185201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (483539572884623576103783566489031109099598919425031044446472216032834571087936112875672183992483715876776705038397646185201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P08AtanP5 * (q11EdgeS004G016082P08AtanDown ^ 2)) = q11EdgeS004G016082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P08AtanDown ^ 2) 5 q11EdgeS004G016082P08AtanP5 q11EdgeS004G016082P08AtanP6 q11EdgeS004G016082P08AtanP5_exact hBridge19
def q11EdgeS004G016082P08AtanSeries : QI := ⟨((140117174952149832055588252909051966492852545452484521263872103009734055828454068419088173931345220802673943481696606905152993816158688624340222743595093 : Rat) / (45045 * 2 ^ 494)), ((140117174954245276964823609133208220115679917406309466725921306732906686134072458164665918564151689908286632271041804343851152782723199774022713366099883 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G016082P08AtanShifted : QI := ⟨((154751033224247281221191144064368748984988024117101709852189444860285281576592329535720909802488279899452018634456743832633588898317648601512013109855636310356100736581 : Rat) / (4295825958251953125 * 2 ^ 494)), ((154751033224447118420549059999704328413654401087718282520418112356798198548338195779847566458989964368561686447976747671225676918980097390658987183446594380410880956859 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G016082P08AtanPositive : QI := ⟨((190380318998420145879632934257647404688688574259501520781389862319581618493188563674888635716923598279238115765898502763802238550721969022014959614082491257866126976581 : Rat) / (4295825958251953125 * 2 ^ 494)), ((190380318998619983080089437407428170602218889098993352639012636092159720039078576210002205420106035423022152238891123757401314103512259696539476297552148865511702829499 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G016082P08AtanValue : QI := ⟨((952702578757 : Rat) / 1099511627776), ((952702578759 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_940fd7980f380a74 : q11EdgeS004G016082P08AtanSeries.lo = N3.frac (140117174952149832055588252909051966492852545452484521263872103009734055828454068419088173931345220802673943481696606905152993816158688624340222743595093) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G016082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c10076eb1876a0e : q11EdgeS004G016082P08AtanSeries.hi = N3.frac (140117174954245276964823609133208220115679917406309466725921306732906686134072458164665918564151689908286632271041804343851152782723199774022713366099883) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G016082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P08AtanSeries_exact : atser q11EdgeS004G016082P08AtanRatio = q11EdgeS004G016082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G016082P08AtanRatio q11EdgeS004G016082P08AtanDown q11EdgeS004G016082P08AtanUp q11EdgeS004G016082P08AtanH0 q11EdgeS004G016082P08AtanP6 q11EdgeS004G016082P08AtanSeries
    q11EdgeS004G016082P08AtanDown_exact q11EdgeS004G016082P08AtanUp_exact q11EdgeS004G016082P08AtanH0_exact q11EdgeS004G016082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P08AtanDown = N3.frac (16737965507) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G016082P08AtanUp = N3.frac (66951862029) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G016082P08AtanH0 = N3.frac (8522473925071074324904672297805956213161337492117259444262307886175183288755464660018440371538646484173034012284152973) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_967170e42f77114e
  have hBridge7 : q11EdgeS004G016082P08AtanP6 = N3.frac (483539572884623576103783566489031109099598919425031044446472216032834571087936112875672183992483715876776705038397646185201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_476ac210ba55b009
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (16737965507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16737965507 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G016082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (16737965507 : Int) * (8522473925071074324904672297805956213161337492117259444262307886175183288755464660018440371538646484173034012284152973 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (142648874592146544573687715983814526875046806369044572977432498459014300046591788437146136922750129369555064717149966744785502311 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanH0) = N3.frac (142648874592146544573687715983814526875046806369044572977432498459014300046591788437146136922750129369555064717149966744785502311) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16737965507 : Int) * (483539572884623576103783566489031109099598919425031044446472216032834571087936112875672183992483715876776705038397646185201 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (8093468692212341907504118788086843797959040540870641894349235859791437430307014121132659595105549983604676751273812912397884471861907 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanP6) = N3.frac (8093468692212341907504118788086843797959040540870641894349235859791437430307014121132659595105549983604676751273812912397884471861907) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8093468692212341907504118788086843797959040540870641894349235859791437430307014121132659595105549983604676751273812912397884471861907 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (8093468692212341907504118788086843797959040540870641894349235859791437430307014121132659595105549983604676751273812912397884471861907 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanP6) / (13 : Rat)) = N3.frac (8093468692212341907504118788086843797959040540870641894349235859791437430307014121132659595105549983604676751273812912397884471861907) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((142648874592146544573687715983814526875046806369044572977432498459014300046591788437146136922750129369555064717149966744785502311 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (8093468692212341907504118788086843797959040540870641894349235859791437430307014121132659595105549983604676751273812912397884471861907 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (140117174952149832055588252909051966492852545452484521263872103009734055828454068419088173931345220802673943481696606905152993816158688624340222743595093 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanH0) - ((q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanP6) / (13 : Rat))) = N3.frac (140117174952149832055588252909051966492852545452484521263872103009734055828454068419088173931345220802673943481696606905152993816158688624340222743595093) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((142648874592146544573687715983814526875046806369044572977432498459014300046591788437146136922750129369555064717149966744785502311 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (8093468692212341907504118788086843797959040540870641894349235859791437430307014121132659595105549983604676751273812912397884471861907 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (140117174952149888143326289940581385496395746894312041120023051243282383668658576773749565958953080252004937563157993285562880143682171541679612746610603 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanH0) + ((q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanP6) / (13 : Rat))) = N3.frac (140117174952149888143326289940581385496395746894312041120023051243282383668658576773749565958953080252004937563157993285562880143682171541679612746610603) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((66951862029 : Int) * 274877906944 - (16737965507 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G016082P08AtanUp - q11EdgeS004G016082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((140117174952149888143326289940581385496395746894312041120023051243282383668658576773749565958953080252004937563157993285562880143682171541679612746610603 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (140117174954245276964823609133208220115679917406309466725921306732906686134072458164665918564151689908286632271041804343851152782723199774022713366099883 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanH0) + ((q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G016082P08AtanUp - q11EdgeS004G016082P08AtanDown)) = N3.frac (140117174954245276964823609133208220115679917406309466725921306732906686134072458164665918564151689908286632271041804343851152782723199774022713366099883) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G016082P08AtanSeries.lo = N3.frac (140117174952149832055588252909051966492852545452484521263872103009734055828454068419088173931345220802673943481696606905152993816158688624340222743595093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_940fd7980f380a74
  have hBridge52 : q11EdgeS004G016082P08AtanSeries.hi = N3.frac (140117174954245276964823609133208220115679917406309466725921306732906686134072458164665918564151689908286632271041804343851152782723199774022713366099883) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5c10076eb1876a0e
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (140117174952149832055588252909051966492852545452484521263872103009734055828454068419088173931345220802673943481696606905152993816158688624340222743595093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (140117174952149832055588252909051966492852545452484521263872103009734055828454068419088173931345220802673943481696606905152993816158688624340222743595093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanH0) - ((q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanP6) / (13 : Rat))) = q11EdgeS004G016082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (140117174954245276964823609133208220115679917406309466725921306732906686134072458164665918564151689908286632271041804343851152782723199774022713366099883 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (140117174954245276964823609133208220115679917406309466725921306732906686134072458164665918564151689908286632271041804343851152782723199774022713366099883 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanH0) + ((q11EdgeS004G016082P08AtanDown * q11EdgeS004G016082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G016082P08AtanUp - q11EdgeS004G016082P08AtanDown)) = q11EdgeS004G016082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2d0d72d77de0fa36 : q11EdgeS004G016082P08AtanShifted.lo = N3.frac (154751033224247281221191144064368748984988024117101709852189444860285281576592329535720909802488279899452018634456743832633588898317648601512013109855636310356100736581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G016082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_62d69695a0604e39 : q11EdgeS004G016082P08AtanShifted.hi = N3.frac (154751033224447118420549059999704328413654401087718282520418112356798198548338195779847566458989964368561686447976747671225676918980097390658987183446594380410880956859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G016082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P08AtanShifted_exact : atanS q11EdgeS004G016082P08AtanReduced = q11EdgeS004G016082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G016082P08AtanReduced q11EdgeS004G016082P08AtanRatio q11EdgeS004G016082P08AtanIndex q11EdgeS004G016082P08AtanSeries q11EdgeS004G016082P08AtanShifted
    q11EdgeS004G016082P08AtanIndex_exact q11EdgeS004G016082P08AtanRatio_exact q11EdgeS004G016082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G016082P08AtanSeries.lo = N3.frac (140117174952149832055588252909051966492852545452484521263872103009734055828454068419088173931345220802673943481696606905152993816158688624340222743595093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_940fd7980f380a74
  have hBridge9 : q11EdgeS004G016082P08AtanSeries.hi = N3.frac (140117174954245276964823609133208220115679917406309466725921306732906686134072458164665918564151689908286632271041804343851152782723199774022713366099883) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5c10076eb1876a0e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (140117174952149832055588252909051966492852545452484521263872103009734055828454068419088173931345220802673943481696606905152993816158688624340222743595093 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (154751033224247281221191144064368748984988024117101709852189444860285281576592329535720909802488279899452018634456743832633588898317648601512013109855636310356100736581 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G016082P08AtanSeries.lo) = N3.frac (154751033224247281221191144064368748984988024117101709852189444860285281576592329535720909802488279899452018634456743832633588898317648601512013109855636310356100736581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (140117174954245276964823609133208220115679917406309466725921306732906686134072458164665918564151689908286632271041804343851152782723199774022713366099883 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (154751033224447118420549059999704328413654401087718282520418112356798198548338195779847566458989964368561686447976747671225676918980097390658987183446594380410880956859 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G016082P08AtanSeries.hi) = N3.frac (154751033224447118420549059999704328413654401087718282520418112356798198548338195779847566458989964368561686447976747671225676918980097390658987183446594380410880956859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G016082P08AtanShifted.lo = N3.frac (154751033224247281221191144064368748984988024117101709852189444860285281576592329535720909802488279899452018634456743832633588898317648601512013109855636310356100736581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2d0d72d77de0fa36
  have hBridge21 : q11EdgeS004G016082P08AtanShifted.hi = N3.frac (154751033224447118420549059999704328413654401087718282520418112356798198548338195779847566458989964368561686447976747671225676918980097390658987183446594380410880956859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_62d69695a0604e39
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (154751033224247281221191144064368748984988024117101709852189444860285281576592329535720909802488279899452018634456743832633588898317648601512013109855636310356100736581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (154751033224247281221191144064368748984988024117101709852189444860285281576592329535720909802488279899452018634456743832633588898317648601512013109855636310356100736581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G016082P08AtanSeries.lo) = q11EdgeS004G016082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (154751033224447118420549059999704328413654401087718282520418112356798198548338195779847566458989964368561686447976747671225676918980097390658987183446594380410880956859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (154751033224447118420549059999704328413654401087718282520418112356798198548338195779847566458989964368561686447976747671225676918980097390658987183446594380410880956859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G016082P08AtanSeries.hi) = q11EdgeS004G016082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G016082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_883f4cda31d57d84 : q11EdgeS004G016082P08AtanPositive.lo = N3.frac (190380318998420145879632934257647404688688574259501520781389862319581618493188563674888635716923598279238115765898502763802238550721969022014959614082491257866126976581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G016082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_594572f36b6b06bc : q11EdgeS004G016082P08AtanPositive.hi = N3.frac (190380318998619983080089437407428170602218889098993352639012636092159720039078576210002205420106035423022152238891123757401314103512259696539476297552148865511702829499) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G016082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P08AtanPositive_exact : atanP q11EdgeS004G016082P08AtanMagnitude = q11EdgeS004G016082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G016082P08AtanMagnitude q11EdgeS004G016082P08AtanReduced q11EdgeS004G016082P08AtanShifted q11EdgeS004G016082P08AtanPositive
    q11EdgeS004G016082P08AtanReduced_exact q11EdgeS004G016082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P08AtanMagnitude = N3.frac (9285461459682257) (7889832714843750) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7889832714843750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7889832714843749 rfl
  have hInt7 : (1 : Int) * 7889832714843750 < (9285461459682257 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1395628744838506 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G016082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G016082P08AtanShifted.lo = N3.frac (154751033224247281221191144064368748984988024117101709852189444860285281576592329535720909802488279899452018634456743832633588898317648601512013109855636310356100736581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2d0d72d77de0fa36
  have hBridge24 : q11EdgeS004G016082P08AtanShifted.hi = N3.frac (154751033224447118420549059999704328413654401087718282520418112356798198548338195779847566458989964368561686447976747671225676918980097390658987183446594380410880956859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_62d69695a0604e39
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (154751033224447118420549059999704328413654401087718282520418112356798198548338195779847566458989964368561686447976747671225676918980097390658987183446594380410880956859 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (190380318998420145879632934257647404688688574259501520781389862319581618493188563674888635716923598279238115765898502763802238550721969022014959614082491257866126976581 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082P08AtanShifted.hi) = N3.frac (190380318998420145879632934257647404688688574259501520781389862319581618493188563674888635716923598279238115765898502763802238550721969022014959614082491257866126976581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (154751033224247281221191144064368748984988024117101709852189444860285281576592329535720909802488279899452018634456743832633588898317648601512013109855636310356100736581 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (190380318998619983080089437407428170602218889098993352639012636092159720039078576210002205420106035423022152238891123757401314103512259696539476297552148865511702829499 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082P08AtanShifted.lo) = N3.frac (190380318998619983080089437407428170602218889098993352639012636092159720039078576210002205420106035423022152238891123757401314103512259696539476297552148865511702829499) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G016082P08AtanPositive.lo = N3.frac (190380318998420145879632934257647404688688574259501520781389862319581618493188563674888635716923598279238115765898502763802238550721969022014959614082491257866126976581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_883f4cda31d57d84
  have hBridge46 : q11EdgeS004G016082P08AtanPositive.hi = N3.frac (190380318998619983080089437407428170602218889098993352639012636092159720039078576210002205420106035423022152238891123757401314103512259696539476297552148865511702829499) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_594572f36b6b06bc
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (190380318998420145879632934257647404688688574259501520781389862319581618493188563674888635716923598279238115765898502763802238550721969022014959614082491257866126976581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (190380318998420145879632934257647404688688574259501520781389862319581618493188563674888635716923598279238115765898502763802238550721969022014959614082491257866126976581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082P08AtanShifted.hi) = q11EdgeS004G016082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (190380318998619983080089437407428170602218889098993352639012636092159720039078576210002205420106035423022152238891123757401314103512259696539476297552148865511702829499 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (190380318998619983080089437407428170602218889098993352639012636092159720039078576210002205420106035423022152238891123757401314103512259696539476297552148865511702829499 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082P08AtanShifted.lo) = q11EdgeS004G016082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G016082P08AtanValue_exact : atanI q11EdgeS004G016082P08AtanArgument = q11EdgeS004G016082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G016082P08AtanArgument q11EdgeS004G016082P08AtanMagnitude q11EdgeS004G016082P08AtanPositive q11EdgeS004G016082P08AtanValue
    q11EdgeS004G016082P08AtanMagnitude_exact q11EdgeS004G016082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P08AtanArgument = N3.frac (9285461459682257) (7889832714843750) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7889832714843750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7889832714843749 rfl
  have hInt7 : (0 : Int) * 7889832714843750 ≤ (9285461459682257 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9285461459682257 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G016082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082P08AtanPositive.lo = N3.frac (190380318998420145879632934257647404688688574259501520781389862319581618493188563674888635716923598279238115765898502763802238550721969022014959614082491257866126976581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_883f4cda31d57d84
  have hBridge10 : q11EdgeS004G016082P08AtanPositive.hi = N3.frac (190380318998619983080089437407428170602218889098993352639012636092159720039078576210002205420106035423022152238891123757401314103512259696539476297552148865511702829499) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_594572f36b6b06bc
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (952702578757 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (190380318998420145879632934257647404688688574259501520781389862319581618493188563674888635716923598279238115765898502763802238550721969022014959614082491257866126976581 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 187367537339035720747820727016486101873272785832451434769919246398263518685006886545846454441450008397721405761103166439956813732623376002492769981675036313280741113856 rfl
  have hInt13 : (190380318998420145879632934257647404688688574259501520781389862319581618493188563674888635716923598279238115765898502763802238550721969022014959614082491257866126976581 : Int) * 1099511627776 < ((952702578757 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32349905550001576224966846758565736005548469380585480058910011799119090651143648389027277453073422603676100664465210635551708243116531515666356546324963686719258886143 rfl
  have hBridge14 : (rdn q11EdgeS004G016082P08AtanPositive.lo) = N3.frac (952702578757) 1099511627776 := root129_rdn_cert (952702578757 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((952702578759 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (190380318998619983080089437407428170602218889098993352639012636092159720039078576210002205420106035423022152238891123757401314103512259696539476297552148865511702829499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 187373420014127012275354220363166395885883745050324384396638851014230554492621732983131354003716680020194470044284827141707810071527821945725831141444085240030480564223 rfl
  have hInt17 : (190380318998619983080089437407428170602218889098993352639012636092159720039078576210002205420106035423022152238891123757401314103512259696539476297552148865511702829499 : Int) * 1099511627776 ≤ (952702578759 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32344022874910284697433353411885441992937510162712530432190407183152054843528801951742377890806750981203036381283549933800711904212085572433295386555914759969519435776 rfl
  have hBridge18 : (rup q11EdgeS004G016082P08AtanPositive.hi) = N3.frac (952702578759) 1099511627776 := root129_rup_cert (952702578759 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G016082P08AtanValue.lo = N3.frac (952702578757) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G016082P08AtanValue.hi = N3.frac (952702578759) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (952702578757 : Int) * 1099511627776 = (952702578757 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G016082P08AtanPositive.lo) = q11EdgeS004G016082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (952702578759 : Int) * 1099511627776 = (952702578759 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G016082P08AtanPositive.hi) = q11EdgeS004G016082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G016082P08 : EV := ⟨⟨((-133892252513 : Rat) / 1099511627776), ((-133892252507 : Rat) / 1099511627776)⟩, ⟨((134539055865 : Rat) / 1099511627776), ((269078111737 : Rat) / 2199023255552)⟩, ⟨((952702578757 : Rat) / 1099511627776), ((952702578759 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G016082P08AtU_exact : edge q11EdgeS004G016082P08U q11EdgeS004G016082Y = q11EdgeS004G016082P08 := by
  refine q11Edge082_exact q11EdgeS004G016082P08U q11EdgeS004G016082Y q11EdgeS004G016082P08LogArgument q11EdgeS004G016082P08AtanArgument q11EdgeS004G016082P08LogValue q11EdgeS004G016082P08AtanValue q11EdgeS004G016082P08
    q11EdgeS004G016082P08LogArgument_exact q11EdgeS004G016082P08AtanArgument_exact q11EdgeS004G016082P08LogValue_exact q11EdgeS004G016082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P08U = N3.frac (9285461459682257) (10781442732152500) := rfl
  have hBridge5 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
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
  have hInt17 : 0 < (10781442732152500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10781442732152499 rfl
  have hInt18 : (0 : Int) * 10781442732152500 ≤ (9285461459682257 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9285461459682257 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G016082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (8625154185722 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8625154185721 rfl
  have hInt22 : (0 : Int) * 8625154185722 ≤ (6311866171875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6311866171875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G016082P08LogValue.lo = N3.frac (134539055865) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G016082P08LogValue.hi = N3.frac (269078111737) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (134539055865 : Int) * (1099511627776 : Int) = (134539055865 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P08LogValue.lo) = N3.frac (134539055865) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (269078111737 : Int) * (2199023255552 : Int) = (269078111737 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P08LogValue.hi) = N3.frac (269078111737) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G016082P08AtanValue.lo = N3.frac (952702578757) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G016082P08AtanValue.hi = N3.frac (952702578759) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((134539055865 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-964972571911 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P08LogValue.lo) - (1 : Rat)) = N3.frac (-964972571911) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (10781442732152500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11854321648202720047267840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9285461459682257 : Int) * (-964972571911 : Int) * (11854321648202720047267840000 : Int) = (-8960215626130055770143283127 : Int) * 10781442732152500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P08LogValue.lo) - (1 : Rat))) = N3.frac (-8960215626130055770143283127) (11854321648202720047267840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6311866171875 : Int) * (952702578757 : Int) * (9483457318562176037814272 : Int) = (6013331178714386285859375 : Int) * 8625154185722 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G016082Y * q11EdgeS004G016082P08AtanValue.lo) = N3.frac (6013331178714386285859375) (9483457318562176037814272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11854321648202720047267840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11854321648202720047267840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8960215626130055770143283127 : Int) * 9483457318562176037814272 + (6013331178714386285859375 : Int) * 11854321648202720047267840000) * (11854321648202720047267840000 : Int) = (-1443551652737072912819064377 : Int) * 11854321648202720047267840000 * 9483457318562176037814272 := rfl
  have hBridge57 : ((q11EdgeS004G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P08AtanValue.lo)) = N3.frac (-1443551652737072912819064377) (11854321648202720047267840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((269078111737 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1929945143815 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1929945143815) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (10781442732152500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (4741728659281088018907136000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9285461459682257 : Int) * (-1929945143815 : Int) * (4741728659281088018907136000 : Int) = (-3584086250439022662013758091 : Int) * 10781442732152500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P08LogValue.hi) - (1 : Rat))) = N3.frac (-3584086250439022662013758091) (4741728659281088018907136000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6311866171875 : Int) * (952702578759 : Int) * (9483457318562176037814272 : Int) = (6013331178727010018203125 : Int) * 8625154185722 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G016082Y * q11EdgeS004G016082P08AtanValue.hi) = N3.frac (6013331178727010018203125) (9483457318562176037814272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4741728659281088018907136000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (4741728659281088018907136000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3584086250439022662013758091 : Int) * 9483457318562176037814272 + (6013331178727010018203125 : Int) * 4741728659281088018907136000) * (4741728659281088018907136000 : Int) = (-577420661075517652912195591 : Int) * 4741728659281088018907136000 * 9483457318562176037814272 := rfl
  have hBridge77 : ((q11EdgeS004G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P08AtanValue.hi)) = N3.frac (-577420661075517652912195591) (4741728659281088018907136000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11854321648202720047267840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-133892252513 : Int) * 11854321648202720047267840000 ≤ (-1443551652737072912819064377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11806821066945718903476584448 rfl
  have hInt80 : (-1443551652737072912819064377 : Int) * 1099511627776 < ((-133892252513 : Int)+1) * 11854321648202720047267840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47500581257001143791255551 rfl
  have hBridge81 : (rdn ((q11EdgeS004G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P08AtanValue.lo))) = N3.frac (-133892252513) 1099511627776 := root129_rdn_cert (-133892252513 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4741728659281088018907136000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-133892252507 : Int)-1) * 4741728659281088018907136000 < (-577420661075517652912195591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2247317361176570452596752383 rfl
  have hInt84 : (-577420661075517652912195591 : Int) * 1099511627776 ≤ (-133892252507 : Int) * 4741728659281088018907136000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2494411298104517566310383616 rfl
  have hBridge85 : (rup ((q11EdgeS004G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P08AtanValue.hi))) = N3.frac (-133892252507) 1099511627776 := root129_rup_cert (-133892252507 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G016082P08.g.lo = N3.frac (-133892252513) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-133892252513 : Int) * 1099511627776 = (-133892252513 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P08AtanValue.lo))) = q11EdgeS004G016082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G016082P08.g.hi = N3.frac (-133892252507) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-133892252507 : Int) * 1099511627776 = (-133892252507 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P08AtanValue.hi))) = q11EdgeS004G016082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G016082P08.l.lo = N3.frac (134539055865) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (134539055865 : Int) * 1099511627776 = (134539055865 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P08LogValue.lo) = q11EdgeS004G016082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G016082P08.l.hi = N3.frac (269078111737) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (269078111737 : Int) * 2199023255552 = (269078111737 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P08LogValue.hi) = q11EdgeS004G016082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G016082P08.a.lo = N3.frac (952702578757) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (952702578757 : Int) * 1099511627776 = (952702578757 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G016082P08AtanValue.lo = q11EdgeS004G016082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G016082P08.a.hi = N3.frac (952702578759) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (952702578759 : Int) * 1099511627776 = (952702578759 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G016082P08AtanValue.hi = q11EdgeS004G016082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G016082P08_exact : edge (q11EdgeS004G016082X - pinnedEdge 8) q11EdgeS004G016082Y = q11EdgeS004G016082P08 := by
  rw [q11EdgeS004G016082P08U_exact]
  exact q11EdgeS004G016082P08AtU_exact

end Li2Lean.P0.Q11Data
end
