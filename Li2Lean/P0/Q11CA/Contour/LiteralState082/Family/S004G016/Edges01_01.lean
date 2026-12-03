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
def q11EdgeS004G016082P01U : Rat := ((37438447700631389 : Rat) / 21562885464305000)
def q11EdgeS004G016082P01LogArgument : Rat := ((1650635207305786532116456908319321 : Rat) / 464958029546735855429133025000000)
def q11EdgeS004G016082P01AtanArgument : Rat := ((37438447700631389 : Rat) / 15779665429687500)
theorem q11EdgeS004G016082P01U_exact : q11EdgeS004G016082X - pinnedEdge 1 = q11EdgeS004G016082P01U := by
  have hBridge1 : q11EdgeS004G016082X = N3.frac (11381132437436441) (5390721366076250) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11381132437436441 : Int) * 32 - (12 : Int) * 5390721366076250) * (21562885464305000 : Int) = (37438447700631389 : Int) * 5390721366076250 * 32 := rfl
  have hBridge7 : (q11EdgeS004G016082X - pinnedEdge 1) = N3.frac (37438447700631389) (21562885464305000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G016082P01U = N3.frac (37438447700631389) (21562885464305000) := rfl
  have hInt9 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (37438447700631389 : Int) * 21562885464305000 = (37438447700631389 : Int) * 21562885464305000 := rfl
  have hBridge12 : (q11EdgeS004G016082X - pinnedEdge 1) = q11EdgeS004G016082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G016082P01LogArgument_exact : q11EdgeS004G016082P01U ^ 2 + q11EdgeS004G016082Y ^ 2 = q11EdgeS004G016082P01LogArgument := by
  have hBridge1 : q11EdgeS004G016082P01U = N3.frac (37438447700631389) (21562885464305000) := rfl
  have hInt2 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37438447700631389 : Int) * (37438447700631389 : Int) * (464958029546735855429133025000000 : Int) = (1401637366232911738110109252069321 : Int) * 21562885464305000 * 21562885464305000 := rfl
  have hBridge6 : (q11EdgeS004G016082P01U * q11EdgeS004G016082P01U) = N3.frac (1401637366232911738110109252069321) (464958029546735855429133025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P01U ^ 2) = (q11EdgeS004G016082P01U * q11EdgeS004G016082P01U) := pow_two q11EdgeS004G016082P01U
  have hBridge8 : (q11EdgeS004G016082P01U ^ 2) = N3.frac (1401637366232911738110109252069321) (464958029546735855429133025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
  have hInt10 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74393284727477736868661284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6311866171875 : Int) * (6311866171875 : Int) * (74393284727477736868661284 : Int) = (39839654571659967041015625 : Int) * 8625154185722 * 8625154185722 := rfl
  have hBridge14 : (q11EdgeS004G016082Y * q11EdgeS004G016082Y) = N3.frac (39839654571659967041015625) (74393284727477736868661284) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G016082Y ^ 2) = (q11EdgeS004G016082Y * q11EdgeS004G016082Y) := pow_two q11EdgeS004G016082Y
  have hBridge16 : (q11EdgeS004G016082Y ^ 2) = N3.frac (39839654571659967041015625) (74393284727477736868661284) := hBridge15.trans hBridge14
  have hInt17 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74393284727477736868661284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1401637366232911738110109252069321 : Int) * 74393284727477736868661284 + (39839654571659967041015625 : Int) * 464958029546735855429133025000000) * (464958029546735855429133025000000 : Int) = (1650635207305786532116456908319321 : Int) * 464958029546735855429133025000000 * 74393284727477736868661284 := rfl
  have hBridge21 : ((q11EdgeS004G016082P01U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = N3.frac (1650635207305786532116456908319321) (464958029546735855429133025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G016082P01LogArgument = N3.frac (1650635207305786532116456908319321) (464958029546735855429133025000000) := rfl
  have hInt23 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1650635207305786532116456908319321 : Int) * 464958029546735855429133025000000 = (1650635207305786532116456908319321 : Int) * 464958029546735855429133025000000 := rfl
  have hBridge26 : ((q11EdgeS004G016082P01U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = q11EdgeS004G016082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G016082P01AtanArgument_exact : q11EdgeS004G016082P01U / q11EdgeS004G016082Y = q11EdgeS004G016082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G016082P01U = N3.frac (37438447700631389) (21562885464305000) := rfl
  have hBridge2 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
  have hInt3 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15779665429687500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6311866171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (37438447700631389 : Int) * 8625154185722 * (15779665429687500 : Int) = (37438447700631389 : Int) * 21562885464305000 * (6311866171875 : Int) := rfl
  have hBridge8 : (q11EdgeS004G016082P01U / q11EdgeS004G016082Y) = N3.frac (37438447700631389) (15779665429687500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G016082P01AtanArgument = N3.frac (37438447700631389) (15779665429687500) := rfl
  have hInt10 : (15779665429687500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15779665429687500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (37438447700631389 : Int) * 15779665429687500 = (37438447700631389 : Int) * 15779665429687500 := rfl
  have hBridge13 : (q11EdgeS004G016082P01U / q11EdgeS004G016082Y) = q11EdgeS004G016082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G016082P01LogK : Int := 2
def q11EdgeS004G016082P01LogDown : Rat := ((487918394865 : Rat) / 549755813888)
def q11EdgeS004G016082P01LogUp : Rat := ((975836789731 : Rat) / 1099511627776)
def q11EdgeS004G016082P01LogY : Rat := ((-61837419023 : Rat) / 1037674208753)
theorem q11EdgeS004G016082P01LogK_exact : logRed q11EdgeS004G016082P01LogArgument = q11EdgeS004G016082P01LogK := by
  have hBridge1 : q11EdgeS004G016082P01LogArgument = N3.frac (1650635207305786532116456908319321) (464958029546735855429133025000000) := rfl
  have hInt2 : (464958029546735855429133025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-166879913671417250180675358064919 : Int) * 1650635207305786532116456908319321 + (592435969256669372147337541910844 : Int) * 464958029546735855429133025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G016082P01LogArgument.num = (1650635207305786532116456908319321 : Int) ∧ q11EdgeS004G016082P01LogArgument.den = (464958029546735855429133025000000 : Nat) := N3.canonical hInt2 (-166879913671417250180675358064919) (592435969256669372147337541910844) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 110 ≤ 1650635207305786532116456908319321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1650635207305786532116456908319321 : Nat) < 2 ^ (110 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1650635207305786532116456908319321 = 110 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 464958029546735855429133025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (464958029546735855429133025000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 464958029546735855429133025000000 = 108 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1859832118186943421716532100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1650635207305786532116456908319321 : Int) * 1 * (1859832118186943421716532100000000 : Int) = (1650635207305786532116456908319321 : Int) * 464958029546735855429133025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G016082P01LogArgument / pow2z (2 : Int)) = N3.frac (1650635207305786532116456908319321) (1859832118186943421716532100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1859832118186943421716532100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1859832118186943421716532099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1650635207305786532116456908319321 : Int) * 3 ≤ (4 : Int) * 1859832118186943421716532100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2487422850830414090516757675042037 rfl
  have hBridge42 : (q11EdgeS004G016082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1859832118186943421716532100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1859832118186943421716532099999999 rfl
  have hInt45 : (2 : Int) * 1859832118186943421716532100000000 ≤ (1650635207305786532116456908319321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1232241385543472752916306524957963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G016082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (110 : Int) - 108 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G016082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G016082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1650635207305786532116456908319321 : Int) - (Nat.log2 464958029546735855429133025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G016082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G016082P01LogDown_exact : rdn (q11EdgeS004G016082P01LogArgument / pow2z q11EdgeS004G016082P01LogK) = q11EdgeS004G016082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G016082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G016082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P01LogArgument = N3.frac (1650635207305786532116456908319321) (464958029546735855429133025000000) := rfl
  have hInt10 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1859832118186943421716532100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1650635207305786532116456908319321 : Int) * 1 * (1859832118186943421716532100000000 : Int) = (1650635207305786532116456908319321 : Int) * 464958029546735855429133025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P01LogArgument / pow2z q11EdgeS004G016082P01LogK) = N3.frac (1650635207305786532116456908319321) (1859832118186943421716532100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1859832118186943421716532100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (975836789730 : Int) * 1859832118186943421716532100000000 ≤ (1650635207305786532116456908319321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 867740662341387131441696101060096 rfl
  have hInt18 : (1650635207305786532116456908319321 : Int) * 1099511627776 < ((975836789730 : Int)+1) * 1859832118186943421716532100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 992091455845556290274835998939903 rfl
  have hBridge19 : (rdn (q11EdgeS004G016082P01LogArgument / pow2z q11EdgeS004G016082P01LogK)) = N3.frac (975836789730) 1099511627776 := root129_rdn_cert (975836789730 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082P01LogDown = N3.frac (487918394865) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (975836789730 : Int) * 549755813888 = (487918394865 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G016082P01LogArgument / pow2z q11EdgeS004G016082P01LogK)) = q11EdgeS004G016082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082P01LogUp_exact : rup (q11EdgeS004G016082P01LogArgument / pow2z q11EdgeS004G016082P01LogK) = q11EdgeS004G016082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G016082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G016082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P01LogArgument = N3.frac (1650635207305786532116456908319321) (464958029546735855429133025000000) := rfl
  have hInt10 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1859832118186943421716532100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1650635207305786532116456908319321 : Int) * 1 * (1859832118186943421716532100000000 : Int) = (1650635207305786532116456908319321 : Int) * 464958029546735855429133025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P01LogArgument / pow2z q11EdgeS004G016082P01LogK) = N3.frac (1650635207305786532116456908319321) (1859832118186943421716532100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1859832118186943421716532100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((975836789731 : Int)-1) * 1859832118186943421716532100000000 < (1650635207305786532116456908319321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 867740662341387131441696101060095 rfl
  have hInt18 : (1650635207305786532116456908319321 : Int) * 1099511627776 ≤ (975836789731 : Int) * 1859832118186943421716532100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 992091455845556290274835998939904 rfl
  have hBridge19 : (rup (q11EdgeS004G016082P01LogArgument / pow2z q11EdgeS004G016082P01LogK)) = N3.frac (975836789731) 1099511627776 := root129_rup_cert (975836789731 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082P01LogUp = N3.frac (975836789731) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (975836789731 : Int) * 1099511627776 = (975836789731 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G016082P01LogArgument / pow2z q11EdgeS004G016082P01LogK)) = q11EdgeS004G016082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082P01LogY_exact : logCoordinate q11EdgeS004G016082P01LogDown = q11EdgeS004G016082P01LogY := by
  have hBridge1 : q11EdgeS004G016082P01LogDown = N3.frac (487918394865) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((487918394865 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-61837419023 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G016082P01LogDown - (1 : Rat)) = N3.frac (-61837419023) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((487918394865 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1037674208753 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G016082P01LogDown + (1 : Rat)) = N3.frac (1037674208753) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-61837419023 : Int) * 549755813888 * (1037674208753 : Int) = (-61837419023 : Int) * 549755813888 * (1037674208753 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G016082P01LogDown - (1 : Rat)) / (q11EdgeS004G016082P01LogDown + (1 : Rat))) = N3.frac (-61837419023) (1037674208753) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G016082P01LogDown = ((q11EdgeS004G016082P01LogDown - (1 : Rat)) / (q11EdgeS004G016082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G016082P01LogDown = N3.frac (-61837419023) (1037674208753) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G016082P01LogY = N3.frac (-61837419023) (1037674208753) := rfl
  have hInt23 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-61837419023 : Int) * 1037674208753 = (-61837419023 : Int) * 1037674208753 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G016082P01LogDown = q11EdgeS004G016082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G016082P01LogH0 : Rat := ((717348695020774708814874738988326279551960307252628991836053703920695158358173554956505217243831404000416740064778070203316 : Rat) / 716498728988854822599416900794110001624016921286696806792602668918794494461050831308107234120967256748737144269101111354255)
def q11EdgeS004G016082P01LogH1 : Rat := ((222279218182332401632853534365609203746933565212256654046974921639047861204138132491102315448352709 : Rat) / 665416214404923260145511394272492873276708076055558092345719277763563166392875206181789628460547695)
def q11EdgeS004G016082P01LogH2 : Rat := ((123909502108573875427775773914817285976448728688421199605397718559118059936 : Rat) / 617975608997718472447705288819499253978372830196281735187943128477142635855)
def q11EdgeS004G016082P01LogH3 : Rat := ((16443059293864875924426113463132552797778331829657 : Rat) / 114783452837146698855452309458396502310884349338019)
def q11EdgeS004G016082P01LogH4 : Rat := ((11878860196145645580435860 : Rat) / 106600008587605297559685891)
def q11EdgeS004G016082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082P01LogP1 : Rat := ((3823866391426082274529 : Rat) / 1076767763511164621815009)
def q11EdgeS004G016082P01LogP2 : Rat := ((14621954179477928259926103014345806122171841 : Rat) / 1159428816536835341974265752105015174857417670081)
def q11EdgeS004G016082P01LogP3 : Rat := ((55912399163877787294291311026902719976186566915982862270675337889 : Rat) / 1248435573732764590803445027918180311067419858982387343814026522176045729)
def q11EdgeS004G016082P01LogP4 : Rat := ((213801544026752054276205775825232306242888223213169724916035208226189074223650733329281 : Rat) / 1344275180616006586152548271257561360154965810213248671405493490431440740187626679155130562546561)
def q11EdgeS004G016082P01LogP5 : Rat := ((817548538638901033413721746088515123377261822548327840162117142928756652000883228751163061397889877196183649 : Rat) / 1447472179775464288079630102614363639644478628862013751096167007916756554466769356177994412365590417674216453068891134049)
def q11EdgeS004G016082P01LogP6 : Rat := ((3126196380260801487727021577211555882430033829582755578756887239412064697363087903623612577663285545084183766031655177324318976321 : Rat) / 1558591381761457093124562793141409101115076917817738171090916350194990753790379738157229130973942080759547500268124426723644363012641174699141441)
theorem q11EdgeS004G016082P01LogH6_exact : hsum (q11EdgeS004G016082P01LogY ^ 2) 6 0 = q11EdgeS004G016082P01LogH6 := by
  have hBridge1 : q11EdgeS004G016082P01LogY = N3.frac (-61837419023) (1037674208753) := rfl
  have hInt2 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-61837419023 : Int) * (-61837419023 : Int) * (1076767763511164621815009 : Int) = (3823866391426082274529 : Int) * 1037674208753 * 1037674208753 := rfl
  have hBridge6 : (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogY) = N3.frac (3823866391426082274529) (1076767763511164621815009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P01LogY ^ 2) = (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogY) := pow_two q11EdgeS004G016082P01LogY
  have hBridge8 : (q11EdgeS004G016082P01LogY ^ 2) = N3.frac (3823866391426082274529) (1076767763511164621815009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G016082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G016082P01LogH5_exact : hsum (q11EdgeS004G016082P01LogY ^ 2) 5 1 = q11EdgeS004G016082P01LogH5 := by
  have hBridge1 : q11EdgeS004G016082P01LogY = N3.frac (-61837419023) (1037674208753) := rfl
  have hInt2 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-61837419023 : Int) * (-61837419023 : Int) * (1076767763511164621815009 : Int) = (3823866391426082274529 : Int) * 1037674208753 * 1037674208753 := rfl
  have hBridge6 : (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogY) = N3.frac (3823866391426082274529) (1076767763511164621815009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P01LogY ^ 2) = (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogY) := pow_two q11EdgeS004G016082P01LogY
  have hBridge8 : (q11EdgeS004G016082P01LogY ^ 2) = N3.frac (3823866391426082274529) (1076767763511164621815009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3823866391426082274529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1076767763511164621815009 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G016082P01LogY ^ 2) * q11EdgeS004G016082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082P01LogY ^ 2) * q11EdgeS004G016082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082P01LogY ^ 2) * q11EdgeS004G016082P01LogH6)) = q11EdgeS004G016082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P01LogY ^ 2) 5 0 q11EdgeS004G016082P01LogH6 q11EdgeS004G016082P01LogH5 q11EdgeS004G016082P01LogH6_exact hBridge32
theorem q11EdgeS004G016082P01LogH4_exact : hsum (q11EdgeS004G016082P01LogY ^ 2) 4 2 = q11EdgeS004G016082P01LogH4 := by
  have hBridge1 : q11EdgeS004G016082P01LogY = N3.frac (-61837419023) (1037674208753) := rfl
  have hInt2 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-61837419023 : Int) * (-61837419023 : Int) * (1076767763511164621815009 : Int) = (3823866391426082274529 : Int) * 1037674208753 * 1037674208753 := rfl
  have hBridge6 : (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogY) = N3.frac (3823866391426082274529) (1076767763511164621815009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P01LogY ^ 2) = (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogY) := pow_two q11EdgeS004G016082P01LogY
  have hBridge8 : (q11EdgeS004G016082P01LogY ^ 2) = N3.frac (3823866391426082274529) (1076767763511164621815009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P01LogH4 = N3.frac (11878860196145645580435860) (106600008587605297559685891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11844445398622810839965099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3823866391426082274529 : Int) * (1 : Int) * (11844445398622810839965099 : Int) = (3823866391426082274529 : Int) * 1076767763511164621815009 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G016082P01LogY ^ 2) * q11EdgeS004G016082P01LogH5) = N3.frac (3823866391426082274529) (11844445398622810839965099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11844445398622810839965099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (106600008587605297559685891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11844445398622810839965099 + (3823866391426082274529 : Int) * 9) * (106600008587605297559685891 : Int) = (11878860196145645580435860 : Int) * 9 * 11844445398622810839965099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082P01LogY ^ 2) * q11EdgeS004G016082P01LogH5)) = N3.frac (11878860196145645580435860) (106600008587605297559685891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106600008587605297559685891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (106600008587605297559685891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11878860196145645580435860 : Int) * 106600008587605297559685891 = (11878860196145645580435860 : Int) * 106600008587605297559685891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082P01LogY ^ 2) * q11EdgeS004G016082P01LogH5)) = q11EdgeS004G016082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P01LogY ^ 2) 4 1 q11EdgeS004G016082P01LogH5 q11EdgeS004G016082P01LogH4 q11EdgeS004G016082P01LogH5_exact hBridge32
theorem q11EdgeS004G016082P01LogH3_exact : hsum (q11EdgeS004G016082P01LogY ^ 2) 3 3 = q11EdgeS004G016082P01LogH3 := by
  have hBridge1 : q11EdgeS004G016082P01LogY = N3.frac (-61837419023) (1037674208753) := rfl
  have hInt2 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-61837419023 : Int) * (-61837419023 : Int) * (1076767763511164621815009 : Int) = (3823866391426082274529 : Int) * 1037674208753 * 1037674208753 := rfl
  have hBridge6 : (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogY) = N3.frac (3823866391426082274529) (1076767763511164621815009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P01LogY ^ 2) = (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogY) := pow_two q11EdgeS004G016082P01LogY
  have hBridge8 : (q11EdgeS004G016082P01LogY ^ 2) = N3.frac (3823866391426082274529) (1076767763511164621815009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P01LogH3 = N3.frac (16443059293864875924426113463132552797778331829657) (114783452837146698855452309458396502310884349338019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P01LogH4 = N3.frac (11878860196145645580435860) (106600008587605297559685891) := rfl
  have hInt19 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (106600008587605297559685891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (114783452837146698855452309458396502310884349338019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3823866391426082274529 : Int) * (11878860196145645580435860 : Int) * (114783452837146698855452309458396502310884349338019 : Int) = (45423174272490373647212111933052467651996209940 : Int) * 1076767763511164621815009 * 106600008587605297559685891 := rfl
  have hBridge23 : ((q11EdgeS004G016082P01LogY ^ 2) * q11EdgeS004G016082P01LogH4) = N3.frac (45423174272490373647212111933052467651996209940) (114783452837146698855452309458396502310884349338019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (114783452837146698855452309458396502310884349338019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (114783452837146698855452309458396502310884349338019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 114783452837146698855452309458396502310884349338019 + (45423174272490373647212111933052467651996209940 : Int) * 7) * (114783452837146698855452309458396502310884349338019 : Int) = (16443059293864875924426113463132552797778331829657 : Int) * 7 * 114783452837146698855452309458396502310884349338019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082P01LogY ^ 2) * q11EdgeS004G016082P01LogH4)) = N3.frac (16443059293864875924426113463132552797778331829657) (114783452837146698855452309458396502310884349338019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114783452837146698855452309458396502310884349338019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114783452837146698855452309458396502310884349338019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16443059293864875924426113463132552797778331829657 : Int) * 114783452837146698855452309458396502310884349338019 = (16443059293864875924426113463132552797778331829657 : Int) * 114783452837146698855452309458396502310884349338019 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082P01LogY ^ 2) * q11EdgeS004G016082P01LogH4)) = q11EdgeS004G016082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P01LogY ^ 2) 3 2 q11EdgeS004G016082P01LogH4 q11EdgeS004G016082P01LogH3 q11EdgeS004G016082P01LogH4_exact hBridge32
theorem q11EdgeS004G016082P01LogH2_exact : hsum (q11EdgeS004G016082P01LogY ^ 2) 2 4 = q11EdgeS004G016082P01LogH2 := by
  have hBridge1 : q11EdgeS004G016082P01LogY = N3.frac (-61837419023) (1037674208753) := rfl
  have hInt2 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-61837419023 : Int) * (-61837419023 : Int) * (1076767763511164621815009 : Int) = (3823866391426082274529 : Int) * 1037674208753 * 1037674208753 := rfl
  have hBridge6 : (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogY) = N3.frac (3823866391426082274529) (1076767763511164621815009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P01LogY ^ 2) = (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogY) := pow_two q11EdgeS004G016082P01LogY
  have hBridge8 : (q11EdgeS004G016082P01LogY ^ 2) = N3.frac (3823866391426082274529) (1076767763511164621815009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P01LogH2 = N3.frac (123909502108573875427775773914817285976448728688421199605397718559118059936) (617975608997718472447705288819499253978372830196281735187943128477142635855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P01LogH3 = N3.frac (16443059293864875924426113463132552797778331829657) (114783452837146698855452309458396502310884349338019) := rfl
  have hInt19 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (114783452837146698855452309458396502310884349338019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (123595121799543694489541057763899850795674566039256347037588625695428527171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3823866391426082274529 : Int) * (16443059293864875924426113463132552797778331829657 : Int) * (123595121799543694489541057763899850795674566039256347037588625695428527171 : Int) = (62876061806036187646943230183487036154832529832970513561818572737906553 : Int) * 1076767763511164621815009 * 114783452837146698855452309458396502310884349338019 := rfl
  have hBridge23 : ((q11EdgeS004G016082P01LogY ^ 2) * q11EdgeS004G016082P01LogH3) = N3.frac (62876061806036187646943230183487036154832529832970513561818572737906553) (123595121799543694489541057763899850795674566039256347037588625695428527171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (123595121799543694489541057763899850795674566039256347037588625695428527171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (617975608997718472447705288819499253978372830196281735187943128477142635855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 123595121799543694489541057763899850795674566039256347037588625695428527171 + (62876061806036187646943230183487036154832529832970513561818572737906553 : Int) * 5) * (617975608997718472447705288819499253978372830196281735187943128477142635855 : Int) = (123909502108573875427775773914817285976448728688421199605397718559118059936 : Int) * 5 * 123595121799543694489541057763899850795674566039256347037588625695428527171 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082P01LogY ^ 2) * q11EdgeS004G016082P01LogH3)) = N3.frac (123909502108573875427775773914817285976448728688421199605397718559118059936) (617975608997718472447705288819499253978372830196281735187943128477142635855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (617975608997718472447705288819499253978372830196281735187943128477142635855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (617975608997718472447705288819499253978372830196281735187943128477142635855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (123909502108573875427775773914817285976448728688421199605397718559118059936 : Int) * 617975608997718472447705288819499253978372830196281735187943128477142635855 = (123909502108573875427775773914817285976448728688421199605397718559118059936 : Int) * 617975608997718472447705288819499253978372830196281735187943128477142635855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082P01LogY ^ 2) * q11EdgeS004G016082P01LogH3)) = q11EdgeS004G016082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P01LogY ^ 2) 2 3 q11EdgeS004G016082P01LogH3 q11EdgeS004G016082P01LogH2 q11EdgeS004G016082P01LogH3_exact hBridge32
theorem q11EdgeS004G016082P01LogH1_exact : hsum (q11EdgeS004G016082P01LogY ^ 2) 1 5 = q11EdgeS004G016082P01LogH1 := by
  have hBridge1 : q11EdgeS004G016082P01LogY = N3.frac (-61837419023) (1037674208753) := rfl
  have hInt2 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-61837419023 : Int) * (-61837419023 : Int) * (1076767763511164621815009 : Int) = (3823866391426082274529 : Int) * 1037674208753 * 1037674208753 := rfl
  have hBridge6 : (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogY) = N3.frac (3823866391426082274529) (1076767763511164621815009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P01LogY ^ 2) = (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogY) := pow_two q11EdgeS004G016082P01LogY
  have hBridge8 : (q11EdgeS004G016082P01LogY ^ 2) = N3.frac (3823866391426082274529) (1076767763511164621815009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P01LogH1 = N3.frac (222279218182332401632853534365609203746933565212256654046974921639047861204138132491102315448352709) (665416214404923260145511394272492873276708076055558092345719277763563166392875206181789628460547695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P01LogH2 = N3.frac (123909502108573875427775773914817285976448728688421199605397718559118059936) (617975608997718472447705288819499253978372830196281735187943128477142635855) := rfl
  have hInt19 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (617975608997718472447705288819499253978372830196281735187943128477142635855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (665416214404923260145511394272492873276708076055558092345719277763563166392875206181789628460547695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3823866391426082274529 : Int) * (123909502108573875427775773914817285976448728688421199605397718559118059936 : Int) * (665416214404923260145511394272492873276708076055558092345719277763563166392875206181789628460547695 : Int) = (473813380691314917683069608111579321364206527070623265068495717860139073179730430505772628170144 : Int) * 1076767763511164621815009 * 617975608997718472447705288819499253978372830196281735187943128477142635855 := rfl
  have hBridge23 : ((q11EdgeS004G016082P01LogY ^ 2) * q11EdgeS004G016082P01LogH2) = N3.frac (473813380691314917683069608111579321364206527070623265068495717860139073179730430505772628170144) (665416214404923260145511394272492873276708076055558092345719277763563166392875206181789628460547695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (665416214404923260145511394272492873276708076055558092345719277763563166392875206181789628460547695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (665416214404923260145511394272492873276708076055558092345719277763563166392875206181789628460547695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 665416214404923260145511394272492873276708076055558092345719277763563166392875206181789628460547695 + (473813380691314917683069608111579321364206527070623265068495717860139073179730430505772628170144 : Int) * 3) * (665416214404923260145511394272492873276708076055558092345719277763563166392875206181789628460547695 : Int) = (222279218182332401632853534365609203746933565212256654046974921639047861204138132491102315448352709 : Int) * 3 * 665416214404923260145511394272492873276708076055558092345719277763563166392875206181789628460547695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082P01LogY ^ 2) * q11EdgeS004G016082P01LogH2)) = N3.frac (222279218182332401632853534365609203746933565212256654046974921639047861204138132491102315448352709) (665416214404923260145511394272492873276708076055558092345719277763563166392875206181789628460547695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (665416214404923260145511394272492873276708076055558092345719277763563166392875206181789628460547695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (665416214404923260145511394272492873276708076055558092345719277763563166392875206181789628460547695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (222279218182332401632853534365609203746933565212256654046974921639047861204138132491102315448352709 : Int) * 665416214404923260145511394272492873276708076055558092345719277763563166392875206181789628460547695 = (222279218182332401632853534365609203746933565212256654046974921639047861204138132491102315448352709 : Int) * 665416214404923260145511394272492873276708076055558092345719277763563166392875206181789628460547695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082P01LogY ^ 2) * q11EdgeS004G016082P01LogH2)) = q11EdgeS004G016082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P01LogY ^ 2) 1 4 q11EdgeS004G016082P01LogH2 q11EdgeS004G016082P01LogH1 q11EdgeS004G016082P01LogH2_exact hBridge32
theorem q11EdgeS004G016082P01LogH0_exact : hsum (q11EdgeS004G016082P01LogY ^ 2) 0 6 = q11EdgeS004G016082P01LogH0 := by
  have hBridge1 : q11EdgeS004G016082P01LogY = N3.frac (-61837419023) (1037674208753) := rfl
  have hInt2 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-61837419023 : Int) * (-61837419023 : Int) * (1076767763511164621815009 : Int) = (3823866391426082274529 : Int) * 1037674208753 * 1037674208753 := rfl
  have hBridge6 : (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogY) = N3.frac (3823866391426082274529) (1076767763511164621815009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P01LogY ^ 2) = (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogY) := pow_two q11EdgeS004G016082P01LogY
  have hBridge8 : (q11EdgeS004G016082P01LogY ^ 2) = N3.frac (3823866391426082274529) (1076767763511164621815009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P01LogH0 = N3.frac (717348695020774708814874738988326279551960307252628991836053703920695158358173554956505217243831404000416740064778070203316) (716498728988854822599416900794110001624016921286696806792602668918794494461050831308107234120967256748737144269101111354255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P01LogH1 = N3.frac (222279218182332401632853534365609203746933565212256654046974921639047861204138132491102315448352709) (665416214404923260145511394272492873276708076055558092345719277763563166392875206181789628460547695) := rfl
  have hInt19 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (665416214404923260145511394272492873276708076055558092345719277763563166392875206181789628460547695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (716498728988854822599416900794110001624016921286696806792602668918794494461050831308107234120967256748737144269101111354255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3823866391426082274529 : Int) * (222279218182332401632853534365609203746933565212256654046974921639047861204138132491102315448352709 : Int) * (716498728988854822599416900794110001624016921286696806792602668918794494461050831308107234120967256748737144269101111354255 : Int) = (849966031919886215457838194216277927943385965932185043451035001900663897122723648397983122864147251679595795676958849061 : Int) * 1076767763511164621815009 * 665416214404923260145511394272492873276708076055558092345719277763563166392875206181789628460547695 := rfl
  have hBridge23 : ((q11EdgeS004G016082P01LogY ^ 2) * q11EdgeS004G016082P01LogH1) = N3.frac (849966031919886215457838194216277927943385965932185043451035001900663897122723648397983122864147251679595795676958849061) (716498728988854822599416900794110001624016921286696806792602668918794494461050831308107234120967256748737144269101111354255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (716498728988854822599416900794110001624016921286696806792602668918794494461050831308107234120967256748737144269101111354255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (716498728988854822599416900794110001624016921286696806792602668918794494461050831308107234120967256748737144269101111354255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 716498728988854822599416900794110001624016921286696806792602668918794494461050831308107234120967256748737144269101111354255 + (849966031919886215457838194216277927943385965932185043451035001900663897122723648397983122864147251679595795676958849061 : Int) * 1) * (716498728988854822599416900794110001624016921286696806792602668918794494461050831308107234120967256748737144269101111354255 : Int) = (717348695020774708814874738988326279551960307252628991836053703920695158358173554956505217243831404000416740064778070203316 : Int) * 1 * 716498728988854822599416900794110001624016921286696806792602668918794494461050831308107234120967256748737144269101111354255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082P01LogY ^ 2) * q11EdgeS004G016082P01LogH1)) = N3.frac (717348695020774708814874738988326279551960307252628991836053703920695158358173554956505217243831404000416740064778070203316) (716498728988854822599416900794110001624016921286696806792602668918794494461050831308107234120967256748737144269101111354255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (716498728988854822599416900794110001624016921286696806792602668918794494461050831308107234120967256748737144269101111354255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (716498728988854822599416900794110001624016921286696806792602668918794494461050831308107234120967256748737144269101111354255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (717348695020774708814874738988326279551960307252628991836053703920695158358173554956505217243831404000416740064778070203316 : Int) * 716498728988854822599416900794110001624016921286696806792602668918794494461050831308107234120967256748737144269101111354255 = (717348695020774708814874738988326279551960307252628991836053703920695158358173554956505217243831404000416740064778070203316 : Int) * 716498728988854822599416900794110001624016921286696806792602668918794494461050831308107234120967256748737144269101111354255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082P01LogY ^ 2) * q11EdgeS004G016082P01LogH1)) = q11EdgeS004G016082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P01LogY ^ 2) 0 5 q11EdgeS004G016082P01LogH1 q11EdgeS004G016082P01LogH0 q11EdgeS004G016082P01LogH1_exact hBridge32
theorem q11EdgeS004G016082P01LogP0_exact : (q11EdgeS004G016082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G016082P01LogP0 := by
  have hBridge1 : q11EdgeS004G016082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G016082P01LogP1_exact : (q11EdgeS004G016082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G016082P01LogP1 := by
  have hBridge1 : q11EdgeS004G016082P01LogP1 = N3.frac (3823866391426082274529) (1076767763511164621815009) := rfl
  have hBridge2 : q11EdgeS004G016082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082P01LogY = N3.frac (-61837419023) (1037674208753) := rfl
  have hInt4 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-61837419023 : Int) * (-61837419023 : Int) * (1076767763511164621815009 : Int) = (3823866391426082274529 : Int) * 1037674208753 * 1037674208753 := rfl
  have hBridge8 : (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogY) = N3.frac (3823866391426082274529) (1076767763511164621815009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P01LogY ^ 2) = (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogY) := pow_two q11EdgeS004G016082P01LogY
  have hBridge10 : (q11EdgeS004G016082P01LogY ^ 2) = N3.frac (3823866391426082274529) (1076767763511164621815009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3823866391426082274529 : Int) * (1076767763511164621815009 : Int) = (3823866391426082274529 : Int) * 1 * 1076767763511164621815009 := rfl
  have hBridge15 : (q11EdgeS004G016082P01LogP0 * (q11EdgeS004G016082P01LogY ^ 2)) = N3.frac (3823866391426082274529) (1076767763511164621815009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3823866391426082274529 : Int) * 1076767763511164621815009 = (3823866391426082274529 : Int) * 1076767763511164621815009 := rfl
  have hBridge19 : (q11EdgeS004G016082P01LogP0 * (q11EdgeS004G016082P01LogY ^ 2)) = q11EdgeS004G016082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P01LogY ^ 2) 0 q11EdgeS004G016082P01LogP0 q11EdgeS004G016082P01LogP1 q11EdgeS004G016082P01LogP0_exact hBridge19
theorem q11EdgeS004G016082P01LogP2_exact : (q11EdgeS004G016082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G016082P01LogP2 := by
  have hBridge1 : q11EdgeS004G016082P01LogP2 = N3.frac (14621954179477928259926103014345806122171841) (1159428816536835341974265752105015174857417670081) := rfl
  have hBridge2 : q11EdgeS004G016082P01LogP1 = N3.frac (3823866391426082274529) (1076767763511164621815009) := rfl
  have hBridge3 : q11EdgeS004G016082P01LogY = N3.frac (-61837419023) (1037674208753) := rfl
  have hInt4 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-61837419023 : Int) * (-61837419023 : Int) * (1076767763511164621815009 : Int) = (3823866391426082274529 : Int) * 1037674208753 * 1037674208753 := rfl
  have hBridge8 : (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogY) = N3.frac (3823866391426082274529) (1076767763511164621815009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P01LogY ^ 2) = (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogY) := pow_two q11EdgeS004G016082P01LogY
  have hBridge10 : (q11EdgeS004G016082P01LogY ^ 2) = N3.frac (3823866391426082274529) (1076767763511164621815009) := hBridge9.trans hBridge8
  have hInt11 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1159428816536835341974265752105015174857417670081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3823866391426082274529 : Int) * (3823866391426082274529 : Int) * (1159428816536835341974265752105015174857417670081 : Int) = (14621954179477928259926103014345806122171841 : Int) * 1076767763511164621815009 * 1076767763511164621815009 := rfl
  have hBridge15 : (q11EdgeS004G016082P01LogP1 * (q11EdgeS004G016082P01LogY ^ 2)) = N3.frac (14621954179477928259926103014345806122171841) (1159428816536835341974265752105015174857417670081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1159428816536835341974265752105015174857417670081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1159428816536835341974265752105015174857417670081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14621954179477928259926103014345806122171841 : Int) * 1159428816536835341974265752105015174857417670081 = (14621954179477928259926103014345806122171841 : Int) * 1159428816536835341974265752105015174857417670081 := rfl
  have hBridge19 : (q11EdgeS004G016082P01LogP1 * (q11EdgeS004G016082P01LogY ^ 2)) = q11EdgeS004G016082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P01LogY ^ 2) 1 q11EdgeS004G016082P01LogP1 q11EdgeS004G016082P01LogP2 q11EdgeS004G016082P01LogP1_exact hBridge19
theorem q11EdgeS004G016082P01LogP3_exact : (q11EdgeS004G016082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G016082P01LogP3 := by
  have hBridge1 : q11EdgeS004G016082P01LogP3 = N3.frac (55912399163877787294291311026902719976186566915982862270675337889) (1248435573732764590803445027918180311067419858982387343814026522176045729) := rfl
  have hBridge2 : q11EdgeS004G016082P01LogP2 = N3.frac (14621954179477928259926103014345806122171841) (1159428816536835341974265752105015174857417670081) := rfl
  have hBridge3 : q11EdgeS004G016082P01LogY = N3.frac (-61837419023) (1037674208753) := rfl
  have hInt4 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-61837419023 : Int) * (-61837419023 : Int) * (1076767763511164621815009 : Int) = (3823866391426082274529 : Int) * 1037674208753 * 1037674208753 := rfl
  have hBridge8 : (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogY) = N3.frac (3823866391426082274529) (1076767763511164621815009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P01LogY ^ 2) = (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogY) := pow_two q11EdgeS004G016082P01LogY
  have hBridge10 : (q11EdgeS004G016082P01LogY ^ 2) = N3.frac (3823866391426082274529) (1076767763511164621815009) := hBridge9.trans hBridge8
  have hInt11 : (1159428816536835341974265752105015174857417670081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1248435573732764590803445027918180311067419858982387343814026522176045729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14621954179477928259926103014345806122171841 : Int) * (3823866391426082274529 : Int) * (1248435573732764590803445027918180311067419858982387343814026522176045729 : Int) = (55912399163877787294291311026902719976186566915982862270675337889 : Int) * 1159428816536835341974265752105015174857417670081 * 1076767763511164621815009 := rfl
  have hBridge15 : (q11EdgeS004G016082P01LogP2 * (q11EdgeS004G016082P01LogY ^ 2)) = N3.frac (55912399163877787294291311026902719976186566915982862270675337889) (1248435573732764590803445027918180311067419858982387343814026522176045729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1248435573732764590803445027918180311067419858982387343814026522176045729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1248435573732764590803445027918180311067419858982387343814026522176045729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55912399163877787294291311026902719976186566915982862270675337889 : Int) * 1248435573732764590803445027918180311067419858982387343814026522176045729 = (55912399163877787294291311026902719976186566915982862270675337889 : Int) * 1248435573732764590803445027918180311067419858982387343814026522176045729 := rfl
  have hBridge19 : (q11EdgeS004G016082P01LogP2 * (q11EdgeS004G016082P01LogY ^ 2)) = q11EdgeS004G016082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P01LogY ^ 2) 2 q11EdgeS004G016082P01LogP2 q11EdgeS004G016082P01LogP3 q11EdgeS004G016082P01LogP2_exact hBridge19
theorem q11EdgeS004G016082P01LogP4_exact : (q11EdgeS004G016082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G016082P01LogP4 := by
  have hBridge1 : q11EdgeS004G016082P01LogP4 = N3.frac (213801544026752054276205775825232306242888223213169724916035208226189074223650733329281) (1344275180616006586152548271257561360154965810213248671405493490431440740187626679155130562546561) := rfl
  have hBridge2 : q11EdgeS004G016082P01LogP3 = N3.frac (55912399163877787294291311026902719976186566915982862270675337889) (1248435573732764590803445027918180311067419858982387343814026522176045729) := rfl
  have hBridge3 : q11EdgeS004G016082P01LogY = N3.frac (-61837419023) (1037674208753) := rfl
  have hInt4 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-61837419023 : Int) * (-61837419023 : Int) * (1076767763511164621815009 : Int) = (3823866391426082274529 : Int) * 1037674208753 * 1037674208753 := rfl
  have hBridge8 : (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogY) = N3.frac (3823866391426082274529) (1076767763511164621815009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P01LogY ^ 2) = (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogY) := pow_two q11EdgeS004G016082P01LogY
  have hBridge10 : (q11EdgeS004G016082P01LogY ^ 2) = N3.frac (3823866391426082274529) (1076767763511164621815009) := hBridge9.trans hBridge8
  have hInt11 : (1248435573732764590803445027918180311067419858982387343814026522176045729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1344275180616006586152548271257561360154965810213248671405493490431440740187626679155130562546561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55912399163877787294291311026902719976186566915982862270675337889 : Int) * (3823866391426082274529 : Int) * (1344275180616006586152548271257561360154965810213248671405493490431440740187626679155130562546561 : Int) = (213801544026752054276205775825232306242888223213169724916035208226189074223650733329281 : Int) * 1248435573732764590803445027918180311067419858982387343814026522176045729 * 1076767763511164621815009 := rfl
  have hBridge15 : (q11EdgeS004G016082P01LogP3 * (q11EdgeS004G016082P01LogY ^ 2)) = N3.frac (213801544026752054276205775825232306242888223213169724916035208226189074223650733329281) (1344275180616006586152548271257561360154965810213248671405493490431440740187626679155130562546561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1344275180616006586152548271257561360154965810213248671405493490431440740187626679155130562546561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1344275180616006586152548271257561360154965810213248671405493490431440740187626679155130562546561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (213801544026752054276205775825232306242888223213169724916035208226189074223650733329281 : Int) * 1344275180616006586152548271257561360154965810213248671405493490431440740187626679155130562546561 = (213801544026752054276205775825232306242888223213169724916035208226189074223650733329281 : Int) * 1344275180616006586152548271257561360154965810213248671405493490431440740187626679155130562546561 := rfl
  have hBridge19 : (q11EdgeS004G016082P01LogP3 * (q11EdgeS004G016082P01LogY ^ 2)) = q11EdgeS004G016082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P01LogY ^ 2) 3 q11EdgeS004G016082P01LogP3 q11EdgeS004G016082P01LogP4 q11EdgeS004G016082P01LogP3_exact hBridge19
theorem q11EdgeS004G016082P01LogP5_exact : (q11EdgeS004G016082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G016082P01LogP5 := by
  have hBridge1 : q11EdgeS004G016082P01LogP5 = N3.frac (817548538638901033413721746088515123377261822548327840162117142928756652000883228751163061397889877196183649) (1447472179775464288079630102614363639644478628862013751096167007916756554466769356177994412365590417674216453068891134049) := rfl
  have hBridge2 : q11EdgeS004G016082P01LogP4 = N3.frac (213801544026752054276205775825232306242888223213169724916035208226189074223650733329281) (1344275180616006586152548271257561360154965810213248671405493490431440740187626679155130562546561) := rfl
  have hBridge3 : q11EdgeS004G016082P01LogY = N3.frac (-61837419023) (1037674208753) := rfl
  have hInt4 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-61837419023 : Int) * (-61837419023 : Int) * (1076767763511164621815009 : Int) = (3823866391426082274529 : Int) * 1037674208753 * 1037674208753 := rfl
  have hBridge8 : (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogY) = N3.frac (3823866391426082274529) (1076767763511164621815009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P01LogY ^ 2) = (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogY) := pow_two q11EdgeS004G016082P01LogY
  have hBridge10 : (q11EdgeS004G016082P01LogY ^ 2) = N3.frac (3823866391426082274529) (1076767763511164621815009) := hBridge9.trans hBridge8
  have hInt11 : (1344275180616006586152548271257561360154965810213248671405493490431440740187626679155130562546561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1447472179775464288079630102614363639644478628862013751096167007916756554466769356177994412365590417674216453068891134049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (213801544026752054276205775825232306242888223213169724916035208226189074223650733329281 : Int) * (3823866391426082274529 : Int) * (1447472179775464288079630102614363639644478628862013751096167007916756554466769356177994412365590417674216453068891134049 : Int) = (817548538638901033413721746088515123377261822548327840162117142928756652000883228751163061397889877196183649 : Int) * 1344275180616006586152548271257561360154965810213248671405493490431440740187626679155130562546561 * 1076767763511164621815009 := rfl
  have hBridge15 : (q11EdgeS004G016082P01LogP4 * (q11EdgeS004G016082P01LogY ^ 2)) = N3.frac (817548538638901033413721746088515123377261822548327840162117142928756652000883228751163061397889877196183649) (1447472179775464288079630102614363639644478628862013751096167007916756554466769356177994412365590417674216453068891134049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1447472179775464288079630102614363639644478628862013751096167007916756554466769356177994412365590417674216453068891134049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1447472179775464288079630102614363639644478628862013751096167007916756554466769356177994412365590417674216453068891134049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (817548538638901033413721746088515123377261822548327840162117142928756652000883228751163061397889877196183649 : Int) * 1447472179775464288079630102614363639644478628862013751096167007916756554466769356177994412365590417674216453068891134049 = (817548538638901033413721746088515123377261822548327840162117142928756652000883228751163061397889877196183649 : Int) * 1447472179775464288079630102614363639644478628862013751096167007916756554466769356177994412365590417674216453068891134049 := rfl
  have hBridge19 : (q11EdgeS004G016082P01LogP4 * (q11EdgeS004G016082P01LogY ^ 2)) = q11EdgeS004G016082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P01LogY ^ 2) 4 q11EdgeS004G016082P01LogP4 q11EdgeS004G016082P01LogP5 q11EdgeS004G016082P01LogP4_exact hBridge19
theorem q11EdgeS004G016082P01LogP6_exact : (q11EdgeS004G016082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G016082P01LogP6 := by
  have hBridge1 : q11EdgeS004G016082P01LogP6 = N3.frac (3126196380260801487727021577211555882430033829582755578756887239412064697363087903623612577663285545084183766031655177324318976321) (1558591381761457093124562793141409101115076917817738171090916350194990753790379738157229130973942080759547500268124426723644363012641174699141441) := rfl
  have hBridge2 : q11EdgeS004G016082P01LogP5 = N3.frac (817548538638901033413721746088515123377261822548327840162117142928756652000883228751163061397889877196183649) (1447472179775464288079630102614363639644478628862013751096167007916756554466769356177994412365590417674216453068891134049) := rfl
  have hBridge3 : q11EdgeS004G016082P01LogY = N3.frac (-61837419023) (1037674208753) := rfl
  have hInt4 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-61837419023 : Int) * (-61837419023 : Int) * (1076767763511164621815009 : Int) = (3823866391426082274529 : Int) * 1037674208753 * 1037674208753 := rfl
  have hBridge8 : (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogY) = N3.frac (3823866391426082274529) (1076767763511164621815009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P01LogY ^ 2) = (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogY) := pow_two q11EdgeS004G016082P01LogY
  have hBridge10 : (q11EdgeS004G016082P01LogY ^ 2) = N3.frac (3823866391426082274529) (1076767763511164621815009) := hBridge9.trans hBridge8
  have hInt11 : (1447472179775464288079630102614363639644478628862013751096167007916756554466769356177994412365590417674216453068891134049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1558591381761457093124562793141409101115076917817738171090916350194990753790379738157229130973942080759547500268124426723644363012641174699141441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (817548538638901033413721746088515123377261822548327840162117142928756652000883228751163061397889877196183649 : Int) * (3823866391426082274529 : Int) * (1558591381761457093124562793141409101115076917817738171090916350194990753790379738157229130973942080759547500268124426723644363012641174699141441 : Int) = (3126196380260801487727021577211555882430033829582755578756887239412064697363087903623612577663285545084183766031655177324318976321 : Int) * 1447472179775464288079630102614363639644478628862013751096167007916756554466769356177994412365590417674216453068891134049 * 1076767763511164621815009 := rfl
  have hBridge15 : (q11EdgeS004G016082P01LogP5 * (q11EdgeS004G016082P01LogY ^ 2)) = N3.frac (3126196380260801487727021577211555882430033829582755578756887239412064697363087903623612577663285545084183766031655177324318976321) (1558591381761457093124562793141409101115076917817738171090916350194990753790379738157229130973942080759547500268124426723644363012641174699141441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1558591381761457093124562793141409101115076917817738171090916350194990753790379738157229130973942080759547500268124426723644363012641174699141441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1558591381761457093124562793141409101115076917817738171090916350194990753790379738157229130973942080759547500268124426723644363012641174699141441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3126196380260801487727021577211555882430033829582755578756887239412064697363087903623612577663285545084183766031655177324318976321 : Int) * 1558591381761457093124562793141409101115076917817738171090916350194990753790379738157229130973942080759547500268124426723644363012641174699141441 = (3126196380260801487727021577211555882430033829582755578756887239412064697363087903623612577663285545084183766031655177324318976321 : Int) * 1558591381761457093124562793141409101115076917817738171090916350194990753790379738157229130973942080759547500268124426723644363012641174699141441 := rfl
  have hBridge19 : (q11EdgeS004G016082P01LogP5 * (q11EdgeS004G016082P01LogY ^ 2)) = q11EdgeS004G016082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P01LogY ^ 2) 5 q11EdgeS004G016082P01LogP5 q11EdgeS004G016082P01LogP6 q11EdgeS004G016082P01LogP5_exact hBridge19
def q11EdgeS004G016082P01LogPositive : QI := ⟨((43532700149 : Rat) / 34359738368), ((696523202385 : Rat) / 549755813888)⟩
theorem q11EdgeS004G016082P01LogPositive_exact : logPos q11EdgeS004G016082P01LogArgument q11EdgeS004G016082P01LogK = q11EdgeS004G016082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G016082P01LogArgument q11EdgeS004G016082P01LogK q11EdgeS004G016082P01LogDown q11EdgeS004G016082P01LogUp q11EdgeS004G016082P01LogY q11EdgeS004G016082P01LogH0 q11EdgeS004G016082P01LogP6 q11EdgeS004G016082P01LogPositive
    q11EdgeS004G016082P01LogDown_exact q11EdgeS004G016082P01LogUp_exact q11EdgeS004G016082P01LogY_exact q11EdgeS004G016082P01LogH0_exact q11EdgeS004G016082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P01LogDown = N3.frac (487918394865) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G016082P01LogUp = N3.frac (975836789731) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G016082P01LogY = N3.frac (-61837419023) (1037674208753) := rfl
  have hBridge7 : q11EdgeS004G016082P01LogH0 = N3.frac (717348695020774708814874738988326279551960307252628991836053703920695158358173554956505217243831404000416740064778070203316) (716498728988854822599416900794110001624016921286696806792602668918794494461050831308107234120967256748737144269101111354255) := rfl
  have hBridge8 : q11EdgeS004G016082P01LogP6 = N3.frac (3126196380260801487727021577211555882430033829582755578756887239412064697363087903623612577663285545084183766031655177324318976321) (1558591381761457093124562793141409101115076917817738171090916350194990753790379738157229130973942080759547500268124426723644363012641174699141441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (487918394865 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487918394864 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G016082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1037674208753 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1037674208752 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-61837419023 : Int) * 1 < (0 : Int) * 1037674208753 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61837419022 rfl
  have hBridge16 : q11EdgeS004G016082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G016082P01LogY) = N3.frac (61837419023) (1037674208753) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-61837419023) (1037674208753))
  have hInt18 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (716498728988854822599416900794110001624016921286696806792602668918794494461050831308107234120967256748737144269101111354255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (743492251676040111796438115210703593298045303797656191653525690243826103050483562554553054120550021633766815511420304231079501404794015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-61837419023 : Int) * (717348695020774708814874738988326279551960307252628991836053703920695158358173554956505217243831404000416740064778070203316 : Int) * (743492251676040111796438115210703593298045303797656191653525690243826103050483562554553054120550021633766815511420304231079501404794015 : Int) = (-44358991839601879359066220970078887254097206220644644886524099008075204468841718834802931658392447691140168422009353690663762296080268 : Int) * 1037674208753 * 716498728988854822599416900794110001624016921286696806792602668918794494461050831308107234120967256748737144269101111354255 := rfl
  have hBridge22 : (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogH0) = N3.frac (-44358991839601879359066220970078887254097206220644644886524099008075204468841718834802931658392447691140168422009353690663762296080268) (743492251676040111796438115210703593298045303797656191653525690243826103050483562554553054120550021633766815511420304231079501404794015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (743492251676040111796438115210703593298045303797656191653525690243826103050483562554553054120550021633766815511420304231079501404794015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (743492251676040111796438115210703593298045303797656191653525690243826103050483562554553054120550021633766815511420304231079501404794015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-44358991839601879359066220970078887254097206220644644886524099008075204468841718834802931658392447691140168422009353690663762296080268 : Int) * (743492251676040111796438115210703593298045303797656191653525690243826103050483562554553054120550021633766815511420304231079501404794015 : Int) = (-88717983679203758718132441940157774508194412441289289773048198016150408937683437669605863316784895382280336844018707381327524592160536 : Int) * 1 * 743492251676040111796438115210703593298045303797656191653525690243826103050483562554553054120550021633766815511420304231079501404794015 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogH0)) = N3.frac (-88717983679203758718132441940157774508194412441289289773048198016150408937683437669605863316784895382280336844018707381327524592160536) (743492251676040111796438115210703593298045303797656191653525690243826103050483562554553054120550021633766815511420304231079501404794015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1558591381761457093124562793141409101115076917817738171090916350194990753790379738157229130973942080759547500268124426723644363012641174699141441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1617310078838564944500390132842075304239060410695255464154891962514297687703583330415706060790307152913413877591045069847809392585711130292640037618107233073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61837419023 : Int) * (3126196380260801487727021577211555882430033829582755578756887239412064697363087903623612577663285545084183766031655177324318976321 : Int) * (1617310078838564944500390132842075304239060410695255464154891962514297687703583330415706060790307152913413877591045069847809392585711130292640037618107233073 : Int) = (193315915514373027618397625109793329019606525399974229978580513670685564852426949869555971041977718454269629350033655082451280506872091954383 : Int) * 1037674208753 * 1558591381761457093124562793141409101115076917817738171090916350194990753790379738157229130973942080759547500268124426723644363012641174699141441 := rfl
  have hBridge32 : ((-q11EdgeS004G016082P01LogY) * q11EdgeS004G016082P01LogP6) = N3.frac (193315915514373027618397625109793329019606525399974229978580513670685564852426949869555971041977718454269629350033655082451280506872091954383) (1617310078838564944500390132842075304239060410695255464154891962514297687703583330415706060790307152913413877591045069847809392585711130292640037618107233073) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1037674208753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-61837419023 : Int) * (-61837419023 : Int) * (1076767763511164621815009 : Int) = (3823866391426082274529 : Int) * 1037674208753 * 1037674208753 := rfl
  have hBridge37 : (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogY) = N3.frac (3823866391426082274529) (1076767763511164621815009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G016082P01LogY ^ 2) = (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogY) := pow_two q11EdgeS004G016082P01LogY
  have hBridge39 : (q11EdgeS004G016082P01LogY ^ 2) = N3.frac (3823866391426082274529) (1076767763511164621815009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1076767763511164621815009 - (3823866391426082274529 : Int) * 1) * (1076767763511164621815009 : Int) = (1072943897119738539540480 : Int) * 1 * 1076767763511164621815009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G016082P01LogY ^ 2)) = N3.frac (1072943897119738539540480) (1076767763511164621815009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1617310078838564944500390132842075304239060410695255464154891962514297687703583330415706060790307152913413877591045069847809392585711130292640037618107233073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1076767763511164621815009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1611566614124484718089975795012678008986040421559283531469056076139959672749432884351589709458338372490980804004088598939915802515664825976260175497590210560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1072943897119738539540480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (193315915514373027618397625109793329019606525399974229978580513670685564852426949869555971041977718454269629350033655082451280506872091954383 : Int) * 1076767763511164621815009 * (1611566614124484718089975795012678008986040421559283531469056076139959672749432884351589709458338372490980804004088598939915802515664825976260175497590210560 : Int) = (193315915514373027618397625109793329019606525399974229978580513670685564852426949869555971041977718454269629350033655082451280506872091954383 : Int) * 1617310078838564944500390132842075304239060410695255464154891962514297687703583330415706060790307152913413877591045069847809392585711130292640037618107233073 * (1072943897119738539540480 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G016082P01LogY) * q11EdgeS004G016082P01LogP6) / ((1 : Rat) - (q11EdgeS004G016082P01LogY ^ 2))) = N3.frac (193315915514373027618397625109793329019606525399974229978580513670685564852426949869555971041977718454269629350033655082451280506872091954383) (1611566614124484718089975795012678008986040421559283531469056076139959672749432884351589709458338372490980804004088598939915802515664825976260175497590210560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1611566614124484718089975795012678008986040421559283531469056076139959672749432884351589709458338372490980804004088598939915802515664825976260175497590210560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (805783307062242359044987897506339004493020210779641765734528038069979836374716442175794854729169186245490402002044299469957901257832412988130087748795105280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (193315915514373027618397625109793329019606525399974229978580513670685564852426949869555971041977718454269629350033655082451280506872091954383 : Int) * (805783307062242359044987897506339004493020210779641765734528038069979836374716442175794854729169186245490402002044299469957901257832412988130087748795105280 : Int) = (193315915514373027618397625109793329019606525399974229978580513670685564852426949869555971041977718454269629350033655082451280506872091954383 : Int) * 1 * 1611566614124484718089975795012678008986040421559283531469056076139959672749432884351589709458338372490980804004088598939915802515664825976260175497590210560 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G016082P01LogY) * q11EdgeS004G016082P01LogP6) / ((1 : Rat) - (q11EdgeS004G016082P01LogY ^ 2)))) = N3.frac (193315915514373027618397625109793329019606525399974229978580513670685564852426949869555971041977718454269629350033655082451280506872091954383) (805783307062242359044987897506339004493020210779641765734528038069979836374716442175794854729169186245490402002044299469957901257832412988130087748795105280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G016082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G016082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G016082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G016082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((975836789731 : Int) * 549755813888 - (487918394865 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G016082P01LogUp - q11EdgeS004G016082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (975836789730 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (487918394865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (975836789730 : Int) = (1 : Int) * 1099511627776 * (487918394865 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G016082P01LogUp - q11EdgeS004G016082P01LogDown) / q11EdgeS004G016082P01LogDown) = N3.frac (1) (975836789730) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (743492251676040111796438115210703593298045303797656191653525690243826103050483562554553054120550021633766815511420304231079501404794015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (805783307062242359044987897506339004493020210779641765734528038069979836374716442175794854729169186245490402002044299469957901257832412988130087748795105280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (161156661412448471808997579501267800898604042155928353146905607613995967274943288435158970945833837249098080400408859893991580251566482597626017549759021056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-88717983679203758718132441940157774508194412441289289773048198016150408937683437669605863316784895382280336844018707381327524592160536 : Int) * 805783307062242359044987897506339004493020210779641765734528038069979836374716442175794854729169186245490402002044299469957901257832412988130087748795105280 - (193315915514373027618397625109793329019606525399974229978580513670685564852426949869555971041977718454269629350033655082451280506872091954383 : Int) * 743492251676040111796438115210703593298045303797656191653525690243826103050483562554553054120550021633766815511420304231079501404794015) * (161156661412448471808997579501267800898604042155928353146905607613995967274943288435158970945833837249098080400408859893991580251566482597626017549759021056 : Int) = (-19230185687549582205163859518757617072264902945999406085613948281374593058994721248184332775259841857306382923966338796748045084961312608652175298795730371 : Int) * 743492251676040111796438115210703593298045303797656191653525690243826103050483562554553054120550021633766815511420304231079501404794015 * 805783307062242359044987897506339004493020210779641765734528038069979836374716442175794854729169186245490402002044299469957901257832412988130087748795105280 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082P01LogY) * q11EdgeS004G016082P01LogP6) / ((1 : Rat) - (q11EdgeS004G016082P01LogY ^ 2))))) = N3.frac (-19230185687549582205163859518757617072264902945999406085613948281374593058994721248184332775259841857306382923966338796748045084961312608652175298795730371) (161156661412448471808997579501267800898604042155928353146905607613995967274943288435158970945833837249098080400408859893991580251566482597626017549759021056) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G016082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (161156661412448471808997579501267800898604042155928353146905607613995967274943288435158970945833837249098080400408859893991580251566482597626017549759021056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (76845484453415141968249120474466228913595219686474014829113773161886199605437893121318326447407644867466964912609510371204176069052926348507889532928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-19230185687549582205163859518757617072264902945999406085613948281374593058994721248184332775259841857306382923966338796748045084961312608652175298795730371 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 161156661412448471808997579501267800898604042155928353146905607613995967274943288435158970945833837249098080400408859893991580251566482597626017549759021056) * (76845484453415141968249120474466228913595219686474014829113773161886199605437893121318326447407644867466964912609510371204176069052926348507889532928000000000000000000000 : Int) = (97360794680326080957735447789581990680673467256480356456168162314288943128598430071089947823647788846002904564369342249058744963918360628026620776102215047432240790356577 : Int) * 161156661412448471808997579501267800898604042155928353146905607613995967274943288435158970945833837249098080400408859893991580251566482597626017549759021056 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082P01LogY) * q11EdgeS004G016082P01LogP6) / ((1 : Rat) - (q11EdgeS004G016082P01LogY ^ 2))))) + ((q11EdgeS004G016082P01LogK : Rat) * L2.lo)) = N3.frac (97360794680326080957735447789581990680673467256480356456168162314288943128598430071089947823647788846002904564369342249058744963918360628026620776102215047432240790356577) (76845484453415141968249120474466228913595219686474014829113773161886199605437893121318326447407644867466964912609510371204176069052926348507889532928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (743492251676040111796438115210703593298045303797656191653525690243826103050483562554553054120550021633766815511420304231079501404794015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (805783307062242359044987897506339004493020210779641765734528038069979836374716442175794854729169186245490402002044299469957901257832412988130087748795105280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (24417675971583101789242057500192091045243036690292174719228122365756964738627770975024086506944520795317890969758918165756300038116133726913032962084700160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-88717983679203758718132441940157774508194412441289289773048198016150408937683437669605863316784895382280336844018707381327524592160536 : Int) * 805783307062242359044987897506339004493020210779641765734528038069979836374716442175794854729169186245490402002044299469957901257832412988130087748795105280 + (193315915514373027618397625109793329019606525399974229978580513670685564852426949869555971041977718454269629350033655082451280506872091954383 : Int) * 743492251676040111796438115210703593298045303797656191653525690243826103050483562554553054120550021633766815511420304231079501404794015) * (24417675971583101789242057500192091045243036690292174719228122365756964738627770975024086506944520795317890969758918165756300038116133726913032962084700160 : Int) = (-2913664498113561345272371783264631774729524095252696703485422468436757822240795905145210879466650611351206989830145013469137132045345398203026143933174033 : Int) * 743492251676040111796438115210703593298045303797656191653525690243826103050483562554553054120550021633766815511420304231079501404794015 * 805783307062242359044987897506339004493020210779641765734528038069979836374716442175794854729169186245490402002044299469957901257832412988130087748795105280 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P01LogY) * q11EdgeS004G016082P01LogP6) / ((1 : Rat) - (q11EdgeS004G016082P01LogY ^ 2))))) = N3.frac (-2913664498113561345272371783264631774729524095252696703485422468436757822240795905145210879466650611351206989830145013469137132045345398203026143933174033) (24417675971583101789242057500192091045243036690292174719228122365756964738627770975024086506944520795317890969758918165756300038116133726913032962084700160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (24417675971583101789242057500192091045243036690292174719228122365756964738627770975024086506944520795317890969758918165756300038116133726913032962084700160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (975836789730 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (805783307062242359044987897506339004493020210779641765734528038069979836374716442175794854729169186245490402002044299469957901257832412988130087748795105280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2913664498113561345272371783264631774729524095252696703485422468436757822240795905145210879466650611351206989830145013469137132045345398203026143933174033 : Int) * 975836789730 + (1 : Int) * 24417675971583101789242057500192091045243036690292174719228122365756964738627770975024086506944520795317890969758918165756300038116133726913032962084700160) * (805783307062242359044987897506339004493020210779641765734528038069979836374716442175794854729169186245490402002044299469957901257832412988130087748795105280 : Int) = (-96150928436921788660776989729006413524039779857394156794516362272737681814057958606257296496168876084351206241749356185643774221513760400660214723408245553 : Int) * 24417675971583101789242057500192091045243036690292174719228122365756964738627770975024086506944520795317890969758918165756300038116133726913032962084700160 * 975836789730 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P01LogY) * q11EdgeS004G016082P01LogP6) / ((1 : Rat) - (q11EdgeS004G016082P01LogY ^ 2))))) + ((q11EdgeS004G016082P01LogUp - q11EdgeS004G016082P01LogDown) / q11EdgeS004G016082P01LogDown)) = N3.frac (-96150928436921788660776989729006413524039779857394156794516362272737681814057958606257296496168876084351206241749356185643774221513760400660214723408245553) (805783307062242359044987897506339004493020210779641765734528038069979836374716442175794854729169186245490402002044299469957901257832412988130087748795105280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G016082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (805783307062242359044987897506339004493020210779641765734528038069979836374716442175794854729169186245490402002044299469957901257832412988130087748795105280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (76845484453415141968249120474466228913595219686474014829113773161886199605437893121318326447407644867466964912609510371204176069052926348507889532928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-96150928436921788660776989729006413524039779857394156794516362272737681814057958606257296496168876084351206241749356185643774221513760400660214723408245553 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 805783307062242359044987897506339004493020210779641765734528038069979836374716442175794854729169186245490402002044299469957901257832412988130087748795105280) * (76845484453415141968249120474466228913595219686474014829113773161886199605437893121318326447407644867466964912609510371204176069052926348507889532928000000000000000000000 : Int) = (97360794680404866126064102505969372859492619198506070533406189844548511058093736439994474253098755307807513680689063105781331787124012029693317093115580900548873268641183 : Int) * 805783307062242359044987897506339004493020210779641765734528038069979836374716442175794854729169186245490402002044299469957901257832412988130087748795105280 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P01LogY) * q11EdgeS004G016082P01LogP6) / ((1 : Rat) - (q11EdgeS004G016082P01LogY ^ 2))))) + ((q11EdgeS004G016082P01LogUp - q11EdgeS004G016082P01LogDown) / q11EdgeS004G016082P01LogDown)) + ((q11EdgeS004G016082P01LogK : Rat) * L2.hi)) = N3.frac (97360794680404866126064102505969372859492619198506070533406189844548511058093736439994474253098755307807513680689063105781331787124012029693317093115580900548873268641183) (76845484453415141968249120474466228913595219686474014829113773161886199605437893121318326447407644867466964912609510371204176069052926348507889532928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (76845484453415141968249120474466228913595219686474014829113773161886199605437893121318326447407644867466964912609510371204176069052926348507889532928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1393046404768 : Int) * 76845484453415141968249120474466228913595219686474014829113773161886199605437893121318326447407644867466964912609510371204176069052926348507889532928000000000000000000000 ≤ (97360794680326080957735447789581990680673467256480356456168162314288943128598430071089947823647788846002904564369342249058744963918360628026620776102215047432240790356577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45049738064710773166277176007034905632791095338507342973757157413872789937083616058099383828806870274233935442242891263677124796525741064157755160720120468144740737482752 rfl
  have hInt115 : (97360794680326080957735447789581990680673467256480356456168162314288943128598430071089947823647788846002904564369342249058744963918360628026620776102215047432240790356577 : Int) * 1099511627776 < ((1393046404768 : Int)+1) * 76845484453415141968249120474466228913595219686474014829113773161886199605437893121318326447407644867466964912609510371204176069052926348507889532928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31795746388704368801971944467431323280804124347966671855356615748013409668354277063218942618600774593233029470366619107527051272527185284350134372207879531855259262517247 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082P01LogY) * q11EdgeS004G016082P01LogP6) / ((1 : Rat) - (q11EdgeS004G016082P01LogY ^ 2))))) + ((q11EdgeS004G016082P01LogK : Rat) * L2.lo))) = N3.frac (1393046404768) 1099511627776 := root129_rdn_cert (1393046404768 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (76845484453415141968249120474466228913595219686474014829113773161886199605437893121318326447407644867466964912609510371204176069052926348507889532928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1393046404770 : Int)-1) * 76845484453415141968249120474466228913595219686474014829113773161886199605437893121318326447407644867466964912609510371204176069052926348507889532928000000000000000000000 < (97360794680404866126064102505969372859492619198506070533406189844548511058093736439994474253098755307807513680689063105781331787124012029693317093115580900548873268641183 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54829462284940939757378257153427938019760343564774768147842014209816898157681527316826417776568325350872176154622091340807451776438081643279877536675619446400856000299007 rfl
  have hInt119 : (97360794680404866126064102505969372859492619198506070533406189844548511058093736439994474253098755307807513680689063105781331787124012029693317093115580900548873268641183 : Int) * 1099511627776 ≤ (1393046404770 : Int) * 76845484453415141968249120474466228913595219686474014829113773161886199605437893121318326447407644867466964912609510371204176069052926348507889532928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22016022168474202210870863321038290893834876121699246681271758952069301447756365804491908670839319516594788757987419030396724292614844705228011996252380553599143999700992 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P01LogY) * q11EdgeS004G016082P01LogP6) / ((1 : Rat) - (q11EdgeS004G016082P01LogY ^ 2))))) + ((q11EdgeS004G016082P01LogUp - q11EdgeS004G016082P01LogDown) / q11EdgeS004G016082P01LogDown)) + ((q11EdgeS004G016082P01LogK : Rat) * L2.hi))) = N3.frac (1393046404770) 1099511627776 := root129_rup_cert (1393046404770 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G016082P01LogPositive.lo = N3.frac (43532700149) (34359738368) := rfl
  have hBridge122 : q11EdgeS004G016082P01LogPositive.hi = N3.frac (696523202385) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1393046404768 : Int) * 34359738368 = (43532700149 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082P01LogY) * q11EdgeS004G016082P01LogP6) / ((1 : Rat) - (q11EdgeS004G016082P01LogY ^ 2))))) + ((q11EdgeS004G016082P01LogK : Rat) * L2.lo))) = q11EdgeS004G016082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1393046404770 : Int) * 549755813888 = (696523202385 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G016082P01LogY * q11EdgeS004G016082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P01LogY) * q11EdgeS004G016082P01LogP6) / ((1 : Rat) - (q11EdgeS004G016082P01LogY ^ 2))))) + ((q11EdgeS004G016082P01LogUp - q11EdgeS004G016082P01LogDown) / q11EdgeS004G016082P01LogDown)) + ((q11EdgeS004G016082P01LogK : Rat) * L2.hi))) = q11EdgeS004G016082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G016082P01LogValue : QI := ⟨((43532700149 : Rat) / 34359738368), ((696523202385 : Rat) / 549755813888)⟩
theorem q11EdgeS004G016082P01LogValue_exact : logI q11EdgeS004G016082P01LogArgument = q11EdgeS004G016082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G016082P01LogArgument q11EdgeS004G016082P01LogK q11EdgeS004G016082P01LogPositive q11EdgeS004G016082P01LogValue q11EdgeS004G016082P01LogK_exact q11EdgeS004G016082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P01LogArgument = N3.frac (1650635207305786532116456908319321) (464958029546735855429133025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (464958029546735855429133025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464958029546735855429133024999999 rfl
  have hInt7 : (0 : Int) * 464958029546735855429133025000000 < (1650635207305786532116456908319321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1650635207305786532116456908319320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G016082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082P01LogPositive.lo = N3.frac (43532700149) (34359738368) := rfl
  have hBridge10 : q11EdgeS004G016082P01LogPositive.hi = N3.frac (696523202385) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G016082P01LogValue.lo = N3.frac (43532700149) (34359738368) := rfl
  have hBridge12 : q11EdgeS004G016082P01LogValue.hi = N3.frac (696523202385) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (43532700149 : Int) * 34359738368 = (43532700149 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS004G016082P01LogPositive.lo = q11EdgeS004G016082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (696523202385 : Int) * 549755813888 = (696523202385 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G016082P01LogPositive.hi = q11EdgeS004G016082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G016082P01AtanMagnitude : Rat := ((37438447700631389 : Rat) / 15779665429687500)
def q11EdgeS004G016082P01AtanReduced : Rat := ((15779665429687500 : Rat) / 37438447700631389)
def q11EdgeS004G016082P01AtanRatio : Rat := ((-5879116841256389 : Rat) / 90656560830950278)
def q11EdgeS004G016082P01AtanDown : Rat := ((-35651900253 : Rat) / 549755813888)
def q11EdgeS004G016082P01AtanUp : Rat := ((-71303800505 : Rat) / 1099511627776)
def q11EdgeS004G016082P01AtanIndex : Nat := 2
theorem q11EdgeS004G016082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G016082P01AtanArgument = q11EdgeS004G016082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G016082P01AtanArgument = N3.frac (37438447700631389) (15779665429687500) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15779665429687500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15779665429687499 rfl
  have hInt5 : (0 : Int) * 15779665429687500 ≤ (37438447700631389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37438447700631389 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G016082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G016082P01AtanMagnitude = N3.frac (37438447700631389) (15779665429687500) := rfl
  have hInt8 : (15779665429687500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15779665429687500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (37438447700631389 : Int) * 15779665429687500 = (37438447700631389 : Int) * 15779665429687500 := rfl
  have hBridge11 : q11EdgeS004G016082P01AtanArgument = q11EdgeS004G016082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G016082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G016082P01AtanMagnitude = q11EdgeS004G016082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G016082P01AtanMagnitude = N3.frac (37438447700631389) (15779665429687500) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15779665429687500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15779665429687499 rfl
  have hInt5 : (1 : Int) * 15779665429687500 < (37438447700631389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21658782270943888 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G016082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (15779665429687500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37438447700631389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (37438447700631389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 15779665429687500 * (37438447700631389 : Int) = (15779665429687500 : Int) * 1 * (37438447700631389 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G016082P01AtanMagnitude) = N3.frac (15779665429687500) (37438447700631389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G016082P01AtanReduced = N3.frac (15779665429687500) (37438447700631389) := rfl
  have hInt14 : (37438447700631389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (37438447700631389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (15779665429687500 : Int) * 37438447700631389 = (15779665429687500 : Int) * 37438447700631389 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G016082P01AtanMagnitude) = q11EdgeS004G016082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G016082P01AtanIndex_exact : atIdx q11EdgeS004G016082P01AtanReduced = q11EdgeS004G016082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G016082P01AtanReduced = N3.frac (15779665429687500) (37438447700631389) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (37438447700631389 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37438447700631388 rfl
  have hInt12 : (1 : Int) * 37438447700631389 ≤ (15779665429687500 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88798875736868611 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G016082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (37438447700631389 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37438447700631388 rfl
  have hInt24 : (3 : Int) * 37438447700631389 ≤ (15779665429687500 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13921980335605833 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G016082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (37438447700631389 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37438447700631388 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (15779665429687500 : Int) * 8 < (5 : Int) * 37438447700631389 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60954915065656944 rfl
  have hBridge37 : q11EdgeS004G016082P01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G016082P01AtanIndex]
theorem q11EdgeS004G016082P01AtanRatio_exact : (q11EdgeS004G016082P01AtanReduced - (q11EdgeS004G016082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G016082P01AtanReduced * ((q11EdgeS004G016082P01AtanIndex : Rat) / 4)) = q11EdgeS004G016082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G016082P01AtanReduced = N3.frac (15779665429687500) (37438447700631389) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G016082P01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G016082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G016082P01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G016082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (37438447700631389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74876895401262778 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((15779665429687500 : Int) * 2 - (1 : Int) * 37438447700631389) * (74876895401262778 : Int) = (-5879116841256389 : Int) * 37438447700631389 * 2 := rfl
  have hBridge16 : (q11EdgeS004G016082P01AtanReduced - ((q11EdgeS004G016082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5879116841256389) (74876895401262778) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (37438447700631389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37438447700631389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15779665429687500 : Int) * (1 : Int) * (37438447700631389 : Int) = (7889832714843750 : Int) * 37438447700631389 * 2 := rfl
  have hBridge22 : (q11EdgeS004G016082P01AtanReduced * ((q11EdgeS004G016082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (7889832714843750) (37438447700631389) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37438447700631389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37438447700631389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 37438447700631389 + (7889832714843750 : Int) * 1) * (37438447700631389 : Int) = (45328280415475139 : Int) * 1 * 37438447700631389 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G016082P01AtanReduced * ((q11EdgeS004G016082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (45328280415475139) (37438447700631389) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (74876895401262778 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (37438447700631389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90656560830950278 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45328280415475139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-5879116841256389 : Int) * 37438447700631389 * (90656560830950278 : Int) = (-5879116841256389 : Int) * 74876895401262778 * (45328280415475139 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G016082P01AtanReduced - ((q11EdgeS004G016082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082P01AtanReduced * ((q11EdgeS004G016082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5879116841256389) (90656560830950278) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G016082P01AtanRatio = N3.frac (-5879116841256389) (90656560830950278) := rfl
  have hInt35 : (90656560830950278 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (90656560830950278 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-5879116841256389 : Int) * 90656560830950278 = (-5879116841256389 : Int) * 90656560830950278 := rfl
  have hBridge38 : ((q11EdgeS004G016082P01AtanReduced - ((q11EdgeS004G016082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082P01AtanReduced * ((q11EdgeS004G016082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G016082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G016082P01AtanDown_exact : rdn q11EdgeS004G016082P01AtanRatio = q11EdgeS004G016082P01AtanDown := by
  have hBridge1 : q11EdgeS004G016082P01AtanRatio = N3.frac (-5879116841256389) (90656560830950278) := rfl
  have hInt2 : 0 < (90656560830950278 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-71303800506 : Int) * 90656560830950278 ≤ (-5879116841256389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35024550567379804 rfl
  have hInt4 : (-5879116841256389 : Int) * 1099511627776 < ((-71303800506 : Int)+1) * 90656560830950278 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55632010263570473 rfl
  have hBridge5 : (rdn q11EdgeS004G016082P01AtanRatio) = N3.frac (-71303800506) 1099511627776 := root129_rdn_cert (-71303800506 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082P01AtanDown = N3.frac (-35651900253) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-71303800506 : Int) * 549755813888 = (-35651900253 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G016082P01AtanRatio) = q11EdgeS004G016082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G016082P01AtanUp_exact : rup q11EdgeS004G016082P01AtanRatio = q11EdgeS004G016082P01AtanUp := by
  have hBridge1 : q11EdgeS004G016082P01AtanRatio = N3.frac (-5879116841256389) (90656560830950278) := rfl
  have hInt2 : 0 < (90656560830950278 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-71303800505 : Int)-1) * 90656560830950278 < (-5879116841256389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35024550567379803 rfl
  have hInt4 : (-5879116841256389 : Int) * 1099511627776 ≤ (-71303800505 : Int) * 90656560830950278 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55632010263570474 rfl
  have hBridge5 : (rup q11EdgeS004G016082P01AtanRatio) = N3.frac (-71303800505) 1099511627776 := root129_rup_cert (-71303800505 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082P01AtanUp = N3.frac (-71303800505) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-71303800505 : Int) * 1099511627776 = (-71303800505 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G016082P01AtanRatio) = q11EdgeS004G016082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G016082P01AtanH0 : Rat := ((969507839909026804250940700708792228254259307559594934017289738495164463216888307686012551761701830335478687160480189093 : Rat) / (385 * 2 ^ 390))
def q11EdgeS004G016082P01AtanH1 : Rat := ((3204242715246165945291236810459677252595760353775628734391461055150457733442864594903640718615049 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS004G016082P01AtanH2 : Rat := ((2119373007199883343725708124682231412223735394576019421071816406988614293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G016082P01AtanH3 : Rat := ((1001507036409654838433601429166936287444664545975 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G016082P01AtanH4 : Rat := ((3313106482015381477265903 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G016082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082P01AtanP1 : Rat := ((1271057991649861464009 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G016082P01AtanP2 : Rat := ((1615588418136979295165516614241920802352081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G016082P01AtanP3 : Rat := ((2053506570089965520368159373232641405922811702846026289327752729 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G016082P01AtanP4 : Rat := ((2610125936818347049569187397215683919993264735089869614507275040558142639901885030561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G016082P01AtanP5 : Rat := ((3317621431205541395314822397731964011728700370297499922832575689804898525603465852510325369030173166579049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G016082P01AtanP6 : Rat := ((4216889233402654474307061978335736230080100143548210393802662404363395665885317780557230359432624835600955887158407213366947441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G016082P01AtanH6_exact : hsum (-q11EdgeS004G016082P01AtanDown ^ 2) 6 0 = q11EdgeS004G016082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G016082P01AtanDown = N3.frac (-35651900253) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35651900253 : Int) * (-35651900253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1271057991649861464009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanDown) = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P01AtanDown ^ 2) = (q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanDown) := pow_two q11EdgeS004G016082P01AtanDown
  have hBridge8 : (q11EdgeS004G016082P01AtanDown ^ 2) = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P01AtanDown ^ 2)) = N3.frac (-1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G016082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G016082P01AtanH5_exact : hsum (-q11EdgeS004G016082P01AtanDown ^ 2) 5 1 = q11EdgeS004G016082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G016082P01AtanDown = N3.frac (-35651900253) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35651900253 : Int) * (-35651900253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1271057991649861464009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanDown) = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P01AtanDown ^ 2) = (q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanDown) := pow_two q11EdgeS004G016082P01AtanDown
  have hBridge8 : (q11EdgeS004G016082P01AtanDown ^ 2) = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P01AtanDown ^ 2)) = N3.frac (-1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1271057991649861464009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P01AtanDown ^ 2)) * q11EdgeS004G016082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082P01AtanDown ^ 2)) * q11EdgeS004G016082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082P01AtanDown ^ 2)) * q11EdgeS004G016082P01AtanH6)) = q11EdgeS004G016082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P01AtanDown ^ 2) 5 0 q11EdgeS004G016082P01AtanH6 q11EdgeS004G016082P01AtanH5 q11EdgeS004G016082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_feed55503e0c725a : q11EdgeS004G016082P01AtanH4 = N3.frac (3313106482015381477265903) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G016082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P01AtanH4_exact : hsum (-q11EdgeS004G016082P01AtanDown ^ 2) 4 2 = q11EdgeS004G016082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G016082P01AtanDown = N3.frac (-35651900253) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35651900253 : Int) * (-35651900253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1271057991649861464009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanDown) = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P01AtanDown ^ 2) = (q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanDown) := pow_two q11EdgeS004G016082P01AtanDown
  have hBridge8 : (q11EdgeS004G016082P01AtanDown ^ 2) = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P01AtanDown ^ 2)) = N3.frac (-1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P01AtanH4 = N3.frac (3313106482015381477265903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_feed55503e0c725a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1271057991649861464009 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1271057991649861464009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P01AtanDown ^ 2)) * q11EdgeS004G016082P01AtanH5) = N3.frac (-1271057991649861464009) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1271057991649861464009 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3313106482015381477265903 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082P01AtanDown ^ 2)) * q11EdgeS004G016082P01AtanH5)) = N3.frac (3313106482015381477265903) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3313106482015381477265903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3313106482015381477265903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082P01AtanDown ^ 2)) * q11EdgeS004G016082P01AtanH5)) = q11EdgeS004G016082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P01AtanDown ^ 2) 4 1 q11EdgeS004G016082P01AtanH5 q11EdgeS004G016082P01AtanH4 q11EdgeS004G016082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9ed05d5496d5d8eb : q11EdgeS004G016082P01AtanH3 = N3.frac (1001507036409654838433601429166936287444664545975) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G016082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P01AtanH3_exact : hsum (-q11EdgeS004G016082P01AtanDown ^ 2) 3 3 = q11EdgeS004G016082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G016082P01AtanDown = N3.frac (-35651900253) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35651900253 : Int) * (-35651900253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1271057991649861464009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanDown) = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P01AtanDown ^ 2) = (q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanDown) := pow_two q11EdgeS004G016082P01AtanDown
  have hBridge8 : (q11EdgeS004G016082P01AtanDown ^ 2) = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P01AtanDown ^ 2)) = N3.frac (-1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P01AtanH3 = N3.frac (1001507036409654838433601429166936287444664545975) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9ed05d5496d5d8eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P01AtanH4 = N3.frac (3313106482015381477265903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_feed55503e0c725a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1271057991649861464009 : Int) * (3313106482015381477265903 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-467905607905845404490270475072612652684153903 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P01AtanDown ^ 2)) * q11EdgeS004G016082P01AtanH4) = N3.frac (-467905607905845404490270475072612652684153903) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-467905607905845404490270475072612652684153903 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1001507036409654838433601429166936287444664545975 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082P01AtanDown ^ 2)) * q11EdgeS004G016082P01AtanH4)) = N3.frac (1001507036409654838433601429166936287444664545975) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1001507036409654838433601429166936287444664545975 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1001507036409654838433601429166936287444664545975 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082P01AtanDown ^ 2)) * q11EdgeS004G016082P01AtanH4)) = q11EdgeS004G016082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P01AtanDown ^ 2) 3 2 q11EdgeS004G016082P01AtanH4 q11EdgeS004G016082P01AtanH3 q11EdgeS004G016082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fe63bd395d0292f6 : q11EdgeS004G016082P01AtanH2 = N3.frac (2119373007199883343725708124682231412223735394576019421071816406988614293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G016082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P01AtanH2_exact : hsum (-q11EdgeS004G016082P01AtanDown ^ 2) 2 4 = q11EdgeS004G016082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G016082P01AtanDown = N3.frac (-35651900253) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35651900253 : Int) * (-35651900253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1271057991649861464009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanDown) = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P01AtanDown ^ 2) = (q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanDown) := pow_two q11EdgeS004G016082P01AtanDown
  have hBridge8 : (q11EdgeS004G016082P01AtanDown ^ 2) = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P01AtanDown ^ 2)) = N3.frac (-1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P01AtanH2 = N3.frac (2119373007199883343725708124682231412223735394576019421071816406988614293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fe63bd395d0292f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P01AtanH3 = N3.frac (1001507036409654838433601429166936287444664545975) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9ed05d5496d5d8eb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1271057991649861464009 : Int) * (1001507036409654838433601429166936287444664545975 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1272973522322060560839336179818485426241233770491927583648210788313775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P01AtanDown ^ 2)) * q11EdgeS004G016082P01AtanH3) = N3.frac (-1272973522322060560839336179818485426241233770491927583648210788313775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1272973522322060560839336179818485426241233770491927583648210788313775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2119373007199883343725708124682231412223735394576019421071816406988614293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082P01AtanDown ^ 2)) * q11EdgeS004G016082P01AtanH3)) = N3.frac (2119373007199883343725708124682231412223735394576019421071816406988614293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2119373007199883343725708124682231412223735394576019421071816406988614293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2119373007199883343725708124682231412223735394576019421071816406988614293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082P01AtanDown ^ 2)) * q11EdgeS004G016082P01AtanH3)) = q11EdgeS004G016082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P01AtanDown ^ 2) 2 3 q11EdgeS004G016082P01AtanH3 q11EdgeS004G016082P01AtanH2 q11EdgeS004G016082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_228671586c476e96 : q11EdgeS004G016082P01AtanH1 = N3.frac (3204242715246165945291236810459677252595760353775628734391461055150457733442864594903640718615049) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G016082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P01AtanH1_exact : hsum (-q11EdgeS004G016082P01AtanDown ^ 2) 1 5 = q11EdgeS004G016082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G016082P01AtanDown = N3.frac (-35651900253) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35651900253 : Int) * (-35651900253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1271057991649861464009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanDown) = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P01AtanDown ^ 2) = (q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanDown) := pow_two q11EdgeS004G016082P01AtanDown
  have hBridge8 : (q11EdgeS004G016082P01AtanDown ^ 2) = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P01AtanDown ^ 2)) = N3.frac (-1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P01AtanH1 = N3.frac (3204242715246165945291236810459677252595760353775628734391461055150457733442864594903640718615049) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_228671586c476e96
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P01AtanH2 = N3.frac (2119373007199883343725708124682231412223735394576019421071816406988614293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fe63bd395d0292f6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1271057991649861464009 : Int) * (2119373007199883343725708124682231412223735394576019421071816406988614293 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-2693845998088411103550434111458577418654414766602031803902329287809133677308952426443202480637 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P01AtanDown ^ 2)) * q11EdgeS004G016082P01AtanH2) = N3.frac (-2693845998088411103550434111458577418654414766602031803902329287809133677308952426443202480637) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-2693845998088411103550434111458577418654414766602031803902329287809133677308952426443202480637 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3204242715246165945291236810459677252595760353775628734391461055150457733442864594903640718615049 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082P01AtanDown ^ 2)) * q11EdgeS004G016082P01AtanH2)) = N3.frac (3204242715246165945291236810459677252595760353775628734391461055150457733442864594903640718615049) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3204242715246165945291236810459677252595760353775628734391461055150457733442864594903640718615049 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3204242715246165945291236810459677252595760353775628734391461055150457733442864594903640718615049 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082P01AtanDown ^ 2)) * q11EdgeS004G016082P01AtanH2)) = q11EdgeS004G016082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P01AtanDown ^ 2) 1 4 q11EdgeS004G016082P01AtanH2 q11EdgeS004G016082P01AtanH1 q11EdgeS004G016082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bebd3830e24f00a5 : q11EdgeS004G016082P01AtanH0 = N3.frac (969507839909026804250940700708792228254259307559594934017289738495164463216888307686012551761701830335478687160480189093) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G016082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P01AtanH0_exact : hsum (-q11EdgeS004G016082P01AtanDown ^ 2) 0 6 = q11EdgeS004G016082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G016082P01AtanDown = N3.frac (-35651900253) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35651900253 : Int) * (-35651900253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1271057991649861464009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanDown) = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P01AtanDown ^ 2) = (q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanDown) := pow_two q11EdgeS004G016082P01AtanDown
  have hBridge8 : (q11EdgeS004G016082P01AtanDown ^ 2) = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P01AtanDown ^ 2)) = N3.frac (-1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P01AtanH0 = N3.frac (969507839909026804250940700708792228254259307559594934017289738495164463216888307686012551761701830335478687160480189093) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bebd3830e24f00a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P01AtanH1 = N3.frac (3204242715246165945291236810459677252595760353775628734391461055150457733442864594903640718615049) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_228671586c476e96
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1271057991649861464009 : Int) * (3204242715246165945291236810459677252595760353775628734391461055150457733442864594903640718615049 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1357592770133163539614847358746415902905468064673671880956210985450121232802961779234968758662491053996626520679757147 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P01AtanDown ^ 2)) * q11EdgeS004G016082P01AtanH1) = N3.frac (-1357592770133163539614847358746415902905468064673671880956210985450121232802961779234968758662491053996626520679757147) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1357592770133163539614847358746415902905468064673671880956210985450121232802961779234968758662491053996626520679757147 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969507839909026804250940700708792228254259307559594934017289738495164463216888307686012551761701830335478687160480189093 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082P01AtanDown ^ 2)) * q11EdgeS004G016082P01AtanH1)) = N3.frac (969507839909026804250940700708792228254259307559594934017289738495164463216888307686012551761701830335478687160480189093) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969507839909026804250940700708792228254259307559594934017289738495164463216888307686012551761701830335478687160480189093 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969507839909026804250940700708792228254259307559594934017289738495164463216888307686012551761701830335478687160480189093 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082P01AtanDown ^ 2)) * q11EdgeS004G016082P01AtanH1)) = q11EdgeS004G016082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P01AtanDown ^ 2) 0 5 q11EdgeS004G016082P01AtanH1 q11EdgeS004G016082P01AtanH0 q11EdgeS004G016082P01AtanH1_exact hBridge33
theorem q11EdgeS004G016082P01AtanP0_exact : (q11EdgeS004G016082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G016082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G016082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9b2e504046820aa7 : q11EdgeS004G016082P01AtanP1 = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G016082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P01AtanP1_exact : (q11EdgeS004G016082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G016082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G016082P01AtanP1 = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9b2e504046820aa7
  have hBridge2 : q11EdgeS004G016082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082P01AtanDown = N3.frac (-35651900253) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35651900253 : Int) * (-35651900253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1271057991649861464009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanDown) = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P01AtanDown ^ 2) = (q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanDown) := pow_two q11EdgeS004G016082P01AtanDown
  have hBridge10 : (q11EdgeS004G016082P01AtanDown ^ 2) = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1271057991649861464009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1271057991649861464009 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P01AtanP0 * (q11EdgeS004G016082P01AtanDown ^ 2)) = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1271057991649861464009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1271057991649861464009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P01AtanP0 * (q11EdgeS004G016082P01AtanDown ^ 2)) = q11EdgeS004G016082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P01AtanDown ^ 2) 0 q11EdgeS004G016082P01AtanP0 q11EdgeS004G016082P01AtanP1 q11EdgeS004G016082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1af3f4bec1a17cbe : q11EdgeS004G016082P01AtanP2 = N3.frac (1615588418136979295165516614241920802352081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G016082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P01AtanP2_exact : (q11EdgeS004G016082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G016082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G016082P01AtanP2 = N3.frac (1615588418136979295165516614241920802352081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1af3f4bec1a17cbe
  have hBridge2 : q11EdgeS004G016082P01AtanP1 = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9b2e504046820aa7
  have hBridge3 : q11EdgeS004G016082P01AtanDown = N3.frac (-35651900253) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35651900253 : Int) * (-35651900253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1271057991649861464009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanDown) = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P01AtanDown ^ 2) = (q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanDown) := pow_two q11EdgeS004G016082P01AtanDown
  have hBridge10 : (q11EdgeS004G016082P01AtanDown ^ 2) = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1271057991649861464009 : Int) * (1271057991649861464009 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1615588418136979295165516614241920802352081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P01AtanP1 * (q11EdgeS004G016082P01AtanDown ^ 2)) = N3.frac (1615588418136979295165516614241920802352081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1615588418136979295165516614241920802352081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1615588418136979295165516614241920802352081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P01AtanP1 * (q11EdgeS004G016082P01AtanDown ^ 2)) = q11EdgeS004G016082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P01AtanDown ^ 2) 1 q11EdgeS004G016082P01AtanP1 q11EdgeS004G016082P01AtanP2 q11EdgeS004G016082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9878073600edf263 : q11EdgeS004G016082P01AtanP3 = N3.frac (2053506570089965520368159373232641405922811702846026289327752729) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G016082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P01AtanP3_exact : (q11EdgeS004G016082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G016082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G016082P01AtanP3 = N3.frac (2053506570089965520368159373232641405922811702846026289327752729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9878073600edf263
  have hBridge2 : q11EdgeS004G016082P01AtanP2 = N3.frac (1615588418136979295165516614241920802352081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1af3f4bec1a17cbe
  have hBridge3 : q11EdgeS004G016082P01AtanDown = N3.frac (-35651900253) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35651900253 : Int) * (-35651900253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1271057991649861464009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanDown) = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P01AtanDown ^ 2) = (q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanDown) := pow_two q11EdgeS004G016082P01AtanDown
  have hBridge10 : (q11EdgeS004G016082P01AtanDown ^ 2) = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1615588418136979295165516614241920802352081 : Int) * (1271057991649861464009 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2053506570089965520368159373232641405922811702846026289327752729 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P01AtanP2 * (q11EdgeS004G016082P01AtanDown ^ 2)) = N3.frac (2053506570089965520368159373232641405922811702846026289327752729) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2053506570089965520368159373232641405922811702846026289327752729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2053506570089965520368159373232641405922811702846026289327752729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P01AtanP2 * (q11EdgeS004G016082P01AtanDown ^ 2)) = q11EdgeS004G016082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P01AtanDown ^ 2) 2 q11EdgeS004G016082P01AtanP2 q11EdgeS004G016082P01AtanP3 q11EdgeS004G016082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e2085ab1d08f4892 : q11EdgeS004G016082P01AtanP4 = N3.frac (2610125936818347049569187397215683919993264735089869614507275040558142639901885030561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G016082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P01AtanP4_exact : (q11EdgeS004G016082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G016082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G016082P01AtanP4 = N3.frac (2610125936818347049569187397215683919993264735089869614507275040558142639901885030561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e2085ab1d08f4892
  have hBridge2 : q11EdgeS004G016082P01AtanP3 = N3.frac (2053506570089965520368159373232641405922811702846026289327752729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9878073600edf263
  have hBridge3 : q11EdgeS004G016082P01AtanDown = N3.frac (-35651900253) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35651900253 : Int) * (-35651900253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1271057991649861464009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanDown) = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P01AtanDown ^ 2) = (q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanDown) := pow_two q11EdgeS004G016082P01AtanDown
  have hBridge10 : (q11EdgeS004G016082P01AtanDown ^ 2) = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2053506570089965520368159373232641405922811702846026289327752729 : Int) * (1271057991649861464009 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2610125936818347049569187397215683919993264735089869614507275040558142639901885030561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P01AtanP3 * (q11EdgeS004G016082P01AtanDown ^ 2)) = N3.frac (2610125936818347049569187397215683919993264735089869614507275040558142639901885030561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2610125936818347049569187397215683919993264735089869614507275040558142639901885030561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2610125936818347049569187397215683919993264735089869614507275040558142639901885030561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P01AtanP3 * (q11EdgeS004G016082P01AtanDown ^ 2)) = q11EdgeS004G016082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P01AtanDown ^ 2) 3 q11EdgeS004G016082P01AtanP3 q11EdgeS004G016082P01AtanP4 q11EdgeS004G016082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f9f93ebfe385f017 : q11EdgeS004G016082P01AtanP5 = N3.frac (3317621431205541395314822397731964011728700370297499922832575689804898525603465852510325369030173166579049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G016082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P01AtanP5_exact : (q11EdgeS004G016082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G016082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G016082P01AtanP5 = N3.frac (3317621431205541395314822397731964011728700370297499922832575689804898525603465852510325369030173166579049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f9f93ebfe385f017
  have hBridge2 : q11EdgeS004G016082P01AtanP4 = N3.frac (2610125936818347049569187397215683919993264735089869614507275040558142639901885030561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e2085ab1d08f4892
  have hBridge3 : q11EdgeS004G016082P01AtanDown = N3.frac (-35651900253) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35651900253 : Int) * (-35651900253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1271057991649861464009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanDown) = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P01AtanDown ^ 2) = (q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanDown) := pow_two q11EdgeS004G016082P01AtanDown
  have hBridge10 : (q11EdgeS004G016082P01AtanDown ^ 2) = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2610125936818347049569187397215683919993264735089869614507275040558142639901885030561 : Int) * (1271057991649861464009 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (3317621431205541395314822397731964011728700370297499922832575689804898525603465852510325369030173166579049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P01AtanP4 * (q11EdgeS004G016082P01AtanDown ^ 2)) = N3.frac (3317621431205541395314822397731964011728700370297499922832575689804898525603465852510325369030173166579049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3317621431205541395314822397731964011728700370297499922832575689804898525603465852510325369030173166579049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (3317621431205541395314822397731964011728700370297499922832575689804898525603465852510325369030173166579049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P01AtanP4 * (q11EdgeS004G016082P01AtanDown ^ 2)) = q11EdgeS004G016082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P01AtanDown ^ 2) 4 q11EdgeS004G016082P01AtanP4 q11EdgeS004G016082P01AtanP5 q11EdgeS004G016082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_56df9fcff029c416 : q11EdgeS004G016082P01AtanP6 = N3.frac (4216889233402654474307061978335736230080100143548210393802662404363395665885317780557230359432624835600955887158407213366947441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G016082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P01AtanP6_exact : (q11EdgeS004G016082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G016082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G016082P01AtanP6 = N3.frac (4216889233402654474307061978335736230080100143548210393802662404363395665885317780557230359432624835600955887158407213366947441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_56df9fcff029c416
  have hBridge2 : q11EdgeS004G016082P01AtanP5 = N3.frac (3317621431205541395314822397731964011728700370297499922832575689804898525603465852510325369030173166579049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f9f93ebfe385f017
  have hBridge3 : q11EdgeS004G016082P01AtanDown = N3.frac (-35651900253) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35651900253 : Int) * (-35651900253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1271057991649861464009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanDown) = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P01AtanDown ^ 2) = (q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanDown) := pow_two q11EdgeS004G016082P01AtanDown
  have hBridge10 : (q11EdgeS004G016082P01AtanDown ^ 2) = N3.frac (1271057991649861464009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3317621431205541395314822397731964011728700370297499922832575689804898525603465852510325369030173166579049 : Int) * (1271057991649861464009 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (4216889233402654474307061978335736230080100143548210393802662404363395665885317780557230359432624835600955887158407213366947441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P01AtanP5 * (q11EdgeS004G016082P01AtanDown ^ 2)) = N3.frac (4216889233402654474307061978335736230080100143548210393802662404363395665885317780557230359432624835600955887158407213366947441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4216889233402654474307061978335736230080100143548210393802662404363395665885317780557230359432624835600955887158407213366947441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (4216889233402654474307061978335736230080100143548210393802662404363395665885317780557230359432624835600955887158407213366947441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P01AtanP5 * (q11EdgeS004G016082P01AtanDown ^ 2)) = q11EdgeS004G016082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P01AtanDown ^ 2) 5 q11EdgeS004G016082P01AtanP5 q11EdgeS004G016082P01AtanP6 q11EdgeS004G016082P01AtanP5_exact hBridge19
def q11EdgeS004G016082P01AtanSeries : QI := ⟨((-135805394740616555822800007764721445603793628033738411094710014961895367721074255611469035946790127805475415211490554034583378592256300201951104681217463693 : Rat) / (5005 * 2 ^ 507)), ((-135805394738709170591389082601606374948406539758419299973370132858425702230681977689342249831598167109260303786661344256471206325378395559055886470075017843 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS004G016082P01AtanShifted : QI := ⟨((79774261421094043246988511367945733589658215728760324214132776171663937312716747671838441738330808885315164149332018546175356277265316923111191852501654726667772514042371 : Rat) / (477313995361328125 * 2 ^ 507)), ((15954852284255189135571484433817068298875558286336910275913254751846953236261741977150736849072271613699681572099239040529117968561076246384982571290278490732375082106777 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS004G016082P01AtanPositive : QI := ⟨((46874392991516558178808313276321273869444300692428081471829210327017568123831307210698129111485148502095340199813339883109741665390019932562239032384349721462408228798567 : Rat) / (95462799072265625 * 2 ^ 507)), ((234371964957764693325910435678383195883497232389711981555636940179717113046791703424713087139835039017096881161164173820220857655066972941070786061441075957855454909660669 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G016082P01AtanValue : QI := ⟨((1288526982969 : Rat) / 1099511627776), ((1288526982971 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_186d281fe3b7d065 : q11EdgeS004G016082P01AtanSeries.lo = N3.frac (-135805394740616555822800007764721445603793628033738411094710014961895367721074255611469035946790127805475415211490554034583378592256300201951104681217463693) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_35ac88f3191f713b : q11EdgeS004G016082P01AtanSeries.hi = N3.frac (-135805394738709170591389082601606374948406539758419299973370132858425702230681977689342249831598167109260303786661344256471206325378395559055886470075017843) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P01AtanSeries_exact : atser q11EdgeS004G016082P01AtanRatio = q11EdgeS004G016082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G016082P01AtanRatio q11EdgeS004G016082P01AtanDown q11EdgeS004G016082P01AtanUp q11EdgeS004G016082P01AtanH0 q11EdgeS004G016082P01AtanP6 q11EdgeS004G016082P01AtanSeries
    q11EdgeS004G016082P01AtanDown_exact q11EdgeS004G016082P01AtanUp_exact q11EdgeS004G016082P01AtanH0_exact q11EdgeS004G016082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P01AtanDown = N3.frac (-35651900253) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G016082P01AtanUp = N3.frac (-71303800505) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G016082P01AtanH0 = N3.frac (969507839909026804250940700708792228254259307559594934017289738495164463216888307686012551761701830335478687160480189093) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bebd3830e24f00a5
  have hBridge7 : q11EdgeS004G016082P01AtanP6 = N3.frac (4216889233402654474307061978335736230080100143548210393802662404363395665885317780557230359432624835600955887158407213366947441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_56df9fcff029c416
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-35651900253 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35651900252 rfl
  have hBridge11 : q11EdgeS004G016082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-35651900253 : Int) * (969507839909026804250940700708792228254259307559594934017289738495164463216888307686012551761701830335478687160480189093 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-34564796802938116219457894243087786921822461155511527440668530334230057765438789450663692738714193080648015681652831505126214540529 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanH0) = N3.frac (-34564796802938116219457894243087786921822461155511527440668530334230057765438789450663692738714193080648015681652831505126214540529) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G016082P01AtanDown) = N3.frac (35651900253) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-35651900253) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (35651900253 : Int) * (4216889233402654474307061978335736230080100143548210393802662404363395665885317780557230359432624835600955887158407213366947441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (150340114327221073103419524945114515020133988518031778456510369406196934244515864449633719532435278312815802600424657581314098453625602573 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G016082P01AtanDown) * q11EdgeS004G016082P01AtanP6) = N3.frac (150340114327221073103419524945114515020133988518031778456510369406196934244515864449633719532435278312815802600424657581314098453625602573) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (150340114327221073103419524945114515020133988518031778456510369406196934244515864449633719532435278312815802600424657581314098453625602573 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (150340114327221073103419524945114515020133988518031778456510369406196934244515864449633719532435278312815802600424657581314098453625602573 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G016082P01AtanDown) * q11EdgeS004G016082P01AtanP6) / (13 : Rat)) = N3.frac (150340114327221073103419524945114515020133988518031778456510369406196934244515864449633719532435278312815802600424657581314098453625602573) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-34564796802938116219457894243087786921822461155511527440668530334230057765438789450663692738714193080648015681652831505126214540529 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (150340114327221073103419524945114515020133988518031778456510369406196934244515864449633719532435278312815802600424657581314098453625602573 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-135805394740616555822800007764721445603793628033738411094710014961895367721074255611469035946790127805475415211490554034583378592256300201951104681217463693 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanH0) - (((-q11EdgeS004G016082P01AtanDown) * q11EdgeS004G016082P01AtanP6) / (13 : Rat))) = N3.frac (-135805394740616555822800007764721445603793628033738411094710014961895367721074255611469035946790127805475415211490554034583378592256300201951104681217463693) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-34564796802938116219457894243087786921822461155511527440668530334230057765438789450663692738714193080648015681652831505126214540529 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (150340114327221073103419524945114515020133988518031778456510369406196934244515864449633719532435278312815802600424657581314098453625602573 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-135805394740616440060911975804495155970759420295561845591538856077425956208089812839829667669574501587511375236326253166415376265269962590095295389503482483 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanH0) + (((-q11EdgeS004G016082P01AtanDown) * q11EdgeS004G016082P01AtanP6) / (13 : Rat))) = N3.frac (-135805394740616440060911975804495155970759420295561845591538856077425956208089812839829667669574501587511375236326253166415376265269962590095295389503482483) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-71303800505 : Int) * 549755813888 - (-35651900253 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G016082P01AtanUp - q11EdgeS004G016082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-135805394740616440060911975804495155970759420295561845591538856077425956208089812839829667669574501587511375236326253166415376265269962590095295389503482483 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-135805394738709170591389082601606374948406539758419299973370132858425702230681977689342249831598167109260303786661344256471206325378395559055886470075017843 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanH0) + (((-q11EdgeS004G016082P01AtanDown) * q11EdgeS004G016082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G016082P01AtanUp - q11EdgeS004G016082P01AtanDown)) = N3.frac (-135805394738709170591389082601606374948406539758419299973370132858425702230681977689342249831598167109260303786661344256471206325378395559055886470075017843) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G016082P01AtanSeries.lo = N3.frac (-135805394740616555822800007764721445603793628033738411094710014961895367721074255611469035946790127805475415211490554034583378592256300201951104681217463693) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_186d281fe3b7d065
  have hBridge53 : q11EdgeS004G016082P01AtanSeries.hi = N3.frac (-135805394738709170591389082601606374948406539758419299973370132858425702230681977689342249831598167109260303786661344256471206325378395559055886470075017843) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_35ac88f3191f713b
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-135805394740616555822800007764721445603793628033738411094710014961895367721074255611469035946790127805475415211490554034583378592256300201951104681217463693 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-135805394740616555822800007764721445603793628033738411094710014961895367721074255611469035946790127805475415211490554034583378592256300201951104681217463693 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanH0) - (((-q11EdgeS004G016082P01AtanDown) * q11EdgeS004G016082P01AtanP6) / (13 : Rat))) = q11EdgeS004G016082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-135805394738709170591389082601606374948406539758419299973370132858425702230681977689342249831598167109260303786661344256471206325378395559055886470075017843 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-135805394738709170591389082601606374948406539758419299973370132858425702230681977689342249831598167109260303786661344256471206325378395559055886470075017843 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G016082P01AtanDown * q11EdgeS004G016082P01AtanH0) + (((-q11EdgeS004G016082P01AtanDown) * q11EdgeS004G016082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G016082P01AtanUp - q11EdgeS004G016082P01AtanDown)) = q11EdgeS004G016082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c0fa9032ff5e9fe4 : q11EdgeS004G016082P01AtanShifted.lo = N3.frac (79774261421094043246988511367945733589658215728760324214132776171663937312716747671838441738330808885315164149332018546175356277265316923111191852501654726667772514042371) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0466b7a5e68f4f9d : q11EdgeS004G016082P01AtanShifted.hi = N3.frac (15954852284255189135571484433817068298875558286336910275913254751846953236261741977150736849072271613699681572099239040529117968561076246384982571290278490732375082106777) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P01AtanShifted_exact : atanS q11EdgeS004G016082P01AtanReduced = q11EdgeS004G016082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G016082P01AtanReduced q11EdgeS004G016082P01AtanRatio q11EdgeS004G016082P01AtanIndex q11EdgeS004G016082P01AtanSeries q11EdgeS004G016082P01AtanShifted
    q11EdgeS004G016082P01AtanIndex_exact q11EdgeS004G016082P01AtanRatio_exact q11EdgeS004G016082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G016082P01AtanSeries.lo = N3.frac (-135805394740616555822800007764721445603793628033738411094710014961895367721074255611469035946790127805475415211490554034583378592256300201951104681217463693) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_186d281fe3b7d065
  have hBridge9 : q11EdgeS004G016082P01AtanSeries.hi = N3.frac (-135805394738709170591389082601606374948406539758419299973370132858425702230681977689342249831598167109260303786661344256471206325378395559055886470075017843) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_35ac88f3191f713b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-135805394740616555822800007764721445603793628033738411094710014961895367721074255611469035946790127805475415211490554034583378592256300201951104681217463693 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (79774261421094043246988511367945733589658215728760324214132776171663937312716747671838441738330808885315164149332018546175356277265316923111191852501654726667772514042371 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G016082P01AtanSeries.lo) = N3.frac (79774261421094043246988511367945733589658215728760324214132776171663937312716747671838441738330808885315164149332018546175356277265316923111191852501654726667772514042371) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-135805394738709170591389082601606374948406539758419299973370132858425702230681977689342249831598167109260303786661344256471206325378395559055886470075017843 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (15954852284255189135571484433817068298875558286336910275913254751846953236261741977150736849072271613699681572099239040529117968561076246384982571290278490732375082106777 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G016082P01AtanSeries.hi) = N3.frac (15954852284255189135571484433817068298875558286336910275913254751846953236261741977150736849072271613699681572099239040529117968561076246384982571290278490732375082106777) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G016082P01AtanShifted.lo = N3.frac (79774261421094043246988511367945733589658215728760324214132776171663937312716747671838441738330808885315164149332018546175356277265316923111191852501654726667772514042371) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c0fa9032ff5e9fe4
  have hBridge21 : q11EdgeS004G016082P01AtanShifted.hi = N3.frac (15954852284255189135571484433817068298875558286336910275913254751846953236261741977150736849072271613699681572099239040529117968561076246384982571290278490732375082106777) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0466b7a5e68f4f9d
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (79774261421094043246988511367945733589658215728760324214132776171663937312716747671838441738330808885315164149332018546175356277265316923111191852501654726667772514042371 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (79774261421094043246988511367945733589658215728760324214132776171663937312716747671838441738330808885315164149332018546175356277265316923111191852501654726667772514042371 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G016082P01AtanSeries.lo) = q11EdgeS004G016082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (15954852284255189135571484433817068298875558286336910275913254751846953236261741977150736849072271613699681572099239040529117968561076246384982571290278490732375082106777 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (15954852284255189135571484433817068298875558286336910275913254751846953236261741977150736849072271613699681572099239040529117968561076246384982571290278490732375082106777 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G016082P01AtanSeries.hi) = q11EdgeS004G016082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G016082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f3beaf693f38e2f5 : q11EdgeS004G016082P01AtanPositive.lo = N3.frac (46874392991516558178808313276321273869444300692428081471829210327017568123831307210698129111485148502095340199813339883109741665390019932562239032384349721462408228798567) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b8b184ea3a3d2c57 : q11EdgeS004G016082P01AtanPositive.hi = N3.frac (234371964957764693325910435678383195883497232389711981555636940179717113046791703424713087139835039017096881161164173820220857655066972941070786061441075957855454909660669) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P01AtanPositive_exact : atanP q11EdgeS004G016082P01AtanMagnitude = q11EdgeS004G016082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G016082P01AtanMagnitude q11EdgeS004G016082P01AtanReduced q11EdgeS004G016082P01AtanShifted q11EdgeS004G016082P01AtanPositive
    q11EdgeS004G016082P01AtanReduced_exact q11EdgeS004G016082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P01AtanMagnitude = N3.frac (37438447700631389) (15779665429687500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15779665429687500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15779665429687499 rfl
  have hInt7 : (1 : Int) * 15779665429687500 < (37438447700631389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21658782270943888 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G016082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G016082P01AtanShifted.lo = N3.frac (79774261421094043246988511367945733589658215728760324214132776171663937312716747671838441738330808885315164149332018546175356277265316923111191852501654726667772514042371) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c0fa9032ff5e9fe4
  have hBridge24 : q11EdgeS004G016082P01AtanShifted.hi = N3.frac (15954852284255189135571484433817068298875558286336910275913254751846953236261741977150736849072271613699681572099239040529117968561076246384982571290278490732375082106777) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0466b7a5e68f4f9d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) - (15954852284255189135571484433817068298875558286336910275913254751846953236261741977150736849072271613699681572099239040529117968561076246384982571290278490732375082106777 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (46874392991516558178808313276321273869444300692428081471829210327017568123831307210698129111485148502095340199813339883109741665390019932562239032384349721462408228798567 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082P01AtanShifted.hi) = N3.frac (46874392991516558178808313276321273869444300692428081471829210327017568123831307210698129111485148502095340199813339883109741665390019932562239032384349721462408228798567) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (79774261421094043246988511367945733589658215728760324214132776171663937312716747671838441738330808885315164149332018546175356277265316923111191852501654726667772514042371 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (234371964957764693325910435678383195883497232389711981555636940179717113046791703424713087139835039017096881161164173820220857655066972941070786061441075957855454909660669 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082P01AtanShifted.lo) = N3.frac (234371964957764693325910435678383195883497232389711981555636940179717113046791703424713087139835039017096881161164173820220857655066972941070786061441075957855454909660669) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G016082P01AtanPositive.lo = N3.frac (46874392991516558178808313276321273869444300692428081471829210327017568123831307210698129111485148502095340199813339883109741665390019932562239032384349721462408228798567) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f3beaf693f38e2f5
  have hBridge46 : q11EdgeS004G016082P01AtanPositive.hi = N3.frac (234371964957764693325910435678383195883497232389711981555636940179717113046791703424713087139835039017096881161164173820220857655066972941070786061441075957855454909660669) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8b184ea3a3d2c57
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (46874392991516558178808313276321273869444300692428081471829210327017568123831307210698129111485148502095340199813339883109741665390019932562239032384349721462408228798567 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (46874392991516558178808313276321273869444300692428081471829210327017568123831307210698129111485148502095340199813339883109741665390019932562239032384349721462408228798567 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082P01AtanShifted.hi) = q11EdgeS004G016082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (234371964957764693325910435678383195883497232389711981555636940179717113046791703424713087139835039017096881161164173820220857655066972941070786061441075957855454909660669 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (234371964957764693325910435678383195883497232389711981555636940179717113046791703424713087139835039017096881161164173820220857655066972941070786061441075957855454909660669 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082P01AtanShifted.lo) = q11EdgeS004G016082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G016082P01AtanValue_exact : atanI q11EdgeS004G016082P01AtanArgument = q11EdgeS004G016082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G016082P01AtanArgument q11EdgeS004G016082P01AtanMagnitude q11EdgeS004G016082P01AtanPositive q11EdgeS004G016082P01AtanValue
    q11EdgeS004G016082P01AtanMagnitude_exact q11EdgeS004G016082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P01AtanArgument = N3.frac (37438447700631389) (15779665429687500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15779665429687500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15779665429687499 rfl
  have hInt7 : (0 : Int) * 15779665429687500 ≤ (37438447700631389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37438447700631389 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G016082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082P01AtanPositive.lo = N3.frac (46874392991516558178808313276321273869444300692428081471829210327017568123831307210698129111485148502095340199813339883109741665390019932562239032384349721462408228798567) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f3beaf693f38e2f5
  have hBridge10 : q11EdgeS004G016082P01AtanPositive.hi = N3.frac (234371964957764693325910435678383195883497232389711981555636940179717113046791703424713087139835039017096881161164173820220857655066972941070786061441075957855454909660669) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8b184ea3a3d2c57
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1288526982969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (46874392991516558178808313276321273869444300692428081471829210327017568123831307210698129111485148502095340199813339883109741665390019932562239032384349721462408228798567 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8486143411137315835893152597816691408815211267210628333904843116982942833436186436262136292897162682031285135340015516373241258912878574412832788621474839329442986196992 rfl
  have hInt13 : (46874392991516558178808313276321273869444300692428081471829210327017568123831307210698129111485148502095340199813339883109741665390019932562239032384349721462408228798567 : Int) * 1099511627776 < ((1288526982969 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31512196414351429426352976388077189833480427015127114027823363175305020181713706501215321744434747246045345367732343261461554563870706367559601978431325160670557013803007 rfl
  have hBridge14 : (rdn q11EdgeS004G016082P01AtanPositive.lo) = N3.frac (1288526982969) 1099511627776 := root129_rdn_cert (1288526982969 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1288526982971 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (234371964957764693325910435678383195883497232389711981555636940179717113046791703424713087139835039017096881161164173820220857655066972941070786061441075957855454909660669 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 42442856888796271147912093155732676747750216454820560718806133491172941686421070749838241146810913967950894220909731063020290131366650376533661276429601841973199995142143 rfl
  have hInt17 : (234371964957764693325910435678383195883497232389711981555636940179717113046791703424713087139835039017096881161164173820220857655066972941070786061441075957855454909660669 : Int) * 1099511627776 ≤ (1288526982971 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 157548842238647455163318551773736729463727974956868151089834897970266873389328393937549049039848635672432258294452062826153688982551274333328512558834398158026800004857856 rfl
  have hBridge18 : (rup q11EdgeS004G016082P01AtanPositive.hi) = N3.frac (1288526982971) 1099511627776 := root129_rup_cert (1288526982971 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G016082P01AtanValue.lo = N3.frac (1288526982969) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G016082P01AtanValue.hi = N3.frac (1288526982971) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288526982969 : Int) * 1099511627776 = (1288526982969 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G016082P01AtanPositive.lo) = q11EdgeS004G016082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1288526982971 : Int) * 1099511627776 = (1288526982971 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G016082P01AtanPositive.hi) = q11EdgeS004G016082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G016082P01 : EV := ⟨⟨((60813563299 : Rat) / 274877906944), ((15203390825 : Rat) / 68719476736)⟩, ⟨((43532700149 : Rat) / 68719476736), ((696523202385 : Rat) / 1099511627776)⟩, ⟨((1288526982969 : Rat) / 1099511627776), ((1288526982971 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G016082P01AtU_exact : edge q11EdgeS004G016082P01U q11EdgeS004G016082Y = q11EdgeS004G016082P01 := by
  refine q11Edge082_exact q11EdgeS004G016082P01U q11EdgeS004G016082Y q11EdgeS004G016082P01LogArgument q11EdgeS004G016082P01AtanArgument q11EdgeS004G016082P01LogValue q11EdgeS004G016082P01AtanValue q11EdgeS004G016082P01
    q11EdgeS004G016082P01LogArgument_exact q11EdgeS004G016082P01AtanArgument_exact q11EdgeS004G016082P01LogValue_exact q11EdgeS004G016082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P01U = N3.frac (37438447700631389) (21562885464305000) := rfl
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
  have hInt17 : 0 < (21562885464305000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21562885464304999 rfl
  have hInt18 : (0 : Int) * 21562885464305000 ≤ (37438447700631389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37438447700631389 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G016082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (8625154185722 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8625154185721 rfl
  have hInt22 : (0 : Int) * 8625154185722 ≤ (6311866171875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6311866171875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G016082P01LogValue.lo = N3.frac (43532700149) (34359738368) := rfl
  have hBridge25 : q11EdgeS004G016082P01LogValue.hi = N3.frac (696523202385) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (43532700149 : Int) * (68719476736 : Int) = (43532700149 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P01LogValue.lo) = N3.frac (43532700149) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (696523202385 : Int) * (1099511627776 : Int) = (696523202385 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P01LogValue.hi) = N3.frac (696523202385) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G016082P01AtanValue.lo = N3.frac (1288526982969) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G016082P01AtanValue.hi = N3.frac (1288526982971) (1099511627776) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((43532700149 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-25186776587 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P01LogValue.lo) - (1 : Rat)) = N3.frac (-25186776587) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1481790206025340005908480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (37438447700631389 : Int) * (-25186776587 : Int) * (1481790206025340005908480000 : Int) = (-942953817999886653582489343 : Int) * 21562885464305000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS004G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P01LogValue.lo) - (1 : Rat))) = N3.frac (-942953817999886653582489343) (1481790206025340005908480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6311866171875 : Int) * (1288526982969 : Int) * (9483457318562176037814272 : Int) = (8133009875350185351796875 : Int) * 8625154185722 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G016082Y * q11EdgeS004G016082P01AtanValue.lo) = N3.frac (8133009875350185351796875) (9483457318562176037814272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1481790206025340005908480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5927160824101360023633920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-942953817999886653582489343 : Int) * 9483457318562176037814272 + (8133009875350185351796875 : Int) * 1481790206025340005908480000) * (5927160824101360023633920000 : Int) = (1311315900094319230543089503 : Int) * 1481790206025340005908480000 * 9483457318562176037814272 := rfl
  have hBridge57 : ((q11EdgeS004G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P01AtanValue.lo)) = N3.frac (1311315900094319230543089503) (5927160824101360023633920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((696523202385 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-402988425391 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P01LogValue.hi) - (1 : Rat)) = N3.frac (-402988425391) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (23708643296405440094535680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (37438447700631389 : Int) * (-402988425391 : Int) * (23708643296405440094535680000 : Int) = (-15087261087960748009619198099 : Int) * 21562885464305000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P01LogValue.hi) - (1 : Rat))) = N3.frac (-15087261087960748009619198099) (23708643296405440094535680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6311866171875 : Int) * (1288526982971 : Int) * (9483457318562176037814272 : Int) = (8133009875362809084140625 : Int) * 8625154185722 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G016082Y * q11EdgeS004G016082P01AtanValue.hi) = N3.frac (8133009875362809084140625) (9483457318562176037814272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (23708643296405440094535680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (23708643296405440094535680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-15087261087960748009619198099 : Int) * 9483457318562176037814272 + (8133009875362809084140625 : Int) * 23708643296405440094535680000) * (23708643296405440094535680000 : Int) = (5245263600446274700732364401 : Int) * 23708643296405440094535680000 * 9483457318562176037814272 := rfl
  have hBridge77 : ((q11EdgeS004G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P01AtanValue.hi)) = N3.frac (5245263600446274700732364401) (23708643296405440094535680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5927160824101360023633920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (243254253196 : Int) * 5927160824101360023633920000 ≤ (1311315900094319230543089503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1891278748014036257580515328 rfl
  have hInt80 : (1311315900094319230543089503 : Int) * 1099511627776 < ((243254253196 : Int)+1) * 5927160824101360023633920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4035882076087323766053404671 rfl
  have hBridge81 : (rdn ((q11EdgeS004G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P01AtanValue.lo))) = N3.frac (243254253196) 1099511627776 := root129_rdn_cert (243254253196 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (23708643296405440094535680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((243254253200 : Int)-1) * 23708643296405440094535680000 < (5245263600446274700732364401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12303044920280442809064882175 rfl
  have hInt84 : (5245263600446274700732364401 : Int) * 1099511627776 ≤ (243254253200 : Int) * 23708643296405440094535680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11405598376124997285470797824 rfl
  have hBridge85 : (rup ((q11EdgeS004G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P01AtanValue.hi))) = N3.frac (243254253200) 1099511627776 := root129_rup_cert (243254253200 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G016082P01.g.lo = N3.frac (60813563299) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (243254253196 : Int) * 274877906944 = (60813563299 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P01AtanValue.lo))) = q11EdgeS004G016082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G016082P01.g.hi = N3.frac (15203390825) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (243254253200 : Int) * 68719476736 = (15203390825 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P01AtanValue.hi))) = q11EdgeS004G016082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G016082P01.l.lo = N3.frac (43532700149) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (43532700149 : Int) * 68719476736 = (43532700149 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P01LogValue.lo) = q11EdgeS004G016082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G016082P01.l.hi = N3.frac (696523202385) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (696523202385 : Int) * 1099511627776 = (696523202385 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P01LogValue.hi) = q11EdgeS004G016082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G016082P01.a.lo = N3.frac (1288526982969) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1288526982969 : Int) * 1099511627776 = (1288526982969 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G016082P01AtanValue.lo = q11EdgeS004G016082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G016082P01.a.hi = N3.frac (1288526982971) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1288526982971 : Int) * 1099511627776 = (1288526982971 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G016082P01AtanValue.hi = q11EdgeS004G016082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G016082P01_exact : edge (q11EdgeS004G016082X - pinnedEdge 1) q11EdgeS004G016082Y = q11EdgeS004G016082P01 := by
  rw [q11EdgeS004G016082P01U_exact]
  exact q11EdgeS004G016082P01AtU_exact

end Li2Lean.P0.Q11Data
end
