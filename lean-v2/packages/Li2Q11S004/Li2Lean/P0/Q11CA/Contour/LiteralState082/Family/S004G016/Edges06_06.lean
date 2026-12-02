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
def q11EdgeS004G016082P06U : Rat := ((5990411071360191 : Rat) / 5390721366076250)
def q11EdgeS004G016082P06LogArgument : Rat := ((25723694935464712987337794036053 : Rat) / 14529938423335495482160407031250)
def q11EdgeS004G016082P06AtanArgument : Rat := ((1996803690453397 : Rat) / 1314972119140625)
theorem q11EdgeS004G016082P06U_exact : q11EdgeS004G016082X - pinnedEdge 6 = q11EdgeS004G016082P06U := by
  have hBridge1 : q11EdgeS004G016082X = N3.frac (11381132437436441) (5390721366076250) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11381132437436441 : Int) * 32 - (32 : Int) * 5390721366076250) * (5390721366076250 : Int) = (5990411071360191 : Int) * 5390721366076250 * 32 := rfl
  have hBridge7 : (q11EdgeS004G016082X - pinnedEdge 6) = N3.frac (5990411071360191) (5390721366076250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G016082P06U = N3.frac (5990411071360191) (5390721366076250) := rfl
  have hInt9 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5990411071360191 : Int) * 5390721366076250 = (5990411071360191 : Int) * 5390721366076250 := rfl
  have hBridge12 : (q11EdgeS004G016082X - pinnedEdge 6) = q11EdgeS004G016082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G016082P06LogArgument_exact : q11EdgeS004G016082P06U ^ 2 + q11EdgeS004G016082Y ^ 2 = q11EdgeS004G016082P06LogArgument := by
  have hBridge1 : q11EdgeS004G016082P06U = N3.frac (5990411071360191) (5390721366076250) := rfl
  have hInt2 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5990411071360191 : Int) * (5990411071360191 : Int) * (29059876846670990964320814062500 : Int) = (35885024803874751349278859556481 : Int) * 5390721366076250 * 5390721366076250 := rfl
  have hBridge6 : (q11EdgeS004G016082P06U * q11EdgeS004G016082P06U) = N3.frac (35885024803874751349278859556481) (29059876846670990964320814062500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P06U ^ 2) = (q11EdgeS004G016082P06U * q11EdgeS004G016082P06U) := pow_two q11EdgeS004G016082P06U
  have hBridge8 : (q11EdgeS004G016082P06U ^ 2) = N3.frac (35885024803874751349278859556481) (29059876846670990964320814062500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
  have hInt10 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74393284727477736868661284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6311866171875 : Int) * (6311866171875 : Int) * (74393284727477736868661284 : Int) = (39839654571659967041015625 : Int) * 8625154185722 * 8625154185722 := rfl
  have hBridge14 : (q11EdgeS004G016082Y * q11EdgeS004G016082Y) = N3.frac (39839654571659967041015625) (74393284727477736868661284) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G016082Y ^ 2) = (q11EdgeS004G016082Y * q11EdgeS004G016082Y) := pow_two q11EdgeS004G016082Y
  have hBridge16 : (q11EdgeS004G016082Y ^ 2) = N3.frac (39839654571659967041015625) (74393284727477736868661284) := hBridge15.trans hBridge14
  have hInt17 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74393284727477736868661284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (14529938423335495482160407031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((35885024803874751349278859556481 : Int) * 74393284727477736868661284 + (39839654571659967041015625 : Int) * 29059876846670990964320814062500) * (14529938423335495482160407031250 : Int) = (25723694935464712987337794036053 : Int) * 29059876846670990964320814062500 * 74393284727477736868661284 := rfl
  have hBridge21 : ((q11EdgeS004G016082P06U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = N3.frac (25723694935464712987337794036053) (14529938423335495482160407031250) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G016082P06LogArgument = N3.frac (25723694935464712987337794036053) (14529938423335495482160407031250) := rfl
  have hInt23 : (14529938423335495482160407031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14529938423335495482160407031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25723694935464712987337794036053 : Int) * 14529938423335495482160407031250 = (25723694935464712987337794036053 : Int) * 14529938423335495482160407031250 := rfl
  have hBridge26 : ((q11EdgeS004G016082P06U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = q11EdgeS004G016082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G016082P06AtanArgument_exact : q11EdgeS004G016082P06U / q11EdgeS004G016082Y = q11EdgeS004G016082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G016082P06U = N3.frac (5990411071360191) (5390721366076250) := rfl
  have hBridge2 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
  have hInt3 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1314972119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6311866171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5990411071360191 : Int) * 8625154185722 * (1314972119140625 : Int) = (1996803690453397 : Int) * 5390721366076250 * (6311866171875 : Int) := rfl
  have hBridge8 : (q11EdgeS004G016082P06U / q11EdgeS004G016082Y) = N3.frac (1996803690453397) (1314972119140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G016082P06AtanArgument = N3.frac (1996803690453397) (1314972119140625) := rfl
  have hInt10 : (1314972119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1314972119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1996803690453397 : Int) * 1314972119140625 = (1996803690453397 : Int) * 1314972119140625 := rfl
  have hBridge13 : (q11EdgeS004G016082P06U / q11EdgeS004G016082Y) = q11EdgeS004G016082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G016082P06LogK : Int := 1
def q11EdgeS004G016082P06LogDown : Rat := ((973283604749 : Rat) / 1099511627776)
def q11EdgeS004G016082P06LogUp : Rat := ((486641802375 : Rat) / 549755813888)
def q11EdgeS004G016082P06LogY : Rat := ((-126228023027 : Rat) / 2072795232525)
theorem q11EdgeS004G016082P06LogK_exact : logRed q11EdgeS004G016082P06LogArgument = q11EdgeS004G016082P06LogK := by
  have hBridge1 : q11EdgeS004G016082P06LogArgument = N3.frac (25723694935464712987337794036053) (14529938423335495482160407031250) := rfl
  have hInt2 : (14529938423335495482160407031250 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4650528305860975272088964394467 : Int) * 25723694935464712987337794036053 + (-8233260729899862669513025868503 : Int) * 14529938423335495482160407031250 = 1 := rfl
  have hBridge4 : q11EdgeS004G016082P06LogArgument.num = (25723694935464712987337794036053 : Int) ∧ q11EdgeS004G016082P06LogArgument.den = (14529938423335495482160407031250 : Nat) := N3.canonical hInt2 (4650528305860975272088964394467) (-8233260729899862669513025868503) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 104 ≤ 25723694935464712987337794036053 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25723694935464712987337794036053 : Nat) < 2 ^ (104 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25723694935464712987337794036053 = 104 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 103 ≤ 14529938423335495482160407031250 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (14529938423335495482160407031250 : Nat) < 2 ^ (103 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 14529938423335495482160407031250 = 103 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (14529938423335495482160407031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25723694935464712987337794036053 : Int) * 1 * (29059876846670990964320814062500 : Int) = (25723694935464712987337794036053 : Int) * 14529938423335495482160407031250 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G016082P06LogArgument / pow2z (1 : Int)) = N3.frac (25723694935464712987337794036053) (29059876846670990964320814062500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (29059876846670990964320814062500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29059876846670990964320814062499 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25723694935464712987337794036053 : Int) * 3 ≤ (4 : Int) * 29059876846670990964320814062500 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39068422580289824895269874141841 rfl
  have hBridge42 : (q11EdgeS004G016082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (29059876846670990964320814062500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29059876846670990964320814062499 rfl
  have hInt45 : (2 : Int) * 29059876846670990964320814062500 ≤ (25723694935464712987337794036053 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19051331113052157033371753983159 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G016082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (104 : Int) - 103 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G016082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G016082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25723694935464712987337794036053 : Int) - (Nat.log2 14529938423335495482160407031250 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G016082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G016082P06LogDown_exact : rdn (q11EdgeS004G016082P06LogArgument / pow2z q11EdgeS004G016082P06LogK) = q11EdgeS004G016082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G016082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G016082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P06LogArgument = N3.frac (25723694935464712987337794036053) (14529938423335495482160407031250) := rfl
  have hInt10 : (14529938423335495482160407031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25723694935464712987337794036053 : Int) * 1 * (29059876846670990964320814062500 : Int) = (25723694935464712987337794036053 : Int) * 14529938423335495482160407031250 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P06LogArgument / pow2z q11EdgeS004G016082P06LogK) = N3.frac (25723694935464712987337794036053) (29059876846670990964320814062500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (29059876846670990964320814062500 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (973283604749 : Int) * 29059876846670990964320814062500 ≤ (25723694935464712987337794036053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16108601554256042105487877395628 rfl
  have hInt18 : (25723694935464712987337794036053 : Int) * 1099511627776 < ((973283604749 : Int)+1) * 29059876846670990964320814062500 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12951275292414948858832936666871 rfl
  have hBridge19 : (rdn (q11EdgeS004G016082P06LogArgument / pow2z q11EdgeS004G016082P06LogK)) = N3.frac (973283604749) 1099511627776 := root129_rdn_cert (973283604749 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082P06LogDown = N3.frac (973283604749) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (973283604749 : Int) * 1099511627776 = (973283604749 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G016082P06LogArgument / pow2z q11EdgeS004G016082P06LogK)) = q11EdgeS004G016082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082P06LogUp_exact : rup (q11EdgeS004G016082P06LogArgument / pow2z q11EdgeS004G016082P06LogK) = q11EdgeS004G016082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G016082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G016082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P06LogArgument = N3.frac (25723694935464712987337794036053) (14529938423335495482160407031250) := rfl
  have hInt10 : (14529938423335495482160407031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25723694935464712987337794036053 : Int) * 1 * (29059876846670990964320814062500 : Int) = (25723694935464712987337794036053 : Int) * 14529938423335495482160407031250 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P06LogArgument / pow2z q11EdgeS004G016082P06LogK) = N3.frac (25723694935464712987337794036053) (29059876846670990964320814062500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (29059876846670990964320814062500 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((973283604750 : Int)-1) * 29059876846670990964320814062500 < (25723694935464712987337794036053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16108601554256042105487877395627 rfl
  have hInt18 : (25723694935464712987337794036053 : Int) * 1099511627776 ≤ (973283604750 : Int) * 29059876846670990964320814062500 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12951275292414948858832936666872 rfl
  have hBridge19 : (rup (q11EdgeS004G016082P06LogArgument / pow2z q11EdgeS004G016082P06LogK)) = N3.frac (973283604750) 1099511627776 := root129_rup_cert (973283604750 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082P06LogUp = N3.frac (486641802375) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (973283604750 : Int) * 549755813888 = (486641802375 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G016082P06LogArgument / pow2z q11EdgeS004G016082P06LogK)) = q11EdgeS004G016082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082P06LogY_exact : logCoordinate q11EdgeS004G016082P06LogDown = q11EdgeS004G016082P06LogY := by
  have hBridge1 : q11EdgeS004G016082P06LogDown = N3.frac (973283604749) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((973283604749 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-126228023027 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G016082P06LogDown - (1 : Rat)) = N3.frac (-126228023027) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((973283604749 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2072795232525 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G016082P06LogDown + (1 : Rat)) = N3.frac (2072795232525) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-126228023027 : Int) * 1099511627776 * (2072795232525 : Int) = (-126228023027 : Int) * 1099511627776 * (2072795232525 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G016082P06LogDown - (1 : Rat)) / (q11EdgeS004G016082P06LogDown + (1 : Rat))) = N3.frac (-126228023027) (2072795232525) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G016082P06LogDown = ((q11EdgeS004G016082P06LogDown - (1 : Rat)) / (q11EdgeS004G016082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G016082P06LogDown = N3.frac (-126228023027) (2072795232525) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G016082P06LogY = N3.frac (-126228023027) (2072795232525) := rfl
  have hInt23 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-126228023027 : Int) * 2072795232525 = (-126228023027 : Int) * 2072795232525 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G016082P06LogDown = q11EdgeS004G016082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G016082P06LogH0 : Rat := ((12541513567567763395790780765394513333003003987985168248192504233703323460974208235747023030972159851963557424251508579837852 : Rat) / 12525994787862762041827734807268125170557101118412063180027207275258157852583606983915182800952302470479128213214874267578125)
def q11EdgeS004G016082P06LogH1 : Rat := ((973970958472848553162876534369804730696004131896500870529919207606016230988390519479621933987718263 : Rat) / 2915408559182115424137338617254866269525242635291321841879188440534218353916747663895821075439453125)
def q11EdgeS004G016082P06LogH2 : Rat := ((136072020253947208097853745027554287300203148773445035884509327252410280672 : Rat) / 678557448801443813304026575669357127957055508640053214239633025354736328125)
def q11EdgeS004G016082P06LogH3 : Rat := ((22627180560726615008287990161389173142254460071343 : Rat) / 157933340036943324614145503281711392977935958203125)
def q11EdgeS004G016082P06LogH4 : Rat := ((585242993332565439219956 : Rat) / 5251253426195784110736875)
def q11EdgeS004G016082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082P06LogP1 : Rat := ((15933513797304842242729 : Rat) / 4296480075978368817875625)
def q11EdgeS004G016082P06LogP2 : Rat := ((253876861928903773369954817656978046553367441 : Rat) / 18459741043279089889965058825135097880537969140625)
def q11EdgeS004G016082P06LogP3 : Rat := ((4045150482360644698042943975626606690924139854712129376301647586489 : Rat) / 79311909600168757399171937415898885085889604905980245820216847119384765625)
def q11EdgeS004G016082P06LogP4 : Rat := ((64453461022867670171301261818102303468816011352158601003467004390905230522616096758888481 : Rat) / 340762039384922582042026591627192161373080308021063591907957090452051495912347129546264801025390625)
def q11EdgeS004G016082P06LogP5 : Rat := ((1026970110491911892789531175552248888942798798374322524035815911041952023374643939325047630090127989513244104649 : Rat) / 1464077312867076082811033938511858786169011819035176215847335915289914554198083933184891496215204184861196804141998291015625)
def q11EdgeS004G016082P06LogP6 : Rat := ((16363242424942556472368383157636414853875816764117210342743171698212125340895366717209623171178881592486567256379626468162638735347121 : Rat) / 6290379004425341103174940109433035229968954476428818740589682411602776596609704647354110797422069271733198621779309718874357345795691013336181640625)
theorem q11EdgeS004G016082P06LogH6_exact : hsum (q11EdgeS004G016082P06LogY ^ 2) 6 0 = q11EdgeS004G016082P06LogH6 := by
  have hBridge1 : q11EdgeS004G016082P06LogY = N3.frac (-126228023027) (2072795232525) := rfl
  have hInt2 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-126228023027 : Int) * (-126228023027 : Int) * (4296480075978368817875625 : Int) = (15933513797304842242729 : Int) * 2072795232525 * 2072795232525 := rfl
  have hBridge6 : (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogY) = N3.frac (15933513797304842242729) (4296480075978368817875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P06LogY ^ 2) = (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogY) := pow_two q11EdgeS004G016082P06LogY
  have hBridge8 : (q11EdgeS004G016082P06LogY ^ 2) = N3.frac (15933513797304842242729) (4296480075978368817875625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G016082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G016082P06LogH5_exact : hsum (q11EdgeS004G016082P06LogY ^ 2) 5 1 = q11EdgeS004G016082P06LogH5 := by
  have hBridge1 : q11EdgeS004G016082P06LogY = N3.frac (-126228023027) (2072795232525) := rfl
  have hInt2 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-126228023027 : Int) * (-126228023027 : Int) * (4296480075978368817875625 : Int) = (15933513797304842242729 : Int) * 2072795232525 * 2072795232525 := rfl
  have hBridge6 : (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogY) = N3.frac (15933513797304842242729) (4296480075978368817875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P06LogY ^ 2) = (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogY) := pow_two q11EdgeS004G016082P06LogY
  have hBridge8 : (q11EdgeS004G016082P06LogY ^ 2) = N3.frac (15933513797304842242729) (4296480075978368817875625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15933513797304842242729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4296480075978368817875625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G016082P06LogY ^ 2) * q11EdgeS004G016082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082P06LogY ^ 2) * q11EdgeS004G016082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082P06LogY ^ 2) * q11EdgeS004G016082P06LogH6)) = q11EdgeS004G016082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P06LogY ^ 2) 5 0 q11EdgeS004G016082P06LogH6 q11EdgeS004G016082P06LogH5 q11EdgeS004G016082P06LogH6_exact hBridge32
theorem q11EdgeS004G016082P06LogH4_exact : hsum (q11EdgeS004G016082P06LogY ^ 2) 4 2 = q11EdgeS004G016082P06LogH4 := by
  have hBridge1 : q11EdgeS004G016082P06LogY = N3.frac (-126228023027) (2072795232525) := rfl
  have hInt2 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-126228023027 : Int) * (-126228023027 : Int) * (4296480075978368817875625 : Int) = (15933513797304842242729 : Int) * 2072795232525 * 2072795232525 := rfl
  have hBridge6 : (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogY) = N3.frac (15933513797304842242729) (4296480075978368817875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P06LogY ^ 2) = (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogY) := pow_two q11EdgeS004G016082P06LogY
  have hBridge8 : (q11EdgeS004G016082P06LogY ^ 2) = N3.frac (15933513797304842242729) (4296480075978368817875625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P06LogH4 = N3.frac (585242993332565439219956) (5251253426195784110736875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47261280835762056996631875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15933513797304842242729 : Int) * (1 : Int) * (47261280835762056996631875 : Int) = (15933513797304842242729 : Int) * 4296480075978368817875625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G016082P06LogY ^ 2) * q11EdgeS004G016082P06LogH5) = N3.frac (15933513797304842242729) (47261280835762056996631875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47261280835762056996631875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5251253426195784110736875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47261280835762056996631875 + (15933513797304842242729 : Int) * 9) * (5251253426195784110736875 : Int) = (585242993332565439219956 : Int) * 9 * 47261280835762056996631875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082P06LogY ^ 2) * q11EdgeS004G016082P06LogH5)) = N3.frac (585242993332565439219956) (5251253426195784110736875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5251253426195784110736875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5251253426195784110736875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (585242993332565439219956 : Int) * 5251253426195784110736875 = (585242993332565439219956 : Int) * 5251253426195784110736875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082P06LogY ^ 2) * q11EdgeS004G016082P06LogH5)) = q11EdgeS004G016082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P06LogY ^ 2) 4 1 q11EdgeS004G016082P06LogH5 q11EdgeS004G016082P06LogH4 q11EdgeS004G016082P06LogH5_exact hBridge32
theorem q11EdgeS004G016082P06LogH3_exact : hsum (q11EdgeS004G016082P06LogY ^ 2) 3 3 = q11EdgeS004G016082P06LogH3 := by
  have hBridge1 : q11EdgeS004G016082P06LogY = N3.frac (-126228023027) (2072795232525) := rfl
  have hInt2 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-126228023027 : Int) * (-126228023027 : Int) * (4296480075978368817875625 : Int) = (15933513797304842242729 : Int) * 2072795232525 * 2072795232525 := rfl
  have hBridge6 : (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogY) = N3.frac (15933513797304842242729) (4296480075978368817875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P06LogY ^ 2) = (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogY) := pow_two q11EdgeS004G016082P06LogY
  have hBridge8 : (q11EdgeS004G016082P06LogY ^ 2) = N3.frac (15933513797304842242729) (4296480075978368817875625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P06LogH3 = N3.frac (22627180560726615008287990161389173142254460071343) (157933340036943324614145503281711392977935958203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P06LogH4 = N3.frac (585242993332565439219956) (5251253426195784110736875) := rfl
  have hInt19 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5251253426195784110736875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22561905719563332087735071897387341853990851171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15933513797304842242729 : Int) * (585242993332565439219956 : Int) * (22561905719563332087735071897387341853990851171875 : Int) = (9324977309040417221845466285975898323372699924 : Int) * 4296480075978368817875625 * 5251253426195784110736875 := rfl
  have hBridge23 : ((q11EdgeS004G016082P06LogY ^ 2) * q11EdgeS004G016082P06LogH4) = N3.frac (9324977309040417221845466285975898323372699924) (22561905719563332087735071897387341853990851171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22561905719563332087735071897387341853990851171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (157933340036943324614145503281711392977935958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22561905719563332087735071897387341853990851171875 + (9324977309040417221845466285975898323372699924 : Int) * 7) * (157933340036943324614145503281711392977935958203125 : Int) = (22627180560726615008287990161389173142254460071343 : Int) * 7 * 22561905719563332087735071897387341853990851171875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082P06LogY ^ 2) * q11EdgeS004G016082P06LogH4)) = N3.frac (22627180560726615008287990161389173142254460071343) (157933340036943324614145503281711392977935958203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (157933340036943324614145503281711392977935958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (157933340036943324614145503281711392977935958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22627180560726615008287990161389173142254460071343 : Int) * 157933340036943324614145503281711392977935958203125 = (22627180560726615008287990161389173142254460071343 : Int) * 157933340036943324614145503281711392977935958203125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082P06LogY ^ 2) * q11EdgeS004G016082P06LogH4)) = q11EdgeS004G016082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P06LogY ^ 2) 3 2 q11EdgeS004G016082P06LogH4 q11EdgeS004G016082P06LogH3 q11EdgeS004G016082P06LogH4_exact hBridge32
theorem q11EdgeS004G016082P06LogH2_exact : hsum (q11EdgeS004G016082P06LogY ^ 2) 2 4 = q11EdgeS004G016082P06LogH2 := by
  have hBridge1 : q11EdgeS004G016082P06LogY = N3.frac (-126228023027) (2072795232525) := rfl
  have hInt2 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-126228023027 : Int) * (-126228023027 : Int) * (4296480075978368817875625 : Int) = (15933513797304842242729 : Int) * 2072795232525 * 2072795232525 := rfl
  have hBridge6 : (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogY) = N3.frac (15933513797304842242729) (4296480075978368817875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P06LogY ^ 2) = (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogY) := pow_two q11EdgeS004G016082P06LogY
  have hBridge8 : (q11EdgeS004G016082P06LogY ^ 2) = N3.frac (15933513797304842242729) (4296480075978368817875625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P06LogH2 = N3.frac (136072020253947208097853745027554287300203148773445035884509327252410280672) (678557448801443813304026575669357127957055508640053214239633025354736328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P06LogH3 = N3.frac (22627180560726615008287990161389173142254460071343) (157933340036943324614145503281711392977935958203125) := rfl
  have hInt19 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (157933340036943324614145503281711392977935958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (678557448801443813304026575669357127957055508640053214239633025354736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15933513797304842242729 : Int) * (22627180560726615008287990161389173142254460071343 : Int) * (678557448801443813304026575669357127957055508640053214239633025354736328125 : Int) = (360530493658445437048429893682861708792047045434393036582722181463015047 : Int) * 4296480075978368817875625 * 157933340036943324614145503281711392977935958203125 := rfl
  have hBridge23 : ((q11EdgeS004G016082P06LogY ^ 2) * q11EdgeS004G016082P06LogH3) = N3.frac (360530493658445437048429893682861708792047045434393036582722181463015047) (678557448801443813304026575669357127957055508640053214239633025354736328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (678557448801443813304026575669357127957055508640053214239633025354736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (678557448801443813304026575669357127957055508640053214239633025354736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 678557448801443813304026575669357127957055508640053214239633025354736328125 + (360530493658445437048429893682861708792047045434393036582722181463015047 : Int) * 5) * (678557448801443813304026575669357127957055508640053214239633025354736328125 : Int) = (136072020253947208097853745027554287300203148773445035884509327252410280672 : Int) * 5 * 678557448801443813304026575669357127957055508640053214239633025354736328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082P06LogY ^ 2) * q11EdgeS004G016082P06LogH3)) = N3.frac (136072020253947208097853745027554287300203148773445035884509327252410280672) (678557448801443813304026575669357127957055508640053214239633025354736328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (678557448801443813304026575669357127957055508640053214239633025354736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (678557448801443813304026575669357127957055508640053214239633025354736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136072020253947208097853745027554287300203148773445035884509327252410280672 : Int) * 678557448801443813304026575669357127957055508640053214239633025354736328125 = (136072020253947208097853745027554287300203148773445035884509327252410280672 : Int) * 678557448801443813304026575669357127957055508640053214239633025354736328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082P06LogY ^ 2) * q11EdgeS004G016082P06LogH3)) = q11EdgeS004G016082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P06LogY ^ 2) 2 3 q11EdgeS004G016082P06LogH3 q11EdgeS004G016082P06LogH2 q11EdgeS004G016082P06LogH3_exact hBridge32
theorem q11EdgeS004G016082P06LogH1_exact : hsum (q11EdgeS004G016082P06LogY ^ 2) 1 5 = q11EdgeS004G016082P06LogH1 := by
  have hBridge1 : q11EdgeS004G016082P06LogY = N3.frac (-126228023027) (2072795232525) := rfl
  have hInt2 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-126228023027 : Int) * (-126228023027 : Int) * (4296480075978368817875625 : Int) = (15933513797304842242729 : Int) * 2072795232525 * 2072795232525 := rfl
  have hBridge6 : (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogY) = N3.frac (15933513797304842242729) (4296480075978368817875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P06LogY ^ 2) = (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogY) := pow_two q11EdgeS004G016082P06LogY
  have hBridge8 : (q11EdgeS004G016082P06LogY ^ 2) = N3.frac (15933513797304842242729) (4296480075978368817875625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P06LogH1 = N3.frac (973970958472848553162876534369804730696004131896500870529919207606016230988390519479621933987718263) (2915408559182115424137338617254866269525242635291321841879188440534218353916747663895821075439453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P06LogH2 = N3.frac (136072020253947208097853745027554287300203148773445035884509327252410280672) (678557448801443813304026575669357127957055508640053214239633025354736328125) := rfl
  have hInt19 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (678557448801443813304026575669357127957055508640053214239633025354736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2915408559182115424137338617254866269525242635291321841879188440534218353916747663895821075439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15933513797304842242729 : Int) * (136072020253947208097853745027554287300203148773445035884509327252410280672 : Int) * (2915408559182115424137338617254866269525242635291321841879188440534218353916747663895821075439453125 : Int) = (2168105412143411783763661951515974187589920132726923236856394094610113016141298181014908841233888 : Int) * 4296480075978368817875625 * 678557448801443813304026575669357127957055508640053214239633025354736328125 := rfl
  have hBridge23 : ((q11EdgeS004G016082P06LogY ^ 2) * q11EdgeS004G016082P06LogH2) = N3.frac (2168105412143411783763661951515974187589920132726923236856394094610113016141298181014908841233888) (2915408559182115424137338617254866269525242635291321841879188440534218353916747663895821075439453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2915408559182115424137338617254866269525242635291321841879188440534218353916747663895821075439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2915408559182115424137338617254866269525242635291321841879188440534218353916747663895821075439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2915408559182115424137338617254866269525242635291321841879188440534218353916747663895821075439453125 + (2168105412143411783763661951515974187589920132726923236856394094610113016141298181014908841233888 : Int) * 3) * (2915408559182115424137338617254866269525242635291321841879188440534218353916747663895821075439453125 : Int) = (973970958472848553162876534369804730696004131896500870529919207606016230988390519479621933987718263 : Int) * 3 * 2915408559182115424137338617254866269525242635291321841879188440534218353916747663895821075439453125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082P06LogY ^ 2) * q11EdgeS004G016082P06LogH2)) = N3.frac (973970958472848553162876534369804730696004131896500870529919207606016230988390519479621933987718263) (2915408559182115424137338617254866269525242635291321841879188440534218353916747663895821075439453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2915408559182115424137338617254866269525242635291321841879188440534218353916747663895821075439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2915408559182115424137338617254866269525242635291321841879188440534218353916747663895821075439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (973970958472848553162876534369804730696004131896500870529919207606016230988390519479621933987718263 : Int) * 2915408559182115424137338617254866269525242635291321841879188440534218353916747663895821075439453125 = (973970958472848553162876534369804730696004131896500870529919207606016230988390519479621933987718263 : Int) * 2915408559182115424137338617254866269525242635291321841879188440534218353916747663895821075439453125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082P06LogY ^ 2) * q11EdgeS004G016082P06LogH2)) = q11EdgeS004G016082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P06LogY ^ 2) 1 4 q11EdgeS004G016082P06LogH2 q11EdgeS004G016082P06LogH1 q11EdgeS004G016082P06LogH2_exact hBridge32
theorem q11EdgeS004G016082P06LogH0_exact : hsum (q11EdgeS004G016082P06LogY ^ 2) 0 6 = q11EdgeS004G016082P06LogH0 := by
  have hBridge1 : q11EdgeS004G016082P06LogY = N3.frac (-126228023027) (2072795232525) := rfl
  have hInt2 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-126228023027 : Int) * (-126228023027 : Int) * (4296480075978368817875625 : Int) = (15933513797304842242729 : Int) * 2072795232525 * 2072795232525 := rfl
  have hBridge6 : (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogY) = N3.frac (15933513797304842242729) (4296480075978368817875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P06LogY ^ 2) = (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogY) := pow_two q11EdgeS004G016082P06LogY
  have hBridge8 : (q11EdgeS004G016082P06LogY ^ 2) = N3.frac (15933513797304842242729) (4296480075978368817875625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P06LogH0 = N3.frac (12541513567567763395790780765394513333003003987985168248192504233703323460974208235747023030972159851963557424251508579837852) (12525994787862762041827734807268125170557101118412063180027207275258157852583606983915182800952302470479128213214874267578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P06LogH1 = N3.frac (973970958472848553162876534369804730696004131896500870529919207606016230988390519479621933987718263) (2915408559182115424137338617254866269525242635291321841879188440534218353916747663895821075439453125) := rfl
  have hInt19 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2915408559182115424137338617254866269525242635291321841879188440534218353916747663895821075439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12525994787862762041827734807268125170557101118412063180027207275258157852583606983915182800952302470479128213214874267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15933513797304842242729 : Int) * (973970958472848553162876534369804730696004131896500870529919207606016230988390519479621933987718263 : Int) * (12525994787862762041827734807268125170557101118412063180027207275258157852583606983915182800952302470479128213214874267578125 : Int) = (15518779705001353963045958126388162445902869573105068165296958445165608390601251831840230019857381484429211036634312259727 : Int) * 4296480075978368817875625 * 2915408559182115424137338617254866269525242635291321841879188440534218353916747663895821075439453125 := rfl
  have hBridge23 : ((q11EdgeS004G016082P06LogY ^ 2) * q11EdgeS004G016082P06LogH1) = N3.frac (15518779705001353963045958126388162445902869573105068165296958445165608390601251831840230019857381484429211036634312259727) (12525994787862762041827734807268125170557101118412063180027207275258157852583606983915182800952302470479128213214874267578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12525994787862762041827734807268125170557101118412063180027207275258157852583606983915182800952302470479128213214874267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12525994787862762041827734807268125170557101118412063180027207275258157852583606983915182800952302470479128213214874267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12525994787862762041827734807268125170557101118412063180027207275258157852583606983915182800952302470479128213214874267578125 + (15518779705001353963045958126388162445902869573105068165296958445165608390601251831840230019857381484429211036634312259727 : Int) * 1) * (12525994787862762041827734807268125170557101118412063180027207275258157852583606983915182800952302470479128213214874267578125 : Int) = (12541513567567763395790780765394513333003003987985168248192504233703323460974208235747023030972159851963557424251508579837852 : Int) * 1 * 12525994787862762041827734807268125170557101118412063180027207275258157852583606983915182800952302470479128213214874267578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082P06LogY ^ 2) * q11EdgeS004G016082P06LogH1)) = N3.frac (12541513567567763395790780765394513333003003987985168248192504233703323460974208235747023030972159851963557424251508579837852) (12525994787862762041827734807268125170557101118412063180027207275258157852583606983915182800952302470479128213214874267578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12525994787862762041827734807268125170557101118412063180027207275258157852583606983915182800952302470479128213214874267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12525994787862762041827734807268125170557101118412063180027207275258157852583606983915182800952302470479128213214874267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12541513567567763395790780765394513333003003987985168248192504233703323460974208235747023030972159851963557424251508579837852 : Int) * 12525994787862762041827734807268125170557101118412063180027207275258157852583606983915182800952302470479128213214874267578125 = (12541513567567763395790780765394513333003003987985168248192504233703323460974208235747023030972159851963557424251508579837852 : Int) * 12525994787862762041827734807268125170557101118412063180027207275258157852583606983915182800952302470479128213214874267578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082P06LogY ^ 2) * q11EdgeS004G016082P06LogH1)) = q11EdgeS004G016082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P06LogY ^ 2) 0 5 q11EdgeS004G016082P06LogH1 q11EdgeS004G016082P06LogH0 q11EdgeS004G016082P06LogH1_exact hBridge32
theorem q11EdgeS004G016082P06LogP0_exact : (q11EdgeS004G016082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G016082P06LogP0 := by
  have hBridge1 : q11EdgeS004G016082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G016082P06LogP1_exact : (q11EdgeS004G016082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G016082P06LogP1 := by
  have hBridge1 : q11EdgeS004G016082P06LogP1 = N3.frac (15933513797304842242729) (4296480075978368817875625) := rfl
  have hBridge2 : q11EdgeS004G016082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082P06LogY = N3.frac (-126228023027) (2072795232525) := rfl
  have hInt4 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-126228023027 : Int) * (-126228023027 : Int) * (4296480075978368817875625 : Int) = (15933513797304842242729 : Int) * 2072795232525 * 2072795232525 := rfl
  have hBridge8 : (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogY) = N3.frac (15933513797304842242729) (4296480075978368817875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P06LogY ^ 2) = (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogY) := pow_two q11EdgeS004G016082P06LogY
  have hBridge10 : (q11EdgeS004G016082P06LogY ^ 2) = N3.frac (15933513797304842242729) (4296480075978368817875625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (15933513797304842242729 : Int) * (4296480075978368817875625 : Int) = (15933513797304842242729 : Int) * 1 * 4296480075978368817875625 := rfl
  have hBridge15 : (q11EdgeS004G016082P06LogP0 * (q11EdgeS004G016082P06LogY ^ 2)) = N3.frac (15933513797304842242729) (4296480075978368817875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15933513797304842242729 : Int) * 4296480075978368817875625 = (15933513797304842242729 : Int) * 4296480075978368817875625 := rfl
  have hBridge19 : (q11EdgeS004G016082P06LogP0 * (q11EdgeS004G016082P06LogY ^ 2)) = q11EdgeS004G016082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P06LogY ^ 2) 0 q11EdgeS004G016082P06LogP0 q11EdgeS004G016082P06LogP1 q11EdgeS004G016082P06LogP0_exact hBridge19
theorem q11EdgeS004G016082P06LogP2_exact : (q11EdgeS004G016082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G016082P06LogP2 := by
  have hBridge1 : q11EdgeS004G016082P06LogP2 = N3.frac (253876861928903773369954817656978046553367441) (18459741043279089889965058825135097880537969140625) := rfl
  have hBridge2 : q11EdgeS004G016082P06LogP1 = N3.frac (15933513797304842242729) (4296480075978368817875625) := rfl
  have hBridge3 : q11EdgeS004G016082P06LogY = N3.frac (-126228023027) (2072795232525) := rfl
  have hInt4 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-126228023027 : Int) * (-126228023027 : Int) * (4296480075978368817875625 : Int) = (15933513797304842242729 : Int) * 2072795232525 * 2072795232525 := rfl
  have hBridge8 : (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogY) = N3.frac (15933513797304842242729) (4296480075978368817875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P06LogY ^ 2) = (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogY) := pow_two q11EdgeS004G016082P06LogY
  have hBridge10 : (q11EdgeS004G016082P06LogY ^ 2) = N3.frac (15933513797304842242729) (4296480075978368817875625) := hBridge9.trans hBridge8
  have hInt11 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18459741043279089889965058825135097880537969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15933513797304842242729 : Int) * (15933513797304842242729 : Int) * (18459741043279089889965058825135097880537969140625 : Int) = (253876861928903773369954817656978046553367441 : Int) * 4296480075978368817875625 * 4296480075978368817875625 := rfl
  have hBridge15 : (q11EdgeS004G016082P06LogP1 * (q11EdgeS004G016082P06LogY ^ 2)) = N3.frac (253876861928903773369954817656978046553367441) (18459741043279089889965058825135097880537969140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18459741043279089889965058825135097880537969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18459741043279089889965058825135097880537969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (253876861928903773369954817656978046553367441 : Int) * 18459741043279089889965058825135097880537969140625 = (253876861928903773369954817656978046553367441 : Int) * 18459741043279089889965058825135097880537969140625 := rfl
  have hBridge19 : (q11EdgeS004G016082P06LogP1 * (q11EdgeS004G016082P06LogY ^ 2)) = q11EdgeS004G016082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P06LogY ^ 2) 1 q11EdgeS004G016082P06LogP1 q11EdgeS004G016082P06LogP2 q11EdgeS004G016082P06LogP1_exact hBridge19
theorem q11EdgeS004G016082P06LogP3_exact : (q11EdgeS004G016082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G016082P06LogP3 := by
  have hBridge1 : q11EdgeS004G016082P06LogP3 = N3.frac (4045150482360644698042943975626606690924139854712129376301647586489) (79311909600168757399171937415898885085889604905980245820216847119384765625) := rfl
  have hBridge2 : q11EdgeS004G016082P06LogP2 = N3.frac (253876861928903773369954817656978046553367441) (18459741043279089889965058825135097880537969140625) := rfl
  have hBridge3 : q11EdgeS004G016082P06LogY = N3.frac (-126228023027) (2072795232525) := rfl
  have hInt4 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-126228023027 : Int) * (-126228023027 : Int) * (4296480075978368817875625 : Int) = (15933513797304842242729 : Int) * 2072795232525 * 2072795232525 := rfl
  have hBridge8 : (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogY) = N3.frac (15933513797304842242729) (4296480075978368817875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P06LogY ^ 2) = (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogY) := pow_two q11EdgeS004G016082P06LogY
  have hBridge10 : (q11EdgeS004G016082P06LogY ^ 2) = N3.frac (15933513797304842242729) (4296480075978368817875625) := hBridge9.trans hBridge8
  have hInt11 : (18459741043279089889965058825135097880537969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79311909600168757399171937415898885085889604905980245820216847119384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (253876861928903773369954817656978046553367441 : Int) * (15933513797304842242729 : Int) * (79311909600168757399171937415898885085889604905980245820216847119384765625 : Int) = (4045150482360644698042943975626606690924139854712129376301647586489 : Int) * 18459741043279089889965058825135097880537969140625 * 4296480075978368817875625 := rfl
  have hBridge15 : (q11EdgeS004G016082P06LogP2 * (q11EdgeS004G016082P06LogY ^ 2)) = N3.frac (4045150482360644698042943975626606690924139854712129376301647586489) (79311909600168757399171937415898885085889604905980245820216847119384765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (79311909600168757399171937415898885085889604905980245820216847119384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (79311909600168757399171937415898885085889604905980245820216847119384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4045150482360644698042943975626606690924139854712129376301647586489 : Int) * 79311909600168757399171937415898885085889604905980245820216847119384765625 = (4045150482360644698042943975626606690924139854712129376301647586489 : Int) * 79311909600168757399171937415898885085889604905980245820216847119384765625 := rfl
  have hBridge19 : (q11EdgeS004G016082P06LogP2 * (q11EdgeS004G016082P06LogY ^ 2)) = q11EdgeS004G016082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P06LogY ^ 2) 2 q11EdgeS004G016082P06LogP2 q11EdgeS004G016082P06LogP3 q11EdgeS004G016082P06LogP2_exact hBridge19
theorem q11EdgeS004G016082P06LogP4_exact : (q11EdgeS004G016082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G016082P06LogP4 := by
  have hBridge1 : q11EdgeS004G016082P06LogP4 = N3.frac (64453461022867670171301261818102303468816011352158601003467004390905230522616096758888481) (340762039384922582042026591627192161373080308021063591907957090452051495912347129546264801025390625) := rfl
  have hBridge2 : q11EdgeS004G016082P06LogP3 = N3.frac (4045150482360644698042943975626606690924139854712129376301647586489) (79311909600168757399171937415898885085889604905980245820216847119384765625) := rfl
  have hBridge3 : q11EdgeS004G016082P06LogY = N3.frac (-126228023027) (2072795232525) := rfl
  have hInt4 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-126228023027 : Int) * (-126228023027 : Int) * (4296480075978368817875625 : Int) = (15933513797304842242729 : Int) * 2072795232525 * 2072795232525 := rfl
  have hBridge8 : (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogY) = N3.frac (15933513797304842242729) (4296480075978368817875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P06LogY ^ 2) = (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogY) := pow_two q11EdgeS004G016082P06LogY
  have hBridge10 : (q11EdgeS004G016082P06LogY ^ 2) = N3.frac (15933513797304842242729) (4296480075978368817875625) := hBridge9.trans hBridge8
  have hInt11 : (79311909600168757399171937415898885085889604905980245820216847119384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (340762039384922582042026591627192161373080308021063591907957090452051495912347129546264801025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4045150482360644698042943975626606690924139854712129376301647586489 : Int) * (15933513797304842242729 : Int) * (340762039384922582042026591627192161373080308021063591907957090452051495912347129546264801025390625 : Int) = (64453461022867670171301261818102303468816011352158601003467004390905230522616096758888481 : Int) * 79311909600168757399171937415898885085889604905980245820216847119384765625 * 4296480075978368817875625 := rfl
  have hBridge15 : (q11EdgeS004G016082P06LogP3 * (q11EdgeS004G016082P06LogY ^ 2)) = N3.frac (64453461022867670171301261818102303468816011352158601003467004390905230522616096758888481) (340762039384922582042026591627192161373080308021063591907957090452051495912347129546264801025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (340762039384922582042026591627192161373080308021063591907957090452051495912347129546264801025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (340762039384922582042026591627192161373080308021063591907957090452051495912347129546264801025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64453461022867670171301261818102303468816011352158601003467004390905230522616096758888481 : Int) * 340762039384922582042026591627192161373080308021063591907957090452051495912347129546264801025390625 = (64453461022867670171301261818102303468816011352158601003467004390905230522616096758888481 : Int) * 340762039384922582042026591627192161373080308021063591907957090452051495912347129546264801025390625 := rfl
  have hBridge19 : (q11EdgeS004G016082P06LogP3 * (q11EdgeS004G016082P06LogY ^ 2)) = q11EdgeS004G016082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P06LogY ^ 2) 3 q11EdgeS004G016082P06LogP3 q11EdgeS004G016082P06LogP4 q11EdgeS004G016082P06LogP3_exact hBridge19
theorem q11EdgeS004G016082P06LogP5_exact : (q11EdgeS004G016082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G016082P06LogP5 := by
  have hBridge1 : q11EdgeS004G016082P06LogP5 = N3.frac (1026970110491911892789531175552248888942798798374322524035815911041952023374643939325047630090127989513244104649) (1464077312867076082811033938511858786169011819035176215847335915289914554198083933184891496215204184861196804141998291015625) := rfl
  have hBridge2 : q11EdgeS004G016082P06LogP4 = N3.frac (64453461022867670171301261818102303468816011352158601003467004390905230522616096758888481) (340762039384922582042026591627192161373080308021063591907957090452051495912347129546264801025390625) := rfl
  have hBridge3 : q11EdgeS004G016082P06LogY = N3.frac (-126228023027) (2072795232525) := rfl
  have hInt4 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-126228023027 : Int) * (-126228023027 : Int) * (4296480075978368817875625 : Int) = (15933513797304842242729 : Int) * 2072795232525 * 2072795232525 := rfl
  have hBridge8 : (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogY) = N3.frac (15933513797304842242729) (4296480075978368817875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P06LogY ^ 2) = (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogY) := pow_two q11EdgeS004G016082P06LogY
  have hBridge10 : (q11EdgeS004G016082P06LogY ^ 2) = N3.frac (15933513797304842242729) (4296480075978368817875625) := hBridge9.trans hBridge8
  have hInt11 : (340762039384922582042026591627192161373080308021063591907957090452051495912347129546264801025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1464077312867076082811033938511858786169011819035176215847335915289914554198083933184891496215204184861196804141998291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64453461022867670171301261818102303468816011352158601003467004390905230522616096758888481 : Int) * (15933513797304842242729 : Int) * (1464077312867076082811033938511858786169011819035176215847335915289914554198083933184891496215204184861196804141998291015625 : Int) = (1026970110491911892789531175552248888942798798374322524035815911041952023374643939325047630090127989513244104649 : Int) * 340762039384922582042026591627192161373080308021063591907957090452051495912347129546264801025390625 * 4296480075978368817875625 := rfl
  have hBridge15 : (q11EdgeS004G016082P06LogP4 * (q11EdgeS004G016082P06LogY ^ 2)) = N3.frac (1026970110491911892789531175552248888942798798374322524035815911041952023374643939325047630090127989513244104649) (1464077312867076082811033938511858786169011819035176215847335915289914554198083933184891496215204184861196804141998291015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1464077312867076082811033938511858786169011819035176215847335915289914554198083933184891496215204184861196804141998291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1464077312867076082811033938511858786169011819035176215847335915289914554198083933184891496215204184861196804141998291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1026970110491911892789531175552248888942798798374322524035815911041952023374643939325047630090127989513244104649 : Int) * 1464077312867076082811033938511858786169011819035176215847335915289914554198083933184891496215204184861196804141998291015625 = (1026970110491911892789531175552248888942798798374322524035815911041952023374643939325047630090127989513244104649 : Int) * 1464077312867076082811033938511858786169011819035176215847335915289914554198083933184891496215204184861196804141998291015625 := rfl
  have hBridge19 : (q11EdgeS004G016082P06LogP4 * (q11EdgeS004G016082P06LogY ^ 2)) = q11EdgeS004G016082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P06LogY ^ 2) 4 q11EdgeS004G016082P06LogP4 q11EdgeS004G016082P06LogP5 q11EdgeS004G016082P06LogP4_exact hBridge19
theorem q11EdgeS004G016082P06LogP6_exact : (q11EdgeS004G016082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G016082P06LogP6 := by
  have hBridge1 : q11EdgeS004G016082P06LogP6 = N3.frac (16363242424942556472368383157636414853875816764117210342743171698212125340895366717209623171178881592486567256379626468162638735347121) (6290379004425341103174940109433035229968954476428818740589682411602776596609704647354110797422069271733198621779309718874357345795691013336181640625) := rfl
  have hBridge2 : q11EdgeS004G016082P06LogP5 = N3.frac (1026970110491911892789531175552248888942798798374322524035815911041952023374643939325047630090127989513244104649) (1464077312867076082811033938511858786169011819035176215847335915289914554198083933184891496215204184861196804141998291015625) := rfl
  have hBridge3 : q11EdgeS004G016082P06LogY = N3.frac (-126228023027) (2072795232525) := rfl
  have hInt4 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-126228023027 : Int) * (-126228023027 : Int) * (4296480075978368817875625 : Int) = (15933513797304842242729 : Int) * 2072795232525 * 2072795232525 := rfl
  have hBridge8 : (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogY) = N3.frac (15933513797304842242729) (4296480075978368817875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P06LogY ^ 2) = (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogY) := pow_two q11EdgeS004G016082P06LogY
  have hBridge10 : (q11EdgeS004G016082P06LogY ^ 2) = N3.frac (15933513797304842242729) (4296480075978368817875625) := hBridge9.trans hBridge8
  have hInt11 : (1464077312867076082811033938511858786169011819035176215847335915289914554198083933184891496215204184861196804141998291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6290379004425341103174940109433035229968954476428818740589682411602776596609704647354110797422069271733198621779309718874357345795691013336181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1026970110491911892789531175552248888942798798374322524035815911041952023374643939325047630090127989513244104649 : Int) * (15933513797304842242729 : Int) * (6290379004425341103174940109433035229968954476428818740589682411602776596609704647354110797422069271733198621779309718874357345795691013336181640625 : Int) = (16363242424942556472368383157636414853875816764117210342743171698212125340895366717209623171178881592486567256379626468162638735347121 : Int) * 1464077312867076082811033938511858786169011819035176215847335915289914554198083933184891496215204184861196804141998291015625 * 4296480075978368817875625 := rfl
  have hBridge15 : (q11EdgeS004G016082P06LogP5 * (q11EdgeS004G016082P06LogY ^ 2)) = N3.frac (16363242424942556472368383157636414853875816764117210342743171698212125340895366717209623171178881592486567256379626468162638735347121) (6290379004425341103174940109433035229968954476428818740589682411602776596609704647354110797422069271733198621779309718874357345795691013336181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6290379004425341103174940109433035229968954476428818740589682411602776596609704647354110797422069271733198621779309718874357345795691013336181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6290379004425341103174940109433035229968954476428818740589682411602776596609704647354110797422069271733198621779309718874357345795691013336181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16363242424942556472368383157636414853875816764117210342743171698212125340895366717209623171178881592486567256379626468162638735347121 : Int) * 6290379004425341103174940109433035229968954476428818740589682411602776596609704647354110797422069271733198621779309718874357345795691013336181640625 = (16363242424942556472368383157636414853875816764117210342743171698212125340895366717209623171178881592486567256379626468162638735347121 : Int) * 6290379004425341103174940109433035229968954476428818740589682411602776596609704647354110797422069271733198621779309718874357345795691013336181640625 := rfl
  have hBridge19 : (q11EdgeS004G016082P06LogP5 * (q11EdgeS004G016082P06LogY ^ 2)) = q11EdgeS004G016082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P06LogY ^ 2) 5 q11EdgeS004G016082P06LogP5 q11EdgeS004G016082P06LogP6 q11EdgeS004G016082P06LogP5_exact hBridge19
def q11EdgeS004G016082P06LogPositive : QI := ⟨((628042481471 : Rat) / 1099511627776), ((628042481473 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G016082P06LogPositive_exact : logPos q11EdgeS004G016082P06LogArgument q11EdgeS004G016082P06LogK = q11EdgeS004G016082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G016082P06LogArgument q11EdgeS004G016082P06LogK q11EdgeS004G016082P06LogDown q11EdgeS004G016082P06LogUp q11EdgeS004G016082P06LogY q11EdgeS004G016082P06LogH0 q11EdgeS004G016082P06LogP6 q11EdgeS004G016082P06LogPositive
    q11EdgeS004G016082P06LogDown_exact q11EdgeS004G016082P06LogUp_exact q11EdgeS004G016082P06LogY_exact q11EdgeS004G016082P06LogH0_exact q11EdgeS004G016082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P06LogDown = N3.frac (973283604749) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G016082P06LogUp = N3.frac (486641802375) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G016082P06LogY = N3.frac (-126228023027) (2072795232525) := rfl
  have hBridge7 : q11EdgeS004G016082P06LogH0 = N3.frac (12541513567567763395790780765394513333003003987985168248192504233703323460974208235747023030972159851963557424251508579837852) (12525994787862762041827734807268125170557101118412063180027207275258157852583606983915182800952302470479128213214874267578125) := rfl
  have hBridge8 : q11EdgeS004G016082P06LogP6 = N3.frac (16363242424942556472368383157636414853875816764117210342743171698212125340895366717209623171178881592486567256379626468162638735347121) (6290379004425341103174940109433035229968954476428818740589682411602776596609704647354110797422069271733198621779309718874357345795691013336181640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (973283604749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 973283604748 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G016082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2072795232525 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2072795232524 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-126228023027 : Int) * 1 < (0 : Int) * 2072795232525 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126228023026 rfl
  have hBridge16 : q11EdgeS004G016082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G016082P06LogY) = N3.frac (126228023027) (2072795232525) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-126228023027) (2072795232525))
  have hInt18 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12525994787862762041827734807268125170557101118412063180027207275258157852583606983915182800952302470479128213214874267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25963822278914931894279063345825369572925711696528870058009486039945104985449192310227685268777808590730916512870013085253238677978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-126228023027 : Int) * (12541513567567763395790780765394513333003003987985168248192504233703323460974208235747023030972159851963557424251508579837852 : Int) * (25963822278914931894279063345825369572925711696528870058009486039945104985449192310227685268777808590730916512870013085253238677978515625 : Int) = (-1583090463400376558306766389328527313737761706455564648967312675540698103318281693034968267700253127989580837713256233255260450182218004 : Int) * 2072795232525 * 12525994787862762041827734807268125170557101118412063180027207275258157852583606983915182800952302470479128213214874267578125 := rfl
  have hBridge22 : (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogH0) = N3.frac (-1583090463400376558306766389328527313737761706455564648967312675540698103318281693034968267700253127989580837713256233255260450182218004) (25963822278914931894279063345825369572925711696528870058009486039945104985449192310227685268777808590730916512870013085253238677978515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25963822278914931894279063345825369572925711696528870058009486039945104985449192310227685268777808590730916512870013085253238677978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25963822278914931894279063345825369572925711696528870058009486039945104985449192310227685268777808590730916512870013085253238677978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1583090463400376558306766389328527313737761706455564648967312675540698103318281693034968267700253127989580837713256233255260450182218004 : Int) * (25963822278914931894279063345825369572925711696528870058009486039945104985449192310227685268777808590730916512870013085253238677978515625 : Int) = (-3166180926800753116613532778657054627475523412911129297934625351081396206636563386069936535400506255979161675426512466510520900364436008 : Int) * 1 * 25963822278914931894279063345825369572925711696528870058009486039945104985449192310227685268777808590730916512870013085253238677978515625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogH0)) = N3.frac (-3166180926800753116613532778657054627475523412911129297934625351081396206636563386069936535400506255979161675426512466510520900364436008) (25963822278914931894279063345825369572925711696528870058009486039945104985449192310227685268777808590730916512870013085253238677978515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6290379004425341103174940109433035229968954476428818740589682411602776596609704647354110797422069271733198621779309718874357345795691013336181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13038667611148202915957939999885197205420015842500412973011668409974080073505240871183937216357091246668872846993053817968165915838521185131223499774932861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126228023027 : Int) * (16363242424942556472368383157636414853875816764117210342743171698212125340895366717209623171178881592486567256379626468162638735347121 : Int) * (13038667611148202915957939999885197205420015842500412973011668409974080073505240871183937216357091246668872846993053817968165915838521185131223499774932861328125 : Int) = (2065499741612032337546364158448888345068761438699419854470787639468934852261150574777545710837560628392500841826471702476892244666478548426155267 : Int) * 2072795232525 * 6290379004425341103174940109433035229968954476428818740589682411602776596609704647354110797422069271733198621779309718874357345795691013336181640625 := rfl
  have hBridge32 : ((-q11EdgeS004G016082P06LogY) * q11EdgeS004G016082P06LogP6) = N3.frac (2065499741612032337546364158448888345068761438699419854470787639468934852261150574777545710837560628392500841826471702476892244666478548426155267) (13038667611148202915957939999885197205420015842500412973011668409974080073505240871183937216357091246668872846993053817968165915838521185131223499774932861328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2072795232525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-126228023027 : Int) * (-126228023027 : Int) * (4296480075978368817875625 : Int) = (15933513797304842242729 : Int) * 2072795232525 * 2072795232525 := rfl
  have hBridge37 : (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogY) = N3.frac (15933513797304842242729) (4296480075978368817875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G016082P06LogY ^ 2) = (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogY) := pow_two q11EdgeS004G016082P06LogY
  have hBridge39 : (q11EdgeS004G016082P06LogY ^ 2) = N3.frac (15933513797304842242729) (4296480075978368817875625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4296480075978368817875625 - (15933513797304842242729 : Int) * 1) * (4296480075978368817875625 : Int) = (4280546562181063975632896 : Int) * 1 * 4296480075978368817875625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G016082P06LogY ^ 2)) = N3.frac (4280546562181063975632896) (4296480075978368817875625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13038667611148202915957939999885197205420015842500412973011668409974080073505240871183937216357091246668872846993053817968165915838521185131223499774932861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4296480075978368817875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (12990313659400063211100002446077848705758458697015011066381173163489587651905758078282483198652792718704091406705590389483836750455887626240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4280546562181063975632896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2065499741612032337546364158448888345068761438699419854470787639468934852261150574777545710837560628392500841826471702476892244666478548426155267 : Int) * 4296480075978368817875625 * (12990313659400063211100002446077848705758458697015011066381173163489587651905758078282483198652792718704091406705590389483836750455887626240000000000000000000000 : Int) = (2065499741612032337546364158448888345068761438699419854470787639468934852261150574777545710837560628392500841826471702476892244666478548426155267 : Int) * 13038667611148202915957939999885197205420015842500412973011668409974080073505240871183937216357091246668872846993053817968165915838521185131223499774932861328125 * (4280546562181063975632896 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G016082P06LogY) * q11EdgeS004G016082P06LogP6) / ((1 : Rat) - (q11EdgeS004G016082P06LogY ^ 2))) = N3.frac (2065499741612032337546364158448888345068761438699419854470787639468934852261150574777545710837560628392500841826471702476892244666478548426155267) (12990313659400063211100002446077848705758458697015011066381173163489587651905758078282483198652792718704091406705590389483836750455887626240000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (12990313659400063211100002446077848705758458697015011066381173163489587651905758078282483198652792718704091406705590389483836750455887626240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6495156829700031605550001223038924352879229348507505533190586581744793825952879039141241599326396359352045703352795194741918375227943813120000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2065499741612032337546364158448888345068761438699419854470787639468934852261150574777545710837560628392500841826471702476892244666478548426155267 : Int) * (6495156829700031605550001223038924352879229348507505533190586581744793825952879039141241599326396359352045703352795194741918375227943813120000000000000000000000 : Int) = (2065499741612032337546364158448888345068761438699419854470787639468934852261150574777545710837560628392500841826471702476892244666478548426155267 : Int) * 1 * 12990313659400063211100002446077848705758458697015011066381173163489587651905758078282483198652792718704091406705590389483836750455887626240000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G016082P06LogY) * q11EdgeS004G016082P06LogP6) / ((1 : Rat) - (q11EdgeS004G016082P06LogY ^ 2)))) = N3.frac (2065499741612032337546364158448888345068761438699419854470787639468934852261150574777545710837560628392500841826471702476892244666478548426155267) (6495156829700031605550001223038924352879229348507505533190586581744793825952879039141241599326396359352045703352795194741918375227943813120000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G016082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G016082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G016082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G016082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((486641802375 : Int) * 1099511627776 - (973283604749 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G016082P06LogUp - q11EdgeS004G016082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (973283604749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (973283604749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (973283604749 : Int) = (1 : Int) * 1099511627776 * (973283604749 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G016082P06LogUp - q11EdgeS004G016082P06LogDown) / q11EdgeS004G016082P06LogDown) = N3.frac (1) (973283604749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (25963822278914931894279063345825369572925711696528870058009486039945104985449192310227685268777808590730916512870013085253238677978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6495156829700031605550001223038924352879229348507505533190586581744793825952879039141241599326396359352045703352795194741918375227943813120000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (100025415177380486725470018834799435034340131967015585211135033358869824919674337202775120629626503934021503831633045999025542978510334722048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3166180926800753116613532778657054627475523412911129297934625351081396206636563386069936535400506255979161675426512466510520900364436008 : Int) * 6495156829700031605550001223038924352879229348507505533190586581744793825952879039141241599326396359352045703352795194741918375227943813120000000000000000000000 - (2065499741612032337546364158448888345068761438699419854470787639468934852261150574777545710837560628392500841826471702476892244666478548426155267 : Int) * 25963822278914931894279063345825369572925711696528870058009486039945104985449192310227685268777808590730916512870013085253238677978515625) * (100025415177380486725470018834799435034340131967015585211135033358869824919674337202775120629626503934021503831633045999025542978510334722048000000000000000000000 : Int) = (-12197686393314228655355411834339840965795740271450448850828740626187045193073213221489189789624060168684646296389797288221653974633704729933317641368441465338363 : Int) * 25963822278914931894279063345825369572925711696528870058009486039945104985449192310227685268777808590730916512870013085253238677978515625 * 6495156829700031605550001223038924352879229348507505533190586581744793825952879039141241599326396359352045703352795194741918375227943813120000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082P06LogY) * q11EdgeS004G016082P06LogP6) / ((1 : Rat) - (q11EdgeS004G016082P06LogY ^ 2))))) = N3.frac (-12197686393314228655355411834339840965795740271450448850828740626187045193073213221489189789624060168684646296389797288221653974633704729933317641368441465338363) (100025415177380486725470018834799435034340131967015585211135033358869824919674337202775120629626503934021503831633045999025542978510334722048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G016082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (100025415177380486725470018834799435034340131967015585211135033358869824919674337202775120629626503934021503831633045999025542978510334722048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (100025415177380486725470018834799435034340131967015585211135033358869824919674337202775120629626503934021503831633045999025542978510334722048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12197686393314228655355411834339840965795740271450448850828740626187045193073213221489189789624060168684646296389797288221653974633704729933317641368441465338363 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 100025415177380486725470018834799435034340131967015585211135033358869824919674337202775120629626503934021503831633045999025542978510334722048000000000000000000000) * (100025415177380486725470018834799435034340131967015585211135033358869824919674337202775120629626503934021503831633045999025542978510334722048000000000000000000000 : Int) = (57134648121225017556493770474579644125058912819754632269010367044829837464993761045055137164843684678466977746345482056948600903216085927098738540940964586587653 : Int) * 100025415177380486725470018834799435034340131967015585211135033358869824919674337202775120629626503934021503831633045999025542978510334722048000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082P06LogY) * q11EdgeS004G016082P06LogP6) / ((1 : Rat) - (q11EdgeS004G016082P06LogY ^ 2))))) + ((q11EdgeS004G016082P06LogK : Rat) * L2.lo)) = N3.frac (57134648121225017556493770474579644125058912819754632269010367044829837464993761045055137164843684678466977746345482056948600903216085927098738540940964586587653) (100025415177380486725470018834799435034340131967015585211135033358869824919674337202775120629626503934021503831633045999025542978510334722048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (25963822278914931894279063345825369572925711696528870058009486039945104985449192310227685268777808590730916512870013085253238677978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6495156829700031605550001223038924352879229348507505533190586581744793825952879039141241599326396359352045703352795194741918375227943813120000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (500127075886902433627350094173997175171700659835077926055675166794349124598371686013875603148132519670107519158165229995127714892551673610240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3166180926800753116613532778657054627475523412911129297934625351081396206636563386069936535400506255979161675426512466510520900364436008 : Int) * 6495156829700031605550001223038924352879229348507505533190586581744793825952879039141241599326396359352045703352795194741918375227943813120000000000000000000000 + (2065499741612032337546364158448888345068761438699419854470787639468934852261150574777545710837560628392500841826471702476892244666478548426155267 : Int) * 25963822278914931894279063345825369572925711696528870058009486039945104985449192310227685268777808590730916512870013085253238677978515625) * (500127075886902433627350094173997175171700659835077926055675166794349124598371686013875603148132519670107519158165229995127714892551673610240000000000000000000000 : Int) = (-60988431966570825189816850918719222688898300228447103664882143420277637464069587891478700730931785101383762497612213995978628596526342208260909569145749698780697 : Int) * 25963822278914931894279063345825369572925711696528870058009486039945104985449192310227685268777808590730916512870013085253238677978515625 * 6495156829700031605550001223038924352879229348507505533190586581744793825952879039141241599326396359352045703352795194741918375227943813120000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P06LogY) * q11EdgeS004G016082P06LogP6) / ((1 : Rat) - (q11EdgeS004G016082P06LogY ^ 2))))) = N3.frac (-60988431966570825189816850918719222688898300228447103664882143420277637464069587891478700730931785101383762497612213995978628596526342208260909569145749698780697) (500127075886902433627350094173997175171700659835077926055675166794349124598371686013875603148132519670107519158165229995127714892551673610240000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (500127075886902433627350094173997175171700659835077926055675166794349124598371686013875603148132519670107519158165229995127714892551673610240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (973283604749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (500127075886902433627350094173997175171700659835077926055675166794349124598371686013875603148132519670107519158165229995127714892551673610240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-60988431966570825189816850918719222688898300228447103664882143420277637464069587891478700730931785101383762497612213995978628596526342208260909569145749698780697 : Int) * 973283604749 + (1 : Int) * 500127075886902433627350094173997175171700659835077926055675166794349124598371686013875603148132519670107519158165229995127714892551673610240000000000000000000000) * (500127075886902433627350094173997175171700659835077926055675166794349124598371686013875603148132519670107519158165229995127714892551673610240000000000000000000000 : Int) = (-60988431966056969748867673367017225551433728988006545703171016092241357508309462461754480554763652825728781418526321277166495413190768458500909569145749698780697 : Int) * 500127075886902433627350094173997175171700659835077926055675166794349124598371686013875603148132519670107519158165229995127714892551673610240000000000000000000000 * 973283604749 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P06LogY) * q11EdgeS004G016082P06LogP6) / ((1 : Rat) - (q11EdgeS004G016082P06LogY ^ 2))))) + ((q11EdgeS004G016082P06LogUp - q11EdgeS004G016082P06LogDown) / q11EdgeS004G016082P06LogDown)) = N3.frac (-60988431966056969748867673367017225551433728988006545703171016092241357508309462461754480554763652825728781418526321277166495413190768458500909569145749698780697) (500127075886902433627350094173997175171700659835077926055675166794349124598371686013875603148132519670107519158165229995127714892551673610240000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G016082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (500127075886902433627350094173997175171700659835077926055675166794349124598371686013875603148132519670107519158165229995127714892551673610240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (500127075886902433627350094173997175171700659835077926055675166794349124598371686013875603148132519670107519158165229995127714892551673610240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-60988431966056969748867673367017225551433728988006545703171016092241357508309462461754480554763652825728781418526321277166495413190768458500909569145749698780697 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 500127075886902433627350094173997175171700659835077926055675166794349124598371686013875603148132519670107519158165229995127714892551673610240000000000000000000000) * (500127075886902433627350094173997175171700659835077926055675166794349124598371686013875603148132519670107519158165229995127714892551673610240000000000000000000000 : Int) = (285673240606639261310878365253467102336466886562192857071196222922678133708081084037761503342173443096043214398298207968354886495216350056654499057293832234459623 : Int) * 500127075886902433627350094173997175171700659835077926055675166794349124598371686013875603148132519670107519158165229995127714892551673610240000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P06LogY) * q11EdgeS004G016082P06LogP6) / ((1 : Rat) - (q11EdgeS004G016082P06LogY ^ 2))))) + ((q11EdgeS004G016082P06LogUp - q11EdgeS004G016082P06LogDown) / q11EdgeS004G016082P06LogDown)) + ((q11EdgeS004G016082P06LogK : Rat) * L2.hi)) = N3.frac (285673240606639261310878365253467102336466886562192857071196222922678133708081084037761503342173443096043214398298207968354886495216350056654499057293832234459623) (500127075886902433627350094173997175171700659835077926055675166794349124598371686013875603148132519670107519158165229995127714892551673610240000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (100025415177380486725470018834799435034340131967015585211135033358869824919674337202775120629626503934021503831633045999025542978510334722048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (628042481471 : Int) * 100025415177380486725470018834799435034340131967015585211135033358869824919674337202775120629626503934021503831633045999025542978510334722048000000000000000000000 ≤ (57134648121225017556493770474579644125058912819754632269010367044829837464993761045055137164843684678466977746345482056948600903216085927098738540940964586587653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8032716116677845888247353742489966739209356883389178913112445453215638304853071976239930781688951453536216184666650524111425317981107053619191318561247333449728 rfl
  have hInt115 : (57134648121225017556493770474579644125058912819754632269010367044829837464993761045055137164843684678466977746345482056948600903216085927098738540940964586587653 : Int) * 1099511627776 < ((628042481471 : Int)+1) * 100025415177380486725470018834799435034340131967015585211135033358869824919674337202775120629626503934021503831633045999025542978510334722048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91992699060702640837222665092309468295130775083626406298022587905654186614821265226535189847937552480485287646966395474914117660529227668428808681438752666550271 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082P06LogY) * q11EdgeS004G016082P06LogP6) / ((1 : Rat) - (q11EdgeS004G016082P06LogY ^ 2))))) + ((q11EdgeS004G016082P06LogK : Rat) * L2.lo))) = N3.frac (628042481471) 1099511627776 := root129_rdn_cert (628042481471 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (500127075886902433627350094173997175171700659835077926055675166794349124598371686013875603148132519670107519158165229995127714892551673610240000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((628042481473 : Int)-1) * 500127075886902433627350094173997175171700659835077926055675166794349124598371686013875603148132519670107519158165229995127714892551673610240000000000000000000000 < (285673240606639261310878365253467102336466886562192857071196222922678133708081084037761503342173443096043214398298207968354886495216350056654499057293832234459623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105376277877359683451416485681529215517305987893514007326279258821738461014931165948143871934806614772351550820038616519965743919871529845718965635759364477288447 rfl
  have hInt119 : (285673240606639261310878365253467102336466886562192857071196222922678133708081084037761503342173443096043214398298207968354886495216350056654499057293832234459623 : Int) * 1099511627776 ≤ (628042481473 : Int) * 500127075886902433627350094173997175171700659835077926055675166794349124598371686013875603148132519670107519158165229995127714892551673610240000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 394750798009542750175933608492467959654394671941563918729395907972610663583440520065731731213325904897755968338126613475161970972680143764521034364240635522711552 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P06LogY) * q11EdgeS004G016082P06LogP6) / ((1 : Rat) - (q11EdgeS004G016082P06LogY ^ 2))))) + ((q11EdgeS004G016082P06LogUp - q11EdgeS004G016082P06LogDown) / q11EdgeS004G016082P06LogDown)) + ((q11EdgeS004G016082P06LogK : Rat) * L2.hi))) = N3.frac (628042481473) 1099511627776 := root129_rup_cert (628042481473 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G016082P06LogPositive.lo = N3.frac (628042481471) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G016082P06LogPositive.hi = N3.frac (628042481473) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (628042481471 : Int) * 1099511627776 = (628042481471 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082P06LogY) * q11EdgeS004G016082P06LogP6) / ((1 : Rat) - (q11EdgeS004G016082P06LogY ^ 2))))) + ((q11EdgeS004G016082P06LogK : Rat) * L2.lo))) = q11EdgeS004G016082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (628042481473 : Int) * 1099511627776 = (628042481473 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G016082P06LogY * q11EdgeS004G016082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P06LogY) * q11EdgeS004G016082P06LogP6) / ((1 : Rat) - (q11EdgeS004G016082P06LogY ^ 2))))) + ((q11EdgeS004G016082P06LogUp - q11EdgeS004G016082P06LogDown) / q11EdgeS004G016082P06LogDown)) + ((q11EdgeS004G016082P06LogK : Rat) * L2.hi))) = q11EdgeS004G016082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G016082P06LogValue : QI := ⟨((628042481471 : Rat) / 1099511627776), ((628042481473 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G016082P06LogValue_exact : logI q11EdgeS004G016082P06LogArgument = q11EdgeS004G016082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G016082P06LogArgument q11EdgeS004G016082P06LogK q11EdgeS004G016082P06LogPositive q11EdgeS004G016082P06LogValue q11EdgeS004G016082P06LogK_exact q11EdgeS004G016082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P06LogArgument = N3.frac (25723694935464712987337794036053) (14529938423335495482160407031250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14529938423335495482160407031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14529938423335495482160407031249 rfl
  have hInt7 : (0 : Int) * 14529938423335495482160407031250 < (25723694935464712987337794036053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25723694935464712987337794036052 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G016082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082P06LogPositive.lo = N3.frac (628042481471) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G016082P06LogPositive.hi = N3.frac (628042481473) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G016082P06LogValue.lo = N3.frac (628042481471) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G016082P06LogValue.hi = N3.frac (628042481473) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (628042481471 : Int) * 1099511627776 = (628042481471 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G016082P06LogPositive.lo = q11EdgeS004G016082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (628042481473 : Int) * 1099511627776 = (628042481473 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G016082P06LogPositive.hi = q11EdgeS004G016082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G016082P06AtanMagnitude : Rat := ((1996803690453397 : Rat) / 1314972119140625)
def q11EdgeS004G016082P06AtanReduced : Rat := ((1314972119140625 : Rat) / 1996803690453397)
def q11EdgeS004G016082P06AtanRatio : Rat := ((-730522594797691 : Rat) / 11932131119235463)
def q11EdgeS004G016082P06AtanDown : Rat := ((-67315559921 : Rat) / 1099511627776)
def q11EdgeS004G016082P06AtanUp : Rat := ((-4207222495 : Rat) / 68719476736)
def q11EdgeS004G016082P06AtanIndex : Nat := 3
theorem q11EdgeS004G016082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G016082P06AtanArgument = q11EdgeS004G016082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G016082P06AtanArgument = N3.frac (1996803690453397) (1314972119140625) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1314972119140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1314972119140624 rfl
  have hInt5 : (0 : Int) * 1314972119140625 ≤ (1996803690453397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1996803690453397 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G016082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G016082P06AtanMagnitude = N3.frac (1996803690453397) (1314972119140625) := rfl
  have hInt8 : (1314972119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1314972119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1996803690453397 : Int) * 1314972119140625 = (1996803690453397 : Int) * 1314972119140625 := rfl
  have hBridge11 : q11EdgeS004G016082P06AtanArgument = q11EdgeS004G016082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G016082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G016082P06AtanMagnitude = q11EdgeS004G016082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G016082P06AtanMagnitude = N3.frac (1996803690453397) (1314972119140625) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1314972119140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1314972119140624 rfl
  have hInt5 : (1 : Int) * 1314972119140625 < (1996803690453397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 681831571312771 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G016082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1314972119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1996803690453397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1996803690453397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1314972119140625 * (1996803690453397 : Int) = (1314972119140625 : Int) * 1 * (1996803690453397 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G016082P06AtanMagnitude) = N3.frac (1314972119140625) (1996803690453397) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G016082P06AtanReduced = N3.frac (1314972119140625) (1996803690453397) := rfl
  have hInt14 : (1996803690453397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1996803690453397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1314972119140625 : Int) * 1996803690453397 = (1314972119140625 : Int) * 1996803690453397 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G016082P06AtanMagnitude) = q11EdgeS004G016082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G016082P06AtanIndex_exact : atIdx q11EdgeS004G016082P06AtanReduced = q11EdgeS004G016082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G016082P06AtanReduced = N3.frac (1314972119140625) (1996803690453397) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1996803690453397 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1996803690453396 rfl
  have hInt12 : (1 : Int) * 1996803690453397 ≤ (1314972119140625 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8522973262671603 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G016082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1996803690453397 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1996803690453396 rfl
  have hInt24 : (3 : Int) * 1996803690453397 ≤ (1314972119140625 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4529365881764809 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G016082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (1996803690453397 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1996803690453396 rfl
  have hInt36 : (5 : Int) * 1996803690453397 ≤ (1314972119140625 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 535758500858015 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G016082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G016082P06AtanIndex]
theorem q11EdgeS004G016082P06AtanRatio_exact : (q11EdgeS004G016082P06AtanReduced - (q11EdgeS004G016082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G016082P06AtanReduced * ((q11EdgeS004G016082P06AtanIndex : Rat) / 4)) = q11EdgeS004G016082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G016082P06AtanReduced = N3.frac (1314972119140625) (1996803690453397) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G016082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G016082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G016082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G016082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1996803690453397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7987214761813588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1314972119140625 : Int) * 4 - (3 : Int) * 1996803690453397) * (7987214761813588 : Int) = (-730522594797691 : Int) * 1996803690453397 * 4 := rfl
  have hBridge16 : (q11EdgeS004G016082P06AtanReduced - ((q11EdgeS004G016082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-730522594797691) (7987214761813588) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1996803690453397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7987214761813588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1314972119140625 : Int) * (3 : Int) * (7987214761813588 : Int) = (3944916357421875 : Int) * 1996803690453397 * 4 := rfl
  have hBridge22 : (q11EdgeS004G016082P06AtanReduced * ((q11EdgeS004G016082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (3944916357421875) (7987214761813588) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7987214761813588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7987214761813588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 7987214761813588 + (3944916357421875 : Int) * 1) * (7987214761813588 : Int) = (11932131119235463 : Int) * 1 * 7987214761813588 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G016082P06AtanReduced * ((q11EdgeS004G016082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11932131119235463) (7987214761813588) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7987214761813588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7987214761813588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11932131119235463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11932131119235463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-730522594797691 : Int) * 7987214761813588 * (11932131119235463 : Int) = (-730522594797691 : Int) * 7987214761813588 * (11932131119235463 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G016082P06AtanReduced - ((q11EdgeS004G016082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082P06AtanReduced * ((q11EdgeS004G016082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-730522594797691) (11932131119235463) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G016082P06AtanRatio = N3.frac (-730522594797691) (11932131119235463) := rfl
  have hInt35 : (11932131119235463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (11932131119235463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-730522594797691 : Int) * 11932131119235463 = (-730522594797691 : Int) * 11932131119235463 := rfl
  have hBridge38 : ((q11EdgeS004G016082P06AtanReduced - ((q11EdgeS004G016082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082P06AtanReduced * ((q11EdgeS004G016082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G016082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G016082P06AtanDown_exact : rdn q11EdgeS004G016082P06AtanRatio = q11EdgeS004G016082P06AtanDown := by
  have hBridge1 : q11EdgeS004G016082P06AtanRatio = N3.frac (-730522594797691) (11932131119235463) := rfl
  have hInt2 : 0 < (11932131119235463 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-67315559921 : Int) * 11932131119235463 ≤ (-730522594797691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8967104468413207 rfl
  have hInt4 : (-730522594797691 : Int) * 1099511627776 < ((-67315559921 : Int)+1) * 11932131119235463 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2965026650822255 rfl
  have hBridge5 : (rdn q11EdgeS004G016082P06AtanRatio) = N3.frac (-67315559921) 1099511627776 := root129_rdn_cert (-67315559921 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082P06AtanDown = N3.frac (-67315559921) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-67315559921 : Int) * 1099511627776 = (-67315559921 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G016082P06AtanRatio) = q11EdgeS004G016082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G016082P06AtanUp_exact : rup q11EdgeS004G016082P06AtanRatio = q11EdgeS004G016082P06AtanUp := by
  have hBridge1 : q11EdgeS004G016082P06AtanRatio = N3.frac (-730522594797691) (11932131119235463) := rfl
  have hInt2 : 0 < (11932131119235463 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-67315559920 : Int)-1) * 11932131119235463 < (-730522594797691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8967104468413206 rfl
  have hInt4 : (-730522594797691 : Int) * 1099511627776 ≤ (-67315559920 : Int) * 11932131119235463 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2965026650822256 rfl
  have hBridge5 : (rup q11EdgeS004G016082P06AtanRatio) = N3.frac (-67315559920) 1099511627776 := root129_rup_cert (-67315559920 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082P06AtanUp = N3.frac (-4207222495) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-67315559920 : Int) * 68719476736 = (-4207222495 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G016082P06AtanRatio) = q11EdgeS004G016082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G016082P06AtanH0 : Rat := ((8936341681632864966395656682587781951114183693867739416935523339517100526421633960761527401516445180154484762205097689981093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G016082P06AtanH1 : Rat := ((2461531497429417151134137770332128485277092369635986940679189002154162939205470755320047699647604667 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G016082P06AtanH2 : Rat := ((1221156343715009873733062334315024342230349057941444902982372789558543672293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G016082P06AtanH3 : Rat := ((144268141398391445692825697211004546577850497069695 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G016082P06AtanH4 : Rat := ((13257401554293621248031767 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G016082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082P06AtanP1 : Rat := ((4531384607477741526241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G016082P06AtanP2 : Rat := ((20533446460886205645494544910469080091590081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G016082P06AtanP3 : Rat := ((93044943231328059891842115504271737147248660219478680365476815521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G016082P06AtanP4 : Rat := ((421622423562080243949409316728471102100205660379845884059990942862401578779702937586561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G016082P06AtanP5 : Rat := ((1910533360296671066461135840123085963265482058275319004771604499493285039782564090913287525181721817190447201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G016082P06AtanP6 : Rat := ((8657361460921061347386742897512452902249801706692752565029661185216550624340438454591994234946893782040041935878487243371066501441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G016082P06AtanH6_exact : hsum (-q11EdgeS004G016082P06AtanDown ^ 2) 6 0 = q11EdgeS004G016082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G016082P06AtanDown = N3.frac (-67315559921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67315559921 : Int) * (-67315559921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4531384607477741526241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanDown) = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P06AtanDown ^ 2) = (q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanDown) := pow_two q11EdgeS004G016082P06AtanDown
  have hBridge8 : (q11EdgeS004G016082P06AtanDown ^ 2) = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P06AtanDown ^ 2)) = N3.frac (-4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G016082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G016082P06AtanH5_exact : hsum (-q11EdgeS004G016082P06AtanDown ^ 2) 5 1 = q11EdgeS004G016082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G016082P06AtanDown = N3.frac (-67315559921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67315559921 : Int) * (-67315559921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4531384607477741526241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanDown) = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P06AtanDown ^ 2) = (q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanDown) := pow_two q11EdgeS004G016082P06AtanDown
  have hBridge8 : (q11EdgeS004G016082P06AtanDown ^ 2) = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P06AtanDown ^ 2)) = N3.frac (-4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4531384607477741526241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P06AtanDown ^ 2)) * q11EdgeS004G016082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082P06AtanDown ^ 2)) * q11EdgeS004G016082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082P06AtanDown ^ 2)) * q11EdgeS004G016082P06AtanH6)) = q11EdgeS004G016082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P06AtanDown ^ 2) 5 0 q11EdgeS004G016082P06AtanH6 q11EdgeS004G016082P06AtanH5 q11EdgeS004G016082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1ac220b5a8da4ee8 : q11EdgeS004G016082P06AtanH4 = N3.frac (13257401554293621248031767) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G016082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P06AtanH4_exact : hsum (-q11EdgeS004G016082P06AtanDown ^ 2) 4 2 = q11EdgeS004G016082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G016082P06AtanDown = N3.frac (-67315559921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67315559921 : Int) * (-67315559921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4531384607477741526241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanDown) = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P06AtanDown ^ 2) = (q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanDown) := pow_two q11EdgeS004G016082P06AtanDown
  have hBridge8 : (q11EdgeS004G016082P06AtanDown ^ 2) = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P06AtanDown ^ 2)) = N3.frac (-4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P06AtanH4 = N3.frac (13257401554293621248031767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1ac220b5a8da4ee8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4531384607477741526241 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4531384607477741526241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P06AtanDown ^ 2)) * q11EdgeS004G016082P06AtanH5) = N3.frac (-4531384607477741526241) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4531384607477741526241 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13257401554293621248031767 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082P06AtanDown ^ 2)) * q11EdgeS004G016082P06AtanH5)) = N3.frac (13257401554293621248031767) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13257401554293621248031767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13257401554293621248031767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082P06AtanDown ^ 2)) * q11EdgeS004G016082P06AtanH5)) = q11EdgeS004G016082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P06AtanDown ^ 2) 4 1 q11EdgeS004G016082P06AtanH5 q11EdgeS004G016082P06AtanH4 q11EdgeS004G016082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a1a34852e8f32a5b : q11EdgeS004G016082P06AtanH3 = N3.frac (144268141398391445692825697211004546577850497069695) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G016082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P06AtanH3_exact : hsum (-q11EdgeS004G016082P06AtanDown ^ 2) 3 3 = q11EdgeS004G016082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G016082P06AtanDown = N3.frac (-67315559921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67315559921 : Int) * (-67315559921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4531384607477741526241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanDown) = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P06AtanDown ^ 2) = (q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanDown) := pow_two q11EdgeS004G016082P06AtanDown
  have hBridge8 : (q11EdgeS004G016082P06AtanDown ^ 2) = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P06AtanDown ^ 2)) = N3.frac (-4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P06AtanH3 = N3.frac (144268141398391445692825697211004546577850497069695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a1a34852e8f32a5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P06AtanH4 = N3.frac (13257401554293621248031767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1ac220b5a8da4ee8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4531384607477741526241 : Int) * (13257401554293621248031767 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-60074385338277601334157318272496052583832097847 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P06AtanDown ^ 2)) * q11EdgeS004G016082P06AtanH4) = N3.frac (-60074385338277601334157318272496052583832097847) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-60074385338277601334157318272496052583832097847 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144268141398391445692825697211004546577850497069695 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082P06AtanDown ^ 2)) * q11EdgeS004G016082P06AtanH4)) = N3.frac (144268141398391445692825697211004546577850497069695) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144268141398391445692825697211004546577850497069695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144268141398391445692825697211004546577850497069695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082P06AtanDown ^ 2)) * q11EdgeS004G016082P06AtanH4)) = q11EdgeS004G016082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P06AtanDown ^ 2) 3 2 q11EdgeS004G016082P06AtanH4 q11EdgeS004G016082P06AtanH3 q11EdgeS004G016082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1f3fbac8dcb9e2c7 : q11EdgeS004G016082P06AtanH2 = N3.frac (1221156343715009873733062334315024342230349057941444902982372789558543672293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G016082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P06AtanH2_exact : hsum (-q11EdgeS004G016082P06AtanDown ^ 2) 2 4 = q11EdgeS004G016082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G016082P06AtanDown = N3.frac (-67315559921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67315559921 : Int) * (-67315559921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4531384607477741526241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanDown) = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P06AtanDown ^ 2) = (q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanDown) := pow_two q11EdgeS004G016082P06AtanDown
  have hBridge8 : (q11EdgeS004G016082P06AtanDown ^ 2) = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P06AtanDown ^ 2)) = N3.frac (-4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P06AtanH2 = N3.frac (1221156343715009873733062334315024342230349057941444902982372789558543672293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1f3fbac8dcb9e2c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P06AtanH3 = N3.frac (144268141398391445692825697211004546577850497069695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a1a34852e8f32a5b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4531384607477741526241 : Int) * (144268141398391445692825697211004546577850497069695 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-653734435282093333632566739963637847619456518671806999180061587448366495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P06AtanDown ^ 2)) * q11EdgeS004G016082P06AtanH3) = N3.frac (-653734435282093333632566739963637847619456518671806999180061587448366495) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-653734435282093333632566739963637847619456518671806999180061587448366495 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221156343715009873733062334315024342230349057941444902982372789558543672293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082P06AtanDown ^ 2)) * q11EdgeS004G016082P06AtanH3)) = N3.frac (1221156343715009873733062334315024342230349057941444902982372789558543672293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221156343715009873733062334315024342230349057941444902982372789558543672293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221156343715009873733062334315024342230349057941444902982372789558543672293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082P06AtanDown ^ 2)) * q11EdgeS004G016082P06AtanH3)) = q11EdgeS004G016082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P06AtanDown ^ 2) 2 3 q11EdgeS004G016082P06AtanH3 q11EdgeS004G016082P06AtanH2 q11EdgeS004G016082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f43c04e2340df403 : q11EdgeS004G016082P06AtanH1 = N3.frac (2461531497429417151134137770332128485277092369635986940679189002154162939205470755320047699647604667) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G016082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P06AtanH1_exact : hsum (-q11EdgeS004G016082P06AtanDown ^ 2) 1 5 = q11EdgeS004G016082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G016082P06AtanDown = N3.frac (-67315559921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67315559921 : Int) * (-67315559921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4531384607477741526241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanDown) = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P06AtanDown ^ 2) = (q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanDown) := pow_two q11EdgeS004G016082P06AtanDown
  have hBridge8 : (q11EdgeS004G016082P06AtanDown ^ 2) = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P06AtanDown ^ 2)) = N3.frac (-4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P06AtanH1 = N3.frac (2461531497429417151134137770332128485277092369635986940679189002154162939205470755320047699647604667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f43c04e2340df403
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P06AtanH2 = N3.frac (1221156343715009873733062334315024342230349057941444902982372789558543672293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1f3fbac8dcb9e2c7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4531384607477741526241 : Int) * (1221156343715009873733062334315024342230349057941444902982372789558543672293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5533529059233994032112300293704207089031353685947008609644054880500844071169079956473510764140613 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P06AtanDown ^ 2)) * q11EdgeS004G016082P06AtanH2) = N3.frac (-5533529059233994032112300293704207089031353685947008609644054880500844071169079956473510764140613) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5533529059233994032112300293704207089031353685947008609644054880500844071169079956473510764140613 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461531497429417151134137770332128485277092369635986940679189002154162939205470755320047699647604667 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082P06AtanDown ^ 2)) * q11EdgeS004G016082P06AtanH2)) = N3.frac (2461531497429417151134137770332128485277092369635986940679189002154162939205470755320047699647604667) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461531497429417151134137770332128485277092369635986940679189002154162939205470755320047699647604667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461531497429417151134137770332128485277092369635986940679189002154162939205470755320047699647604667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082P06AtanDown ^ 2)) * q11EdgeS004G016082P06AtanH2)) = q11EdgeS004G016082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P06AtanDown ^ 2) 1 4 q11EdgeS004G016082P06AtanH2 q11EdgeS004G016082P06AtanH1 q11EdgeS004G016082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_44620be10460af8f : q11EdgeS004G016082P06AtanH0 = N3.frac (8936341681632864966395656682587781951114183693867739416935523339517100526421633960761527401516445180154484762205097689981093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G016082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P06AtanH0_exact : hsum (-q11EdgeS004G016082P06AtanDown ^ 2) 0 6 = q11EdgeS004G016082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G016082P06AtanDown = N3.frac (-67315559921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67315559921 : Int) * (-67315559921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4531384607477741526241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanDown) = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P06AtanDown ^ 2) = (q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanDown) := pow_two q11EdgeS004G016082P06AtanDown
  have hBridge8 : (q11EdgeS004G016082P06AtanDown ^ 2) = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P06AtanDown ^ 2)) = N3.frac (-4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P06AtanH0 = N3.frac (8936341681632864966395656682587781951114183693867739416935523339517100526421633960761527401516445180154484762205097689981093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_44620be10460af8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P06AtanH1 = N3.frac (2461531497429417151134137770332128485277092369635986940679189002154162939205470755320047699647604667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f43c04e2340df403
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4531384607477741526241 : Int) * (2461531497429417151134137770332128485277092369635986940679189002154162939205470755320047699647604667 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-11154145938273296762103248402654193438246878285520055022711330896243483866720778630193747599232405770919728680472374566747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P06AtanDown ^ 2)) * q11EdgeS004G016082P06AtanH1) = N3.frac (-11154145938273296762103248402654193438246878285520055022711330896243483866720778630193747599232405770919728680472374566747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-11154145938273296762103248402654193438246878285520055022711330896243483866720778630193747599232405770919728680472374566747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8936341681632864966395656682587781951114183693867739416935523339517100526421633960761527401516445180154484762205097689981093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082P06AtanDown ^ 2)) * q11EdgeS004G016082P06AtanH1)) = N3.frac (8936341681632864966395656682587781951114183693867739416935523339517100526421633960761527401516445180154484762205097689981093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8936341681632864966395656682587781951114183693867739416935523339517100526421633960761527401516445180154484762205097689981093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8936341681632864966395656682587781951114183693867739416935523339517100526421633960761527401516445180154484762205097689981093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082P06AtanDown ^ 2)) * q11EdgeS004G016082P06AtanH1)) = q11EdgeS004G016082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P06AtanDown ^ 2) 0 5 q11EdgeS004G016082P06AtanH1 q11EdgeS004G016082P06AtanH0 q11EdgeS004G016082P06AtanH1_exact hBridge33
theorem q11EdgeS004G016082P06AtanP0_exact : (q11EdgeS004G016082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G016082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G016082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3388a5fea46aee59 : q11EdgeS004G016082P06AtanP1 = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G016082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P06AtanP1_exact : (q11EdgeS004G016082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G016082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G016082P06AtanP1 = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3388a5fea46aee59
  have hBridge2 : q11EdgeS004G016082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082P06AtanDown = N3.frac (-67315559921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67315559921 : Int) * (-67315559921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4531384607477741526241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanDown) = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P06AtanDown ^ 2) = (q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanDown) := pow_two q11EdgeS004G016082P06AtanDown
  have hBridge10 : (q11EdgeS004G016082P06AtanDown ^ 2) = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4531384607477741526241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4531384607477741526241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P06AtanP0 * (q11EdgeS004G016082P06AtanDown ^ 2)) = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4531384607477741526241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4531384607477741526241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P06AtanP0 * (q11EdgeS004G016082P06AtanDown ^ 2)) = q11EdgeS004G016082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P06AtanDown ^ 2) 0 q11EdgeS004G016082P06AtanP0 q11EdgeS004G016082P06AtanP1 q11EdgeS004G016082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2275e4eb21b9fe16 : q11EdgeS004G016082P06AtanP2 = N3.frac (20533446460886205645494544910469080091590081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G016082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P06AtanP2_exact : (q11EdgeS004G016082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G016082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G016082P06AtanP2 = N3.frac (20533446460886205645494544910469080091590081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2275e4eb21b9fe16
  have hBridge2 : q11EdgeS004G016082P06AtanP1 = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3388a5fea46aee59
  have hBridge3 : q11EdgeS004G016082P06AtanDown = N3.frac (-67315559921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67315559921 : Int) * (-67315559921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4531384607477741526241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanDown) = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P06AtanDown ^ 2) = (q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanDown) := pow_two q11EdgeS004G016082P06AtanDown
  have hBridge10 : (q11EdgeS004G016082P06AtanDown ^ 2) = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4531384607477741526241 : Int) * (4531384607477741526241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (20533446460886205645494544910469080091590081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P06AtanP1 * (q11EdgeS004G016082P06AtanDown ^ 2)) = N3.frac (20533446460886205645494544910469080091590081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20533446460886205645494544910469080091590081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (20533446460886205645494544910469080091590081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P06AtanP1 * (q11EdgeS004G016082P06AtanDown ^ 2)) = q11EdgeS004G016082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P06AtanDown ^ 2) 1 q11EdgeS004G016082P06AtanP1 q11EdgeS004G016082P06AtanP2 q11EdgeS004G016082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f2051f5fd628364d : q11EdgeS004G016082P06AtanP3 = N3.frac (93044943231328059891842115504271737147248660219478680365476815521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G016082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P06AtanP3_exact : (q11EdgeS004G016082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G016082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G016082P06AtanP3 = N3.frac (93044943231328059891842115504271737147248660219478680365476815521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f2051f5fd628364d
  have hBridge2 : q11EdgeS004G016082P06AtanP2 = N3.frac (20533446460886205645494544910469080091590081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2275e4eb21b9fe16
  have hBridge3 : q11EdgeS004G016082P06AtanDown = N3.frac (-67315559921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67315559921 : Int) * (-67315559921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4531384607477741526241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanDown) = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P06AtanDown ^ 2) = (q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanDown) := pow_two q11EdgeS004G016082P06AtanDown
  have hBridge10 : (q11EdgeS004G016082P06AtanDown ^ 2) = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20533446460886205645494544910469080091590081 : Int) * (4531384607477741526241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (93044943231328059891842115504271737147248660219478680365476815521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P06AtanP2 * (q11EdgeS004G016082P06AtanDown ^ 2)) = N3.frac (93044943231328059891842115504271737147248660219478680365476815521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93044943231328059891842115504271737147248660219478680365476815521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (93044943231328059891842115504271737147248660219478680365476815521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P06AtanP2 * (q11EdgeS004G016082P06AtanDown ^ 2)) = q11EdgeS004G016082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P06AtanDown ^ 2) 2 q11EdgeS004G016082P06AtanP2 q11EdgeS004G016082P06AtanP3 q11EdgeS004G016082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_062c6f34dde58953 : q11EdgeS004G016082P06AtanP4 = N3.frac (421622423562080243949409316728471102100205660379845884059990942862401578779702937586561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G016082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P06AtanP4_exact : (q11EdgeS004G016082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G016082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G016082P06AtanP4 = N3.frac (421622423562080243949409316728471102100205660379845884059990942862401578779702937586561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_062c6f34dde58953
  have hBridge2 : q11EdgeS004G016082P06AtanP3 = N3.frac (93044943231328059891842115504271737147248660219478680365476815521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f2051f5fd628364d
  have hBridge3 : q11EdgeS004G016082P06AtanDown = N3.frac (-67315559921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67315559921 : Int) * (-67315559921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4531384607477741526241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanDown) = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P06AtanDown ^ 2) = (q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanDown) := pow_two q11EdgeS004G016082P06AtanDown
  have hBridge10 : (q11EdgeS004G016082P06AtanDown ^ 2) = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93044943231328059891842115504271737147248660219478680365476815521 : Int) * (4531384607477741526241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (421622423562080243949409316728471102100205660379845884059990942862401578779702937586561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P06AtanP3 * (q11EdgeS004G016082P06AtanDown ^ 2)) = N3.frac (421622423562080243949409316728471102100205660379845884059990942862401578779702937586561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (421622423562080243949409316728471102100205660379845884059990942862401578779702937586561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (421622423562080243949409316728471102100205660379845884059990942862401578779702937586561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P06AtanP3 * (q11EdgeS004G016082P06AtanDown ^ 2)) = q11EdgeS004G016082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P06AtanDown ^ 2) 3 q11EdgeS004G016082P06AtanP3 q11EdgeS004G016082P06AtanP4 q11EdgeS004G016082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9ffd069eac3880bb : q11EdgeS004G016082P06AtanP5 = N3.frac (1910533360296671066461135840123085963265482058275319004771604499493285039782564090913287525181721817190447201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G016082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P06AtanP5_exact : (q11EdgeS004G016082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G016082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G016082P06AtanP5 = N3.frac (1910533360296671066461135840123085963265482058275319004771604499493285039782564090913287525181721817190447201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ffd069eac3880bb
  have hBridge2 : q11EdgeS004G016082P06AtanP4 = N3.frac (421622423562080243949409316728471102100205660379845884059990942862401578779702937586561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_062c6f34dde58953
  have hBridge3 : q11EdgeS004G016082P06AtanDown = N3.frac (-67315559921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67315559921 : Int) * (-67315559921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4531384607477741526241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanDown) = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P06AtanDown ^ 2) = (q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanDown) := pow_two q11EdgeS004G016082P06AtanDown
  have hBridge10 : (q11EdgeS004G016082P06AtanDown ^ 2) = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (421622423562080243949409316728471102100205660379845884059990942862401578779702937586561 : Int) * (4531384607477741526241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1910533360296671066461135840123085963265482058275319004771604499493285039782564090913287525181721817190447201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P06AtanP4 * (q11EdgeS004G016082P06AtanDown ^ 2)) = N3.frac (1910533360296671066461135840123085963265482058275319004771604499493285039782564090913287525181721817190447201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1910533360296671066461135840123085963265482058275319004771604499493285039782564090913287525181721817190447201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1910533360296671066461135840123085963265482058275319004771604499493285039782564090913287525181721817190447201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P06AtanP4 * (q11EdgeS004G016082P06AtanDown ^ 2)) = q11EdgeS004G016082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P06AtanDown ^ 2) 4 q11EdgeS004G016082P06AtanP4 q11EdgeS004G016082P06AtanP5 q11EdgeS004G016082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_55b15b34dc23c5e5 : q11EdgeS004G016082P06AtanP6 = N3.frac (8657361460921061347386742897512452902249801706692752565029661185216550624340438454591994234946893782040041935878487243371066501441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G016082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P06AtanP6_exact : (q11EdgeS004G016082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G016082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G016082P06AtanP6 = N3.frac (8657361460921061347386742897512452902249801706692752565029661185216550624340438454591994234946893782040041935878487243371066501441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_55b15b34dc23c5e5
  have hBridge2 : q11EdgeS004G016082P06AtanP5 = N3.frac (1910533360296671066461135840123085963265482058275319004771604499493285039782564090913287525181721817190447201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ffd069eac3880bb
  have hBridge3 : q11EdgeS004G016082P06AtanDown = N3.frac (-67315559921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67315559921 : Int) * (-67315559921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4531384607477741526241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanDown) = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P06AtanDown ^ 2) = (q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanDown) := pow_two q11EdgeS004G016082P06AtanDown
  have hBridge10 : (q11EdgeS004G016082P06AtanDown ^ 2) = N3.frac (4531384607477741526241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1910533360296671066461135840123085963265482058275319004771604499493285039782564090913287525181721817190447201 : Int) * (4531384607477741526241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8657361460921061347386742897512452902249801706692752565029661185216550624340438454591994234946893782040041935878487243371066501441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P06AtanP5 * (q11EdgeS004G016082P06AtanDown ^ 2)) = N3.frac (8657361460921061347386742897512452902249801706692752565029661185216550624340438454591994234946893782040041935878487243371066501441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8657361460921061347386742897512452902249801706692752565029661185216550624340438454591994234946893782040041935878487243371066501441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8657361460921061347386742897512452902249801706692752565029661185216550624340438454591994234946893782040041935878487243371066501441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P06AtanP5 * (q11EdgeS004G016082P06AtanDown ^ 2)) = q11EdgeS004G016082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P06AtanDown ^ 2) 5 q11EdgeS004G016082P06AtanP5 q11EdgeS004G016082P06AtanP6 q11EdgeS004G016082P06AtanP5_exact hBridge19
def q11EdgeS004G016082P06AtanSeries : QI := ⟨((-9454057375863613265698952433645532783631699120000768484462534354229749817408384761765108218045839474841756135374080288428512184424791298353408664732061229199929 : Rat) / (45045 * 2 ^ 520)), ((-9454057375722990063618288693495460218575698173609974548474095022838018540335455767285902983616611244474084220415714064786565490147111548853514914008083749326279 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G016082P06AtanShifted : QI := ⟨((8586806952292513662747048825075833206924039626453906527409812470631139710685743979007381480533051421089482627052750766234880699830387124620631416640220952977673216832910638359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((8586806952305924536373307307574990561504125457823125793798170604704321709239593752198710638436465378571019708243352480736874150991866538332659427075201450145634213322644013801 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G016082P06AtanPositive : QI := ⟨((14574566026154572393599661320290407895425307356108800764089611721968295444945107900409895309263421972915657117754500613673355064467865557074444344903413493997850706409501998359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((14574566026167983267299644742755906105272765252424819632383769176523482370220095103439169640596360213059552649599512504554779360972607942485777450998948694930855294661867094761 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G016082P06AtanValue : QI := ⟨((1086803517429 : Rat) / 1099511627776), ((1086803517431 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b473d903ead585e6 : q11EdgeS004G016082P06AtanSeries.lo = N3.frac (-9454057375863613265698952433645532783631699120000768484462534354229749817408384761765108218045839474841756135374080288428512184424791298353408664732061229199929) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ec06972dd7263001 : q11EdgeS004G016082P06AtanSeries.hi = N3.frac (-9454057375722990063618288693495460218575698173609974548474095022838018540335455767285902983616611244474084220415714064786565490147111548853514914008083749326279) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P06AtanSeries_exact : atser q11EdgeS004G016082P06AtanRatio = q11EdgeS004G016082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G016082P06AtanRatio q11EdgeS004G016082P06AtanDown q11EdgeS004G016082P06AtanUp q11EdgeS004G016082P06AtanH0 q11EdgeS004G016082P06AtanP6 q11EdgeS004G016082P06AtanSeries
    q11EdgeS004G016082P06AtanDown_exact q11EdgeS004G016082P06AtanUp_exact q11EdgeS004G016082P06AtanH0_exact q11EdgeS004G016082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P06AtanDown = N3.frac (-67315559921) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G016082P06AtanUp = N3.frac (-4207222495) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G016082P06AtanH0 = N3.frac (8936341681632864966395656682587781951114183693867739416935523339517100526421633960761527401516445180154484762205097689981093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_44620be10460af8f
  have hBridge7 : q11EdgeS004G016082P06AtanP6 = N3.frac (8657361460921061347386742897512452902249801706692752565029661185216550624340438454591994234946893782040041935878487243371066501441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_55b15b34dc23c5e5
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-67315559921 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67315559920 rfl
  have hBridge11 : q11EdgeS004G016082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-67315559921 : Int) * (8936341681632864966395656682587781951114183693867739416935523339517100526421633960761527401516445180154484762205097689981093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-601554843944487026768308478810881913272709125157554932969536823554757407690516144596371160588263691791600859047098689641580947198573653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanH0) = N3.frac (-601554843944487026768308478810881913272709125157554932969536823554757407690516144596371160588263691791600859047098689641580947198573653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G016082P06AtanDown) = N3.frac (67315559921) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-67315559921) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (67315559921 : Int) * (8657361460921061347386742897512452902249801706692752565029661185216550624340438454591994234946893782040041935878487243371066501441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (582775134180387804980929288278520685185086882497244052027680606655772592913718745893500025529454180637738756555981147805979137115427468346161 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G016082P06AtanDown) * q11EdgeS004G016082P06AtanP6) = N3.frac (582775134180387804980929288278520685185086882497244052027680606655772592913718745893500025529454180637738756555981147805979137115427468346161) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (582775134180387804980929288278520685185086882497244052027680606655772592913718745893500025529454180637738756555981147805979137115427468346161 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (582775134180387804980929288278520685185086882497244052027680606655772592913718745893500025529454180637738756555981147805979137115427468346161 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G016082P06AtanDown) * q11EdgeS004G016082P06AtanP6) / (13 : Rat)) = N3.frac (582775134180387804980929288278520685185086882497244052027680606655772592913718745893500025529454180637738756555981147805979137115427468346161) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-601554843944487026768308478810881913272709125157554932969536823554757407690516144596371160588263691791600859047098689641580947198573653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (582775134180387804980929288278520685185086882497244052027680606655772592913718745893500025529454180637738756555981147805979137115427468346161 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-9454057375863613265698952433645532783631699120000768484462534354229749817408384761765108218045839474841756135374080288428512184424791298353408664732061229199929 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanH0) - (((-q11EdgeS004G016082P06AtanDown) * q11EdgeS004G016082P06AtanP6) / (13 : Rat))) = N3.frac (-9454057375863613265698952433645532783631699120000768484462534354229749817408384761765108218045839474841756135374080288428512184424791298353408664732061229199929) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-601554843944487026768308478810881913272709125157554932969536823554757407690516144596371160588263691791600859047098689641580947198573653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (582775134180387804980929288278520685185086882497244052027680606655772592913718745893500025529454180637738756555981147805979137115427468346161 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-9454057375863609227067272563558044265791731349852420151810438648328469265581780637261039325974930432886579216256608468898929251475437002917988454819705590304199 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanH0) + (((-q11EdgeS004G016082P06AtanDown) * q11EdgeS004G016082P06AtanP6) / (13 : Rat))) = N3.frac (-9454057375863609227067272563558044265791731349852420151810438648328469265581780637261039325974930432886579216256608468898929251475437002917988454819705590304199) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-4207222495 : Int) * 1099511627776 - (-67315559921 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G016082P06AtanUp - q11EdgeS004G016082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-9454057375863609227067272563558044265791731349852420151810438648328469265581780637261039325974930432886579216256608468898929251475437002917988454819705590304199 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-9454057375722990063618288693495460218575698173609974548474095022838018540335455767285902983616611244474084220415714064786565490147111548853514914008083749326279 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanH0) + (((-q11EdgeS004G016082P06AtanDown) * q11EdgeS004G016082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G016082P06AtanUp - q11EdgeS004G016082P06AtanDown)) = N3.frac (-9454057375722990063618288693495460218575698173609974548474095022838018540335455767285902983616611244474084220415714064786565490147111548853514914008083749326279) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G016082P06AtanSeries.lo = N3.frac (-9454057375863613265698952433645532783631699120000768484462534354229749817408384761765108218045839474841756135374080288428512184424791298353408664732061229199929) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b473d903ead585e6
  have hBridge53 : q11EdgeS004G016082P06AtanSeries.hi = N3.frac (-9454057375722990063618288693495460218575698173609974548474095022838018540335455767285902983616611244474084220415714064786565490147111548853514914008083749326279) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec06972dd7263001
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-9454057375863613265698952433645532783631699120000768484462534354229749817408384761765108218045839474841756135374080288428512184424791298353408664732061229199929 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-9454057375863613265698952433645532783631699120000768484462534354229749817408384761765108218045839474841756135374080288428512184424791298353408664732061229199929 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanH0) - (((-q11EdgeS004G016082P06AtanDown) * q11EdgeS004G016082P06AtanP6) / (13 : Rat))) = q11EdgeS004G016082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-9454057375722990063618288693495460218575698173609974548474095022838018540335455767285902983616611244474084220415714064786565490147111548853514914008083749326279 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-9454057375722990063618288693495460218575698173609974548474095022838018540335455767285902983616611244474084220415714064786565490147111548853514914008083749326279 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G016082P06AtanDown * q11EdgeS004G016082P06AtanH0) + (((-q11EdgeS004G016082P06AtanDown) * q11EdgeS004G016082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G016082P06AtanUp - q11EdgeS004G016082P06AtanDown)) = q11EdgeS004G016082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3088e0b0d372c68f : q11EdgeS004G016082P06AtanShifted.lo = N3.frac (8586806952292513662747048825075833206924039626453906527409812470631139710685743979007381480533051421089482627052750766234880699830387124620631416640220952977673216832910638359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_247aa5f4da859f90 : q11EdgeS004G016082P06AtanShifted.hi = N3.frac (8586806952305924536373307307574990561504125457823125793798170604704321709239593752198710638436465378571019708243352480736874150991866538332659427075201450145634213322644013801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P06AtanShifted_exact : atanS q11EdgeS004G016082P06AtanReduced = q11EdgeS004G016082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G016082P06AtanReduced q11EdgeS004G016082P06AtanRatio q11EdgeS004G016082P06AtanIndex q11EdgeS004G016082P06AtanSeries q11EdgeS004G016082P06AtanShifted
    q11EdgeS004G016082P06AtanIndex_exact q11EdgeS004G016082P06AtanRatio_exact q11EdgeS004G016082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G016082P06AtanSeries.lo = N3.frac (-9454057375863613265698952433645532783631699120000768484462534354229749817408384761765108218045839474841756135374080288428512184424791298353408664732061229199929) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b473d903ead585e6
  have hBridge9 : q11EdgeS004G016082P06AtanSeries.hi = N3.frac (-9454057375722990063618288693495460218575698173609974548474095022838018540335455767285902983616611244474084220415714064786565490147111548853514914008083749326279) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec06972dd7263001
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-9454057375863613265698952433645532783631699120000768484462534354229749817408384761765108218045839474841756135374080288428512184424791298353408664732061229199929 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8586806952292513662747048825075833206924039626453906527409812470631139710685743979007381480533051421089482627052750766234880699830387124620631416640220952977673216832910638359 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G016082P06AtanSeries.lo) = N3.frac (8586806952292513662747048825075833206924039626453906527409812470631139710685743979007381480533051421089482627052750766234880699830387124620631416640220952977673216832910638359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-9454057375722990063618288693495460218575698173609974548474095022838018540335455767285902983616611244474084220415714064786565490147111548853514914008083749326279 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8586806952305924536373307307574990561504125457823125793798170604704321709239593752198710638436465378571019708243352480736874150991866538332659427075201450145634213322644013801 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G016082P06AtanSeries.hi) = N3.frac (8586806952305924536373307307574990561504125457823125793798170604704321709239593752198710638436465378571019708243352480736874150991866538332659427075201450145634213322644013801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G016082P06AtanShifted.lo = N3.frac (8586806952292513662747048825075833206924039626453906527409812470631139710685743979007381480533051421089482627052750766234880699830387124620631416640220952977673216832910638359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3088e0b0d372c68f
  have hBridge21 : q11EdgeS004G016082P06AtanShifted.hi = N3.frac (8586806952305924536373307307574990561504125457823125793798170604704321709239593752198710638436465378571019708243352480736874150991866538332659427075201450145634213322644013801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_247aa5f4da859f90
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (8586806952292513662747048825075833206924039626453906527409812470631139710685743979007381480533051421089482627052750766234880699830387124620631416640220952977673216832910638359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8586806952292513662747048825075833206924039626453906527409812470631139710685743979007381480533051421089482627052750766234880699830387124620631416640220952977673216832910638359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G016082P06AtanSeries.lo) = q11EdgeS004G016082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (8586806952305924536373307307574990561504125457823125793798170604704321709239593752198710638436465378571019708243352480736874150991866538332659427075201450145634213322644013801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8586806952305924536373307307574990561504125457823125793798170604704321709239593752198710638436465378571019708243352480736874150991866538332659427075201450145634213322644013801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G016082P06AtanSeries.hi) = q11EdgeS004G016082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G016082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0d4b4b2705fe77b3 : q11EdgeS004G016082P06AtanPositive.lo = N3.frac (14574566026154572393599661320290407895425307356108800764089611721968295444945107900409895309263421972915657117754500613673355064467865557074444344903413493997850706409501998359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_60427a1302198c61 : q11EdgeS004G016082P06AtanPositive.hi = N3.frac (14574566026167983267299644742755906105272765252424819632383769176523482370220095103439169640596360213059552649599512504554779360972607942485777450998948694930855294661867094761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P06AtanPositive_exact : atanP q11EdgeS004G016082P06AtanMagnitude = q11EdgeS004G016082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G016082P06AtanMagnitude q11EdgeS004G016082P06AtanReduced q11EdgeS004G016082P06AtanShifted q11EdgeS004G016082P06AtanPositive
    q11EdgeS004G016082P06AtanReduced_exact q11EdgeS004G016082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P06AtanMagnitude = N3.frac (1996803690453397) (1314972119140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1314972119140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1314972119140624 rfl
  have hInt7 : (1 : Int) * 1314972119140625 < (1996803690453397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 681831571312771 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G016082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G016082P06AtanShifted.lo = N3.frac (8586806952292513662747048825075833206924039626453906527409812470631139710685743979007381480533051421089482627052750766234880699830387124620631416640220952977673216832910638359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3088e0b0d372c68f
  have hBridge24 : q11EdgeS004G016082P06AtanShifted.hi = N3.frac (8586806952305924536373307307574990561504125457823125793798170604704321709239593752198710638436465378571019708243352480736874150991866538332659427075201450145634213322644013801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_247aa5f4da859f90
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (8586806952305924536373307307574990561504125457823125793798170604704321709239593752198710638436465378571019708243352480736874150991866538332659427075201450145634213322644013801 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14574566026154572393599661320290407895425307356108800764089611721968295444945107900409895309263421972915657117754500613673355064467865557074444344903413493997850706409501998359 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082P06AtanShifted.hi) = N3.frac (14574566026154572393599661320290407895425307356108800764089611721968295444945107900409895309263421972915657117754500613673355064467865557074444344903413493997850706409501998359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (8586806952292513662747048825075833206924039626453906527409812470631139710685743979007381480533051421089482627052750766234880699830387124620631416640220952977673216832910638359 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14574566026167983267299644742755906105272765252424819632383769176523482370220095103439169640596360213059552649599512504554779360972607942485777450998948694930855294661867094761 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082P06AtanShifted.lo) = N3.frac (14574566026167983267299644742755906105272765252424819632383769176523482370220095103439169640596360213059552649599512504554779360972607942485777450998948694930855294661867094761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G016082P06AtanPositive.lo = N3.frac (14574566026154572393599661320290407895425307356108800764089611721968295444945107900409895309263421972915657117754500613673355064467865557074444344903413493997850706409501998359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d4b4b2705fe77b3
  have hBridge46 : q11EdgeS004G016082P06AtanPositive.hi = N3.frac (14574566026167983267299644742755906105272765252424819632383769176523482370220095103439169640596360213059552649599512504554779360972607942485777450998948694930855294661867094761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60427a1302198c61
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (14574566026154572393599661320290407895425307356108800764089611721968295444945107900409895309263421972915657117754500613673355064467865557074444344903413493997850706409501998359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14574566026154572393599661320290407895425307356108800764089611721968295444945107900409895309263421972915657117754500613673355064467865557074444344903413493997850706409501998359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082P06AtanShifted.hi) = q11EdgeS004G016082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (14574566026167983267299644742755906105272765252424819632383769176523482370220095103439169640596360213059552649599512504554779360972607942485777450998948694930855294661867094761 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14574566026167983267299644742755906105272765252424819632383769176523482370220095103439169640596360213059552649599512504554779360972607942485777450998948694930855294661867094761 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082P06AtanShifted.lo) = q11EdgeS004G016082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G016082P06AtanValue_exact : atanI q11EdgeS004G016082P06AtanArgument = q11EdgeS004G016082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G016082P06AtanArgument q11EdgeS004G016082P06AtanMagnitude q11EdgeS004G016082P06AtanPositive q11EdgeS004G016082P06AtanValue
    q11EdgeS004G016082P06AtanMagnitude_exact q11EdgeS004G016082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P06AtanArgument = N3.frac (1996803690453397) (1314972119140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1314972119140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1314972119140624 rfl
  have hInt7 : (0 : Int) * 1314972119140625 ≤ (1996803690453397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1996803690453397 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G016082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082P06AtanPositive.lo = N3.frac (14574566026154572393599661320290407895425307356108800764089611721968295444945107900409895309263421972915657117754500613673355064467865557074444344903413493997850706409501998359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d4b4b2705fe77b3
  have hBridge10 : q11EdgeS004G016082P06AtanPositive.hi = N3.frac (14574566026167983267299644742755906105272765252424819632383769176523482370220095103439169640596360213059552649599512504554779360972607942485777450998948694930855294661867094761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60427a1302198c61
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1086803517429 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (14574566026154572393599661320290407895425307356108800764089611721968295444945107900409895309263421972915657117754500613673355064467865557074444344903413493997850706409501998359 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13781208086363694067443460618155392212094813755531440835668475963597491423800699498830708916912573475510969502769693909441025679150313846653264032455513681743018649228970819584 rfl
  have hInt13 : (14574566026154572393599661320290407895425307356108800764089611721968295444945107900409895309263421972915657117754500613673355064467865557074444344903413493997850706409501998359 : Int) * 1099511627776 < ((1086803517429 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 963779906904476986030952371204528169065050340869544508559010003991543262104157033640981213969461800375199565882900430419993452960626906355454320070830510256981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS004G016082P06AtanPositive.lo) = N3.frac (1086803517429) 1099511627776 := root129_rdn_cert (1086803517429 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1086803517431 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (14574566026167983267299644742755906105272765252424819632383769176523482370220095103439169640596360213059552649599512504554779360972607942485777450998948694930855294661867094761 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13781631664862643713224471536987936064985489241168874739859312229062112758182661190291903011521902888227069123227619220824974034195391894904562223684278241577612876039151681535 rfl
  have hInt17 : (14574566026167983267299644742755906105272765252424819632383769176523482370220095103439169640596360213059552649599512504554779360972607942485777450998948694930855294661867094761 : Int) * 1099511627776 ≤ (1086803517431 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 963356328405527340249941452371984316174374855232110604368173738526921927722195342179787119360132387659099945424975119036045097915548858104156128842065950422387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS004G016082P06AtanPositive.hi) = N3.frac (1086803517431) 1099511627776 := root129_rup_cert (1086803517431 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G016082P06AtanValue.lo = N3.frac (1086803517429) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G016082P06AtanValue.hi = N3.frac (1086803517431) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086803517429 : Int) * 1099511627776 = (1086803517429 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G016082P06AtanPositive.lo) = q11EdgeS004G016082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1086803517431 : Int) * 1099511627776 = (1086803517431 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G016082P06AtanPositive.hi) = q11EdgeS004G016082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G016082P06 : EV := ⟨⟨((-77552021219 : Rat) / 1099511627776), ((-77552021215 : Rat) / 1099511627776)⟩, ⟨((628042481471 : Rat) / 2199023255552), ((628042481473 : Rat) / 2199023255552)⟩, ⟨((1086803517429 : Rat) / 1099511627776), ((1086803517431 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G016082P06AtU_exact : edge q11EdgeS004G016082P06U q11EdgeS004G016082Y = q11EdgeS004G016082P06 := by
  refine q11Edge082_exact q11EdgeS004G016082P06U q11EdgeS004G016082Y q11EdgeS004G016082P06LogArgument q11EdgeS004G016082P06AtanArgument q11EdgeS004G016082P06LogValue q11EdgeS004G016082P06AtanValue q11EdgeS004G016082P06
    q11EdgeS004G016082P06LogArgument_exact q11EdgeS004G016082P06AtanArgument_exact q11EdgeS004G016082P06LogValue_exact q11EdgeS004G016082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P06U = N3.frac (5990411071360191) (5390721366076250) := rfl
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
  have hInt17 : 0 < (5390721366076250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5390721366076249 rfl
  have hInt18 : (0 : Int) * 5390721366076250 ≤ (5990411071360191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5990411071360191 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G016082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (8625154185722 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8625154185721 rfl
  have hInt22 : (0 : Int) * 8625154185722 ≤ (6311866171875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6311866171875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G016082P06LogValue.lo = N3.frac (628042481471) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G016082P06LogValue.hi = N3.frac (628042481473) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (628042481471 : Int) * (2199023255552 : Int) = (628042481471 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P06LogValue.lo) = N3.frac (628042481471) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (628042481473 : Int) * (2199023255552 : Int) = (628042481473 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P06LogValue.hi) = N3.frac (628042481473) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G016082P06AtanValue.lo = N3.frac (1086803517429) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G016082P06AtanValue.hi = N3.frac (1086803517431) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((628042481471 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1570980774081 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1570980774081) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11854321648202720047267840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5990411071360191 : Int) * (-1570980774081 : Int) * (11854321648202720047267840000 : Int) = (-9410820621948825386748009471 : Int) * 5390721366076250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P06LogValue.lo) - (1 : Rat))) = N3.frac (-9410820621948825386748009471) (11854321648202720047267840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6311866171875 : Int) * (1086803517429 : Int) * (9483457318562176037814272 : Int) = (6859758357134867072109375 : Int) * 8625154185722 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G016082Y * q11EdgeS004G016082P06AtanValue.lo) = N3.frac (6859758357134867072109375) (9483457318562176037814272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11854321648202720047267840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11854321648202720047267840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9410820621948825386748009471 : Int) * 9483457318562176037814272 + (6859758357134867072109375 : Int) * 11854321648202720047267840000) * (11854321648202720047267840000 : Int) = (-836122675530241546611290721 : Int) * 11854321648202720047267840000 * 9483457318562176037814272 := rfl
  have hBridge57 : ((q11EdgeS004G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P06AtanValue.lo)) = N3.frac (-836122675530241546611290721) (11854321648202720047267840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((628042481473 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1570980774079 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1570980774079) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11854321648202720047267840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5990411071360191 : Int) * (-1570980774079 : Int) * (11854321648202720047267840000 : Int) = (-9410820621936844564605289089 : Int) * 5390721366076250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P06LogValue.hi) - (1 : Rat))) = N3.frac (-9410820621936844564605289089) (11854321648202720047267840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6311866171875 : Int) * (1086803517431 : Int) * (9483457318562176037814272 : Int) = (6859758357147490804453125 : Int) * 8625154185722 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G016082Y * q11EdgeS004G016082P06AtanValue.hi) = N3.frac (6859758357147490804453125) (9483457318562176037814272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11854321648202720047267840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11854321648202720047267840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9410820621936844564605289089 : Int) * 9483457318562176037814272 + (6859758357147490804453125 : Int) * 11854321648202720047267840000) * (11854321648202720047267840000 : Int) = (-836122675502481059038882839 : Int) * 11854321648202720047267840000 * 9483457318562176037814272 := rfl
  have hBridge77 : ((q11EdgeS004G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P06AtanValue.hi)) = N3.frac (-836122675502481059038882839) (11854321648202720047267840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11854321648202720047267840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-77552021219 : Int) * 11854321648202720047267840000 ≤ (-836122675530241546611290721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5588231490188173269222293504 rfl
  have hInt80 : (-836122675530241546611290721 : Int) * 1099511627776 < ((-77552021219 : Int)+1) * 11854321648202720047267840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6266090158014546778045546495 rfl
  have hBridge81 : (rdn ((q11EdgeS004G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P06AtanValue.lo))) = N3.frac (-77552021219) 1099511627776 := root129_rdn_cert (-77552021219 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11854321648202720047267840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-77552021215 : Int)-1) * 11854321648202720047267840000 < (-836122675502481059038882839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 548245424173622129051303935 rfl
  have hInt84 : (-836122675502481059038882839 : Int) * 1099511627776 ≤ (-77552021215 : Int) * 11854321648202720047267840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11306076224029097918216536064 rfl
  have hBridge85 : (rup ((q11EdgeS004G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P06AtanValue.hi))) = N3.frac (-77552021215) 1099511627776 := root129_rup_cert (-77552021215 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G016082P06.g.lo = N3.frac (-77552021219) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-77552021219 : Int) * 1099511627776 = (-77552021219 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P06AtanValue.lo))) = q11EdgeS004G016082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G016082P06.g.hi = N3.frac (-77552021215) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-77552021215 : Int) * 1099511627776 = (-77552021215 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P06AtanValue.hi))) = q11EdgeS004G016082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G016082P06.l.lo = N3.frac (628042481471) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (628042481471 : Int) * 2199023255552 = (628042481471 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P06LogValue.lo) = q11EdgeS004G016082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G016082P06.l.hi = N3.frac (628042481473) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (628042481473 : Int) * 2199023255552 = (628042481473 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P06LogValue.hi) = q11EdgeS004G016082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G016082P06.a.lo = N3.frac (1086803517429) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1086803517429 : Int) * 1099511627776 = (1086803517429 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G016082P06AtanValue.lo = q11EdgeS004G016082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G016082P06.a.hi = N3.frac (1086803517431) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1086803517431 : Int) * 1099511627776 = (1086803517431 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G016082P06AtanValue.hi = q11EdgeS004G016082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G016082P06_exact : edge (q11EdgeS004G016082X - pinnedEdge 6) q11EdgeS004G016082Y = q11EdgeS004G016082P06 := by
  rw [q11EdgeS004G016082P06U_exact]
  exact q11EdgeS004G016082P06AtU_exact

end Li2Lean.P0.Q11Data
end
