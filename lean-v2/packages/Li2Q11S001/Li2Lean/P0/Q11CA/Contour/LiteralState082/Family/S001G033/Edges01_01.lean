/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G033.Coordinates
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
def q11EdgeS001G033082P01U : Rat := ((5074318423292776330727 : Rat) / 2507961874918552302500)
def q11EdgeS001G033082P01LogArgument : Rat := ((25853089631619437910589057146875965684348529 : Rat) / 6289872766044980184733568102428051506250000)
def q11EdgeS001G033082P01AtanArgument : Rat := ((5074318423292776330727 : Rat) / 323082297025000000000)
theorem q11EdgeS001G033082P01U_exact : q11EdgeS001G033082X - pinnedEdge 1 = q11EdgeS001G033082P01U := by
  have hBridge1 : q11EdgeS001G033082X = N3.frac (12029608252774466888329) (5015923749837104605000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2507961874918552302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029608252774466888329 : Int) * 32 - (12 : Int) * 5015923749837104605000) * (2507961874918552302500 : Int) = (5074318423292776330727 : Int) * 5015923749837104605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G033082X - pinnedEdge 1) = N3.frac (5074318423292776330727) (2507961874918552302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G033082P01U = N3.frac (5074318423292776330727) (2507961874918552302500) := rfl
  have hInt9 : (2507961874918552302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2507961874918552302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5074318423292776330727 : Int) * 2507961874918552302500 = (5074318423292776330727 : Int) * 2507961874918552302500 := rfl
  have hBridge12 : (q11EdgeS001G033082X - pinnedEdge 1) = q11EdgeS001G033082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G033082P01LogArgument_exact : q11EdgeS001G033082P01U ^ 2 + q11EdgeS001G033082Y ^ 2 = q11EdgeS001G033082P01LogArgument := by
  have hBridge1 : q11EdgeS001G033082P01U = N3.frac (5074318423292776330727) (2507961874918552302500) := rfl
  have hInt2 : (2507961874918552302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2507961874918552302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6289872766044980184733568102428051506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5074318423292776330727 : Int) * (5074318423292776330727 : Int) * (6289872766044980184733568102428051506250000 : Int) = (25748707460968487586738432146875965684348529 : Int) * 2507961874918552302500 * 2507961874918552302500 := rfl
  have hBridge6 : (q11EdgeS001G033082P01U * q11EdgeS001G033082P01U) = N3.frac (25748707460968487586738432146875965684348529) (6289872766044980184733568102428051506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P01U ^ 2) = (q11EdgeS001G033082P01U * q11EdgeS001G033082P01U) := pow_two q11EdgeS001G033082P01U
  have hBridge8 : (q11EdgeS001G033082P01U ^ 2) = N3.frac (25748707460968487586738432146875965684348529) (6289872766044980184733568102428051506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082Y = N3.frac (129232918810000000) (1003184749967420921) := rfl
  have hInt10 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006379642567196829557370896388488241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (129232918810000000 : Int) * (129232918810000000 : Int) * (1006379642567196829557370896388488241 : Int) = (16701147304152051816100000000000000 : Int) * 1003184749967420921 * 1003184749967420921 := rfl
  have hBridge14 : (q11EdgeS001G033082Y * q11EdgeS001G033082Y) = N3.frac (16701147304152051816100000000000000) (1006379642567196829557370896388488241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G033082Y ^ 2) = (q11EdgeS001G033082Y * q11EdgeS001G033082Y) := pow_two q11EdgeS001G033082Y
  have hBridge16 : (q11EdgeS001G033082Y ^ 2) = N3.frac (16701147304152051816100000000000000) (1006379642567196829557370896388488241) := hBridge15.trans hBridge14
  have hInt17 : (6289872766044980184733568102428051506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006379642567196829557370896388488241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6289872766044980184733568102428051506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25748707460968487586738432146875965684348529 : Int) * 1006379642567196829557370896388488241 + (16701147304152051816100000000000000 : Int) * 6289872766044980184733568102428051506250000) * (6289872766044980184733568102428051506250000 : Int) = (25853089631619437910589057146875965684348529 : Int) * 6289872766044980184733568102428051506250000 * 1006379642567196829557370896388488241 := rfl
  have hBridge21 : ((q11EdgeS001G033082P01U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = N3.frac (25853089631619437910589057146875965684348529) (6289872766044980184733568102428051506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G033082P01LogArgument = N3.frac (25853089631619437910589057146875965684348529) (6289872766044980184733568102428051506250000) := rfl
  have hInt23 : (6289872766044980184733568102428051506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6289872766044980184733568102428051506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25853089631619437910589057146875965684348529 : Int) * 6289872766044980184733568102428051506250000 = (25853089631619437910589057146875965684348529 : Int) * 6289872766044980184733568102428051506250000 := rfl
  have hBridge26 : ((q11EdgeS001G033082P01U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = q11EdgeS001G033082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G033082P01AtanArgument_exact : q11EdgeS001G033082P01U / q11EdgeS001G033082Y = q11EdgeS001G033082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G033082P01U = N3.frac (5074318423292776330727) (2507961874918552302500) := rfl
  have hBridge2 : q11EdgeS001G033082Y = N3.frac (129232918810000000) (1003184749967420921) := rfl
  have hInt3 : (2507961874918552302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (323082297025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (129232918810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5074318423292776330727 : Int) * 1003184749967420921 * (323082297025000000000 : Int) = (5074318423292776330727 : Int) * 2507961874918552302500 * (129232918810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G033082P01U / q11EdgeS001G033082Y) = N3.frac (5074318423292776330727) (323082297025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G033082P01AtanArgument = N3.frac (5074318423292776330727) (323082297025000000000) := rfl
  have hInt10 : (323082297025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (323082297025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5074318423292776330727 : Int) * 323082297025000000000 = (5074318423292776330727 : Int) * 323082297025000000000 := rfl
  have hBridge13 : (q11EdgeS001G033082P01U / q11EdgeS001G033082Y) = q11EdgeS001G033082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G033082P01LogK : Int := 2
def q11EdgeS001G033082P01LogDown : Rat := ((141227879925 : Rat) / 137438953472)
def q11EdgeS001G033082P01LogUp : Rat := ((1129823039401 : Rat) / 1099511627776)
def q11EdgeS001G033082P01LogY : Rat := ((3788926453 : Rat) / 278666833397)
theorem q11EdgeS001G033082P01LogK_exact : logRed q11EdgeS001G033082P01LogArgument = q11EdgeS001G033082P01LogK := by
  have hBridge1 : q11EdgeS001G033082P01LogArgument = N3.frac (25853089631619437910589057146875965684348529) (6289872766044980184733568102428051506250000) := rfl
  have hInt2 : (6289872766044980184733568102428051506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-990209771820366623642104944343704740596431 : Int) * 25853089631619437910589057146875965684348529 + (4070031769668756928163634962727960508901782 : Int) * 6289872766044980184733568102428051506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G033082P01LogArgument.num = (25853089631619437910589057146875965684348529 : Int) ∧ q11EdgeS001G033082P01LogArgument.den = (6289872766044980184733568102428051506250000 : Nat) := N3.canonical hInt2 (-990209771820366623642104944343704740596431) (4070031769668756928163634962727960508901782) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25853089631619437910589057146875965684348529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25853089631619437910589057146875965684348529 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25853089631619437910589057146875965684348529 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6289872766044980184733568102428051506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6289872766044980184733568102428051506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6289872766044980184733568102428051506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6289872766044980184733568102428051506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25853089631619437910589057146875965684348529 : Int) * 1 * (25159491064179920738934272409712206025000000 : Int) = (25853089631619437910589057146875965684348529 : Int) * 6289872766044980184733568102428051506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G033082P01LogArgument / pow2z (2 : Int)) = N3.frac (25853089631619437910589057146875965684348529) (25159491064179920738934272409712206025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25159491064179920738934272409712206025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25159491064179920738934272409712206024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25853089631619437910589057146875965684348529 : Int) * 3 ≤ (4 : Int) * 25159491064179920738934272409712206025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23078695361861369223969918198220927046954413 rfl
  have hBridge42 : (q11EdgeS001G033082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25159491064179920738934272409712206025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25159491064179920738934272409712206024999999 rfl
  have hInt45 : (2 : Int) * 25159491064179920738934272409712206025000000 ≤ (25853089631619437910589057146875965684348529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27240286766498472253898626621203485003045587 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G033082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G033082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G033082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25853089631619437910589057146875965684348529 : Int) - (Nat.log2 6289872766044980184733568102428051506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G033082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G033082P01LogDown_exact : rdn (q11EdgeS001G033082P01LogArgument / pow2z q11EdgeS001G033082P01LogK) = q11EdgeS001G033082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G033082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G033082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P01LogArgument = N3.frac (25853089631619437910589057146875965684348529) (6289872766044980184733568102428051506250000) := rfl
  have hInt10 : (6289872766044980184733568102428051506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25853089631619437910589057146875965684348529 : Int) * 1 * (25159491064179920738934272409712206025000000 : Int) = (25853089631619437910589057146875965684348529 : Int) * 6289872766044980184733568102428051506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P01LogArgument / pow2z q11EdgeS001G033082P01LogK) = N3.frac (25853089631619437910589057146875965684348529) (25159491064179920738934272409712206025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25159491064179920738934272409712206025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1129823039400 : Int) * 25159491064179920738934272409712206025000000 ≤ (25853089631619437910589057146875965684348529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11817858320124999806072652325476541901141504 rfl
  have hInt18 : (25853089631619437910589057146875965684348529 : Int) * 1099511627776 < ((1129823039400 : Int)+1) * 25159491064179920738934272409712206025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13341632744054920932861620084235664123858495 rfl
  have hBridge19 : (rdn (q11EdgeS001G033082P01LogArgument / pow2z q11EdgeS001G033082P01LogK)) = N3.frac (1129823039400) 1099511627776 := root129_rdn_cert (1129823039400 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082P01LogDown = N3.frac (141227879925) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1129823039400 : Int) * 137438953472 = (141227879925 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G033082P01LogArgument / pow2z q11EdgeS001G033082P01LogK)) = q11EdgeS001G033082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082P01LogUp_exact : rup (q11EdgeS001G033082P01LogArgument / pow2z q11EdgeS001G033082P01LogK) = q11EdgeS001G033082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G033082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G033082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P01LogArgument = N3.frac (25853089631619437910589057146875965684348529) (6289872766044980184733568102428051506250000) := rfl
  have hInt10 : (6289872766044980184733568102428051506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25853089631619437910589057146875965684348529 : Int) * 1 * (25159491064179920738934272409712206025000000 : Int) = (25853089631619437910589057146875965684348529 : Int) * 6289872766044980184733568102428051506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P01LogArgument / pow2z q11EdgeS001G033082P01LogK) = N3.frac (25853089631619437910589057146875965684348529) (25159491064179920738934272409712206025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25159491064179920738934272409712206025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1129823039401 : Int)-1) * 25159491064179920738934272409712206025000000 < (25853089631619437910589057146875965684348529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11817858320124999806072652325476541901141503 rfl
  have hInt18 : (25853089631619437910589057146875965684348529 : Int) * 1099511627776 ≤ (1129823039401 : Int) * 25159491064179920738934272409712206025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13341632744054920932861620084235664123858496 rfl
  have hBridge19 : (rup (q11EdgeS001G033082P01LogArgument / pow2z q11EdgeS001G033082P01LogK)) = N3.frac (1129823039401) 1099511627776 := root129_rup_cert (1129823039401 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082P01LogUp = N3.frac (1129823039401) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1129823039401 : Int) * 1099511627776 = (1129823039401 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G033082P01LogArgument / pow2z q11EdgeS001G033082P01LogK)) = q11EdgeS001G033082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082P01LogY_exact : logCoordinate q11EdgeS001G033082P01LogDown = q11EdgeS001G033082P01LogY := by
  have hBridge1 : q11EdgeS001G033082P01LogDown = N3.frac (141227879925) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((141227879925 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (3788926453 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G033082P01LogDown - (1 : Rat)) = N3.frac (3788926453) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((141227879925 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (278666833397 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G033082P01LogDown + (1 : Rat)) = N3.frac (278666833397) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3788926453 : Int) * 137438953472 * (278666833397 : Int) = (3788926453 : Int) * 137438953472 * (278666833397 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G033082P01LogDown - (1 : Rat)) / (q11EdgeS001G033082P01LogDown + (1 : Rat))) = N3.frac (3788926453) (278666833397) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G033082P01LogDown = ((q11EdgeS001G033082P01LogDown - (1 : Rat)) / (q11EdgeS001G033082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G033082P01LogDown = N3.frac (3788926453) (278666833397) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G033082P01LogY = N3.frac (3788926453) (278666833397) := rfl
  have hInt23 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3788926453 : Int) * 278666833397 = (3788926453 : Int) * 278666833397 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G033082P01LogDown = q11EdgeS001G033082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G033082P01LogH0 : Rat := ((9785495670325944908834645980308687958769037127192967527793082288716923900803879081567831042276228375212109246973156492 : Rat) / 9784892632198930902749197417439493714502813240179943307553082767287536577282733794683255680978745290707127668784874785)
def q11EdgeS001G033082P01LogH1 : Rat := ((42006105687770680514352785072423678085474984434996781737121695918690122532215095722162002117123 : Rat) / 126004338714046081890733816727544003208441975718506288746351062403133498341620450130559505957865)
def q11EdgeS001G033082P01LogH2 : Rat := ((324565446364021354987037377257774804286250450816108380848410939065478752 : Rat) / 1622612937265928740107035529626320346834014890567093272393122726981727985)
def q11EdgeS001G033082P01LogH3 : Rat := ((597088594426943037761328670313925448783916141759 : Rat) / 4179019184661250983816787156299272199633623386533)
def q11EdgeS001G033082P01LogH4 : Rat := ((854336448063621088606580 : Rat) / 7687865199515624101401291)
def q11EdgeS001G033082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082P01LogP1 : Rat := ((14355963666243161209 : Rat) / 77655204035511354559609)
def q11EdgeS001G033082P01LogP2 : Rat := ((206093692786493786518828391761562341681 : Rat) / 6030330713796898966546590413130262914334232881)
def q11EdgeS001G033082P01LogP3 : Rat := ((2958673565484785086304299425019108925570580501278023052329 : Rat) / 468286561981509015903906357756513808610105307522970641383296602303529)
def q11EdgeS001G033082P01LogP4 : Rat := ((42474610206373681016022817777849941881273203369319798873068130808648189905761 : Rat) / 36364888517762216995882775390344589670546024738385653317850234459778787400179062086741560161)
def q11EdgeS001G033082P01LogP5 : Rat := ((609763960860541503854283099627389081990218478677813938346780507633100697090573921592972440825049 : Rat) / 2823922837575449033982452357125395011400523301639233277793097479736662792866589839735427324957790848688925734137049)
def q11EdgeS001G033082P01LogP6 : Rat := ((8753749267098450864344565089200541437830334825990634270664183034383283875845249623399131938702156891284333872324241 : Rat) / 219292304132461685259629177780321757090790468453811390275206692104157134171218725543050190371699039446623556203319560721607672709045853841)
theorem q11EdgeS001G033082P01LogH6_exact : hsum (q11EdgeS001G033082P01LogY ^ 2) 6 0 = q11EdgeS001G033082P01LogH6 := by
  have hBridge1 : q11EdgeS001G033082P01LogY = N3.frac (3788926453) (278666833397) := rfl
  have hInt2 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3788926453 : Int) * (3788926453 : Int) * (77655204035511354559609 : Int) = (14355963666243161209 : Int) * 278666833397 * 278666833397 := rfl
  have hBridge6 : (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogY) = N3.frac (14355963666243161209) (77655204035511354559609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P01LogY ^ 2) = (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogY) := pow_two q11EdgeS001G033082P01LogY
  have hBridge8 : (q11EdgeS001G033082P01LogY ^ 2) = N3.frac (14355963666243161209) (77655204035511354559609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G033082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G033082P01LogH5_exact : hsum (q11EdgeS001G033082P01LogY ^ 2) 5 1 = q11EdgeS001G033082P01LogH5 := by
  have hBridge1 : q11EdgeS001G033082P01LogY = N3.frac (3788926453) (278666833397) := rfl
  have hInt2 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3788926453 : Int) * (3788926453 : Int) * (77655204035511354559609 : Int) = (14355963666243161209 : Int) * 278666833397 * 278666833397 := rfl
  have hBridge6 : (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogY) = N3.frac (14355963666243161209) (77655204035511354559609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P01LogY ^ 2) = (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogY) := pow_two q11EdgeS001G033082P01LogY
  have hBridge8 : (q11EdgeS001G033082P01LogY ^ 2) = N3.frac (14355963666243161209) (77655204035511354559609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14355963666243161209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 77655204035511354559609 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G033082P01LogY ^ 2) * q11EdgeS001G033082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082P01LogY ^ 2) * q11EdgeS001G033082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082P01LogY ^ 2) * q11EdgeS001G033082P01LogH6)) = q11EdgeS001G033082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P01LogY ^ 2) 5 0 q11EdgeS001G033082P01LogH6 q11EdgeS001G033082P01LogH5 q11EdgeS001G033082P01LogH6_exact hBridge32
theorem q11EdgeS001G033082P01LogH4_exact : hsum (q11EdgeS001G033082P01LogY ^ 2) 4 2 = q11EdgeS001G033082P01LogH4 := by
  have hBridge1 : q11EdgeS001G033082P01LogY = N3.frac (3788926453) (278666833397) := rfl
  have hInt2 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3788926453 : Int) * (3788926453 : Int) * (77655204035511354559609 : Int) = (14355963666243161209 : Int) * 278666833397 * 278666833397 := rfl
  have hBridge6 : (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogY) = N3.frac (14355963666243161209) (77655204035511354559609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P01LogY ^ 2) = (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogY) := pow_two q11EdgeS001G033082P01LogY
  have hBridge8 : (q11EdgeS001G033082P01LogY ^ 2) = N3.frac (14355963666243161209) (77655204035511354559609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P01LogH4 = N3.frac (854336448063621088606580) (7687865199515624101401291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (854207244390624900155699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14355963666243161209 : Int) * (1 : Int) * (854207244390624900155699 : Int) = (14355963666243161209 : Int) * 77655204035511354559609 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G033082P01LogY ^ 2) * q11EdgeS001G033082P01LogH5) = N3.frac (14355963666243161209) (854207244390624900155699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (854207244390624900155699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7687865199515624101401291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 854207244390624900155699 + (14355963666243161209 : Int) * 9) * (7687865199515624101401291 : Int) = (854336448063621088606580 : Int) * 9 * 854207244390624900155699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082P01LogY ^ 2) * q11EdgeS001G033082P01LogH5)) = N3.frac (854336448063621088606580) (7687865199515624101401291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7687865199515624101401291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7687865199515624101401291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (854336448063621088606580 : Int) * 7687865199515624101401291 = (854336448063621088606580 : Int) * 7687865199515624101401291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082P01LogY ^ 2) * q11EdgeS001G033082P01LogH5)) = q11EdgeS001G033082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P01LogY ^ 2) 4 1 q11EdgeS001G033082P01LogH5 q11EdgeS001G033082P01LogH4 q11EdgeS001G033082P01LogH5_exact hBridge32
theorem q11EdgeS001G033082P01LogH3_exact : hsum (q11EdgeS001G033082P01LogY ^ 2) 3 3 = q11EdgeS001G033082P01LogH3 := by
  have hBridge1 : q11EdgeS001G033082P01LogY = N3.frac (3788926453) (278666833397) := rfl
  have hInt2 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3788926453 : Int) * (3788926453 : Int) * (77655204035511354559609 : Int) = (14355963666243161209 : Int) * 278666833397 * 278666833397 := rfl
  have hBridge6 : (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogY) = N3.frac (14355963666243161209) (77655204035511354559609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P01LogY ^ 2) = (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogY) := pow_two q11EdgeS001G033082P01LogY
  have hBridge8 : (q11EdgeS001G033082P01LogY ^ 2) = N3.frac (14355963666243161209) (77655204035511354559609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P01LogH3 = N3.frac (597088594426943037761328670313925448783916141759) (4179019184661250983816787156299272199633623386533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P01LogH4 = N3.frac (854336448063621088606580) (7687865199515624101401291) := rfl
  have hInt19 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7687865199515624101401291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (597002740665892997688112450899896028519089055219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14355963666243161209 : Int) * (854336448063621088606580 : Int) * (597002740665892997688112450899896028519089055219 : Int) = (12264823007148581888031344861345752118155220 : Int) * 77655204035511354559609 * 7687865199515624101401291 := rfl
  have hBridge23 : ((q11EdgeS001G033082P01LogY ^ 2) * q11EdgeS001G033082P01LogH4) = N3.frac (12264823007148581888031344861345752118155220) (597002740665892997688112450899896028519089055219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (597002740665892997688112450899896028519089055219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4179019184661250983816787156299272199633623386533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 597002740665892997688112450899896028519089055219 + (12264823007148581888031344861345752118155220 : Int) * 7) * (4179019184661250983816787156299272199633623386533 : Int) = (597088594426943037761328670313925448783916141759 : Int) * 7 * 597002740665892997688112450899896028519089055219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082P01LogY ^ 2) * q11EdgeS001G033082P01LogH4)) = N3.frac (597088594426943037761328670313925448783916141759) (4179019184661250983816787156299272199633623386533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4179019184661250983816787156299272199633623386533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4179019184661250983816787156299272199633623386533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (597088594426943037761328670313925448783916141759 : Int) * 4179019184661250983816787156299272199633623386533 = (597088594426943037761328670313925448783916141759 : Int) * 4179019184661250983816787156299272199633623386533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082P01LogY ^ 2) * q11EdgeS001G033082P01LogH4)) = q11EdgeS001G033082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P01LogY ^ 2) 3 2 q11EdgeS001G033082P01LogH4 q11EdgeS001G033082P01LogH3 q11EdgeS001G033082P01LogH4_exact hBridge32
theorem q11EdgeS001G033082P01LogH2_exact : hsum (q11EdgeS001G033082P01LogY ^ 2) 2 4 = q11EdgeS001G033082P01LogH2 := by
  have hBridge1 : q11EdgeS001G033082P01LogY = N3.frac (3788926453) (278666833397) := rfl
  have hInt2 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3788926453 : Int) * (3788926453 : Int) * (77655204035511354559609 : Int) = (14355963666243161209 : Int) * 278666833397 * 278666833397 := rfl
  have hBridge6 : (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogY) = N3.frac (14355963666243161209) (77655204035511354559609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P01LogY ^ 2) = (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogY) := pow_two q11EdgeS001G033082P01LogY
  have hBridge8 : (q11EdgeS001G033082P01LogY ^ 2) = N3.frac (14355963666243161209) (77655204035511354559609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P01LogH2 = N3.frac (324565446364021354987037377257774804286250450816108380848410939065478752) (1622612937265928740107035529626320346834014890567093272393122726981727985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P01LogH3 = N3.frac (597088594426943037761328670313925448783916141759) (4179019184661250983816787156299272199633623386533) := rfl
  have hInt19 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4179019184661250983816787156299272199633623386533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (324522587453185748021407105925264069366802978113418654478624545396345597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14355963666243161209 : Int) * (597088594426943037761328670313925448783916141759 : Int) * (324522587453185748021407105925264069366802978113418654478624545396345597 : Int) = (8571782167121393126054266502146983889494540537945273957278733826631 : Int) * 77655204035511354559609 * 4179019184661250983816787156299272199633623386533 := rfl
  have hBridge23 : ((q11EdgeS001G033082P01LogY ^ 2) * q11EdgeS001G033082P01LogH3) = N3.frac (8571782167121393126054266502146983889494540537945273957278733826631) (324522587453185748021407105925264069366802978113418654478624545396345597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (324522587453185748021407105925264069366802978113418654478624545396345597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1622612937265928740107035529626320346834014890567093272393122726981727985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 324522587453185748021407105925264069366802978113418654478624545396345597 + (8571782167121393126054266502146983889494540537945273957278733826631 : Int) * 5) * (1622612937265928740107035529626320346834014890567093272393122726981727985 : Int) = (324565446364021354987037377257774804286250450816108380848410939065478752 : Int) * 5 * 324522587453185748021407105925264069366802978113418654478624545396345597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082P01LogY ^ 2) * q11EdgeS001G033082P01LogH3)) = N3.frac (324565446364021354987037377257774804286250450816108380848410939065478752) (1622612937265928740107035529626320346834014890567093272393122726981727985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1622612937265928740107035529626320346834014890567093272393122726981727985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1622612937265928740107035529626320346834014890567093272393122726981727985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (324565446364021354987037377257774804286250450816108380848410939065478752 : Int) * 1622612937265928740107035529626320346834014890567093272393122726981727985 = (324565446364021354987037377257774804286250450816108380848410939065478752 : Int) * 1622612937265928740107035529626320346834014890567093272393122726981727985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082P01LogY ^ 2) * q11EdgeS001G033082P01LogH3)) = q11EdgeS001G033082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P01LogY ^ 2) 2 3 q11EdgeS001G033082P01LogH3 q11EdgeS001G033082P01LogH2 q11EdgeS001G033082P01LogH3_exact hBridge32
theorem q11EdgeS001G033082P01LogH1_exact : hsum (q11EdgeS001G033082P01LogY ^ 2) 1 5 = q11EdgeS001G033082P01LogH1 := by
  have hBridge1 : q11EdgeS001G033082P01LogY = N3.frac (3788926453) (278666833397) := rfl
  have hInt2 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3788926453 : Int) * (3788926453 : Int) * (77655204035511354559609 : Int) = (14355963666243161209 : Int) * 278666833397 * 278666833397 := rfl
  have hBridge6 : (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogY) = N3.frac (14355963666243161209) (77655204035511354559609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P01LogY ^ 2) = (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogY) := pow_two q11EdgeS001G033082P01LogY
  have hBridge8 : (q11EdgeS001G033082P01LogY ^ 2) = N3.frac (14355963666243161209) (77655204035511354559609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P01LogH1 = N3.frac (42006105687770680514352785072423678085474984434996781737121695918690122532215095722162002117123) (126004338714046081890733816727544003208441975718506288746351062403133498341620450130559505957865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P01LogH2 = N3.frac (324565446364021354987037377257774804286250450816108380848410939065478752) (1622612937265928740107035529626320346834014890567093272393122726981727985) := rfl
  have hInt19 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1622612937265928740107035529626320346834014890567093272393122726981727985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126004338714046081890733816727544003208441975718506288746351062403133498341620450130559505957865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14355963666243161209 : Int) * (324565446364021354987037377257774804286250450816108380848410939065478752 : Int) * (126004338714046081890733816727544003208441975718506288746351062403133498341620450130559505957865 : Int) = (4659449755319884108179496575677015994325862161352155004675117645623085008279011975500131168 : Int) * 77655204035511354559609 * 1622612937265928740107035529626320346834014890567093272393122726981727985 := rfl
  have hBridge23 : ((q11EdgeS001G033082P01LogY ^ 2) * q11EdgeS001G033082P01LogH2) = N3.frac (4659449755319884108179496575677015994325862161352155004675117645623085008279011975500131168) (126004338714046081890733816727544003208441975718506288746351062403133498341620450130559505957865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126004338714046081890733816727544003208441975718506288746351062403133498341620450130559505957865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126004338714046081890733816727544003208441975718506288746351062403133498341620450130559505957865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 126004338714046081890733816727544003208441975718506288746351062403133498341620450130559505957865 + (4659449755319884108179496575677015994325862161352155004675117645623085008279011975500131168 : Int) * 3) * (126004338714046081890733816727544003208441975718506288746351062403133498341620450130559505957865 : Int) = (42006105687770680514352785072423678085474984434996781737121695918690122532215095722162002117123 : Int) * 3 * 126004338714046081890733816727544003208441975718506288746351062403133498341620450130559505957865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082P01LogY ^ 2) * q11EdgeS001G033082P01LogH2)) = N3.frac (42006105687770680514352785072423678085474984434996781737121695918690122532215095722162002117123) (126004338714046081890733816727544003208441975718506288746351062403133498341620450130559505957865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126004338714046081890733816727544003208441975718506288746351062403133498341620450130559505957865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126004338714046081890733816727544003208441975718506288746351062403133498341620450130559505957865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42006105687770680514352785072423678085474984434996781737121695918690122532215095722162002117123 : Int) * 126004338714046081890733816727544003208441975718506288746351062403133498341620450130559505957865 = (42006105687770680514352785072423678085474984434996781737121695918690122532215095722162002117123 : Int) * 126004338714046081890733816727544003208441975718506288746351062403133498341620450130559505957865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082P01LogY ^ 2) * q11EdgeS001G033082P01LogH2)) = q11EdgeS001G033082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P01LogY ^ 2) 1 4 q11EdgeS001G033082P01LogH2 q11EdgeS001G033082P01LogH1 q11EdgeS001G033082P01LogH2_exact hBridge32
theorem q11EdgeS001G033082P01LogH0_exact : hsum (q11EdgeS001G033082P01LogY ^ 2) 0 6 = q11EdgeS001G033082P01LogH0 := by
  have hBridge1 : q11EdgeS001G033082P01LogY = N3.frac (3788926453) (278666833397) := rfl
  have hInt2 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3788926453 : Int) * (3788926453 : Int) * (77655204035511354559609 : Int) = (14355963666243161209 : Int) * 278666833397 * 278666833397 := rfl
  have hBridge6 : (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogY) = N3.frac (14355963666243161209) (77655204035511354559609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P01LogY ^ 2) = (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogY) := pow_two q11EdgeS001G033082P01LogY
  have hBridge8 : (q11EdgeS001G033082P01LogY ^ 2) = N3.frac (14355963666243161209) (77655204035511354559609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P01LogH0 = N3.frac (9785495670325944908834645980308687958769037127192967527793082288716923900803879081567831042276228375212109246973156492) (9784892632198930902749197417439493714502813240179943307553082767287536577282733794683255680978745290707127668784874785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P01LogH1 = N3.frac (42006105687770680514352785072423678085474984434996781737121695918690122532215095722162002117123) (126004338714046081890733816727544003208441975718506288746351062403133498341620450130559505957865) := rfl
  have hInt19 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126004338714046081890733816727544003208441975718506288746351062403133498341620450130559505957865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9784892632198930902749197417439493714502813240179943307553082767287536577282733794683255680978745290707127668784874785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14355963666243161209 : Int) * (42006105687770680514352785072423678085474984434996781737121695918690122532215095722162002117123 : Int) * (9784892632198930902749197417439493714502813240179943307553082767287536577282733794683255680978745290707127668784874785 : Int) = (603038127014006085448562869194244266223887013024220239999521429387323521145286884575361297483084504981578188281707 : Int) * 77655204035511354559609 * 126004338714046081890733816727544003208441975718506288746351062403133498341620450130559505957865 := rfl
  have hBridge23 : ((q11EdgeS001G033082P01LogY ^ 2) * q11EdgeS001G033082P01LogH1) = N3.frac (603038127014006085448562869194244266223887013024220239999521429387323521145286884575361297483084504981578188281707) (9784892632198930902749197417439493714502813240179943307553082767287536577282733794683255680978745290707127668784874785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9784892632198930902749197417439493714502813240179943307553082767287536577282733794683255680978745290707127668784874785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9784892632198930902749197417439493714502813240179943307553082767287536577282733794683255680978745290707127668784874785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9784892632198930902749197417439493714502813240179943307553082767287536577282733794683255680978745290707127668784874785 + (603038127014006085448562869194244266223887013024220239999521429387323521145286884575361297483084504981578188281707 : Int) * 1) * (9784892632198930902749197417439493714502813240179943307553082767287536577282733794683255680978745290707127668784874785 : Int) = (9785495670325944908834645980308687958769037127192967527793082288716923900803879081567831042276228375212109246973156492 : Int) * 1 * 9784892632198930902749197417439493714502813240179943307553082767287536577282733794683255680978745290707127668784874785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082P01LogY ^ 2) * q11EdgeS001G033082P01LogH1)) = N3.frac (9785495670325944908834645980308687958769037127192967527793082288716923900803879081567831042276228375212109246973156492) (9784892632198930902749197417439493714502813240179943307553082767287536577282733794683255680978745290707127668784874785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9784892632198930902749197417439493714502813240179943307553082767287536577282733794683255680978745290707127668784874785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9784892632198930902749197417439493714502813240179943307553082767287536577282733794683255680978745290707127668784874785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9785495670325944908834645980308687958769037127192967527793082288716923900803879081567831042276228375212109246973156492 : Int) * 9784892632198930902749197417439493714502813240179943307553082767287536577282733794683255680978745290707127668784874785 = (9785495670325944908834645980308687958769037127192967527793082288716923900803879081567831042276228375212109246973156492 : Int) * 9784892632198930902749197417439493714502813240179943307553082767287536577282733794683255680978745290707127668784874785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082P01LogY ^ 2) * q11EdgeS001G033082P01LogH1)) = q11EdgeS001G033082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P01LogY ^ 2) 0 5 q11EdgeS001G033082P01LogH1 q11EdgeS001G033082P01LogH0 q11EdgeS001G033082P01LogH1_exact hBridge32
theorem q11EdgeS001G033082P01LogP0_exact : (q11EdgeS001G033082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G033082P01LogP0 := by
  have hBridge1 : q11EdgeS001G033082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G033082P01LogP1_exact : (q11EdgeS001G033082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G033082P01LogP1 := by
  have hBridge1 : q11EdgeS001G033082P01LogP1 = N3.frac (14355963666243161209) (77655204035511354559609) := rfl
  have hBridge2 : q11EdgeS001G033082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082P01LogY = N3.frac (3788926453) (278666833397) := rfl
  have hInt4 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3788926453 : Int) * (3788926453 : Int) * (77655204035511354559609 : Int) = (14355963666243161209 : Int) * 278666833397 * 278666833397 := rfl
  have hBridge8 : (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogY) = N3.frac (14355963666243161209) (77655204035511354559609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P01LogY ^ 2) = (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogY) := pow_two q11EdgeS001G033082P01LogY
  have hBridge10 : (q11EdgeS001G033082P01LogY ^ 2) = N3.frac (14355963666243161209) (77655204035511354559609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (14355963666243161209 : Int) * (77655204035511354559609 : Int) = (14355963666243161209 : Int) * 1 * 77655204035511354559609 := rfl
  have hBridge15 : (q11EdgeS001G033082P01LogP0 * (q11EdgeS001G033082P01LogY ^ 2)) = N3.frac (14355963666243161209) (77655204035511354559609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14355963666243161209 : Int) * 77655204035511354559609 = (14355963666243161209 : Int) * 77655204035511354559609 := rfl
  have hBridge19 : (q11EdgeS001G033082P01LogP0 * (q11EdgeS001G033082P01LogY ^ 2)) = q11EdgeS001G033082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P01LogY ^ 2) 0 q11EdgeS001G033082P01LogP0 q11EdgeS001G033082P01LogP1 q11EdgeS001G033082P01LogP0_exact hBridge19
theorem q11EdgeS001G033082P01LogP2_exact : (q11EdgeS001G033082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G033082P01LogP2 := by
  have hBridge1 : q11EdgeS001G033082P01LogP2 = N3.frac (206093692786493786518828391761562341681) (6030330713796898966546590413130262914334232881) := rfl
  have hBridge2 : q11EdgeS001G033082P01LogP1 = N3.frac (14355963666243161209) (77655204035511354559609) := rfl
  have hBridge3 : q11EdgeS001G033082P01LogY = N3.frac (3788926453) (278666833397) := rfl
  have hInt4 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3788926453 : Int) * (3788926453 : Int) * (77655204035511354559609 : Int) = (14355963666243161209 : Int) * 278666833397 * 278666833397 := rfl
  have hBridge8 : (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogY) = N3.frac (14355963666243161209) (77655204035511354559609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P01LogY ^ 2) = (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogY) := pow_two q11EdgeS001G033082P01LogY
  have hBridge10 : (q11EdgeS001G033082P01LogY ^ 2) = N3.frac (14355963666243161209) (77655204035511354559609) := hBridge9.trans hBridge8
  have hInt11 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6030330713796898966546590413130262914334232881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14355963666243161209 : Int) * (14355963666243161209 : Int) * (6030330713796898966546590413130262914334232881 : Int) = (206093692786493786518828391761562341681 : Int) * 77655204035511354559609 * 77655204035511354559609 := rfl
  have hBridge15 : (q11EdgeS001G033082P01LogP1 * (q11EdgeS001G033082P01LogY ^ 2)) = N3.frac (206093692786493786518828391761562341681) (6030330713796898966546590413130262914334232881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6030330713796898966546590413130262914334232881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6030330713796898966546590413130262914334232881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (206093692786493786518828391761562341681 : Int) * 6030330713796898966546590413130262914334232881 = (206093692786493786518828391761562341681 : Int) * 6030330713796898966546590413130262914334232881 := rfl
  have hBridge19 : (q11EdgeS001G033082P01LogP1 * (q11EdgeS001G033082P01LogY ^ 2)) = q11EdgeS001G033082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P01LogY ^ 2) 1 q11EdgeS001G033082P01LogP1 q11EdgeS001G033082P01LogP2 q11EdgeS001G033082P01LogP1_exact hBridge19
theorem q11EdgeS001G033082P01LogP3_exact : (q11EdgeS001G033082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G033082P01LogP3 := by
  have hBridge1 : q11EdgeS001G033082P01LogP3 = N3.frac (2958673565484785086304299425019108925570580501278023052329) (468286561981509015903906357756513808610105307522970641383296602303529) := rfl
  have hBridge2 : q11EdgeS001G033082P01LogP2 = N3.frac (206093692786493786518828391761562341681) (6030330713796898966546590413130262914334232881) := rfl
  have hBridge3 : q11EdgeS001G033082P01LogY = N3.frac (3788926453) (278666833397) := rfl
  have hInt4 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3788926453 : Int) * (3788926453 : Int) * (77655204035511354559609 : Int) = (14355963666243161209 : Int) * 278666833397 * 278666833397 := rfl
  have hBridge8 : (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogY) = N3.frac (14355963666243161209) (77655204035511354559609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P01LogY ^ 2) = (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogY) := pow_two q11EdgeS001G033082P01LogY
  have hBridge10 : (q11EdgeS001G033082P01LogY ^ 2) = N3.frac (14355963666243161209) (77655204035511354559609) := hBridge9.trans hBridge8
  have hInt11 : (6030330713796898966546590413130262914334232881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (468286561981509015903906357756513808610105307522970641383296602303529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (206093692786493786518828391761562341681 : Int) * (14355963666243161209 : Int) * (468286561981509015903906357756513808610105307522970641383296602303529 : Int) = (2958673565484785086304299425019108925570580501278023052329 : Int) * 6030330713796898966546590413130262914334232881 * 77655204035511354559609 := rfl
  have hBridge15 : (q11EdgeS001G033082P01LogP2 * (q11EdgeS001G033082P01LogY ^ 2)) = N3.frac (2958673565484785086304299425019108925570580501278023052329) (468286561981509015903906357756513808610105307522970641383296602303529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (468286561981509015903906357756513808610105307522970641383296602303529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (468286561981509015903906357756513808610105307522970641383296602303529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2958673565484785086304299425019108925570580501278023052329 : Int) * 468286561981509015903906357756513808610105307522970641383296602303529 = (2958673565484785086304299425019108925570580501278023052329 : Int) * 468286561981509015903906357756513808610105307522970641383296602303529 := rfl
  have hBridge19 : (q11EdgeS001G033082P01LogP2 * (q11EdgeS001G033082P01LogY ^ 2)) = q11EdgeS001G033082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P01LogY ^ 2) 2 q11EdgeS001G033082P01LogP2 q11EdgeS001G033082P01LogP3 q11EdgeS001G033082P01LogP2_exact hBridge19
theorem q11EdgeS001G033082P01LogP4_exact : (q11EdgeS001G033082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G033082P01LogP4 := by
  have hBridge1 : q11EdgeS001G033082P01LogP4 = N3.frac (42474610206373681016022817777849941881273203369319798873068130808648189905761) (36364888517762216995882775390344589670546024738385653317850234459778787400179062086741560161) := rfl
  have hBridge2 : q11EdgeS001G033082P01LogP3 = N3.frac (2958673565484785086304299425019108925570580501278023052329) (468286561981509015903906357756513808610105307522970641383296602303529) := rfl
  have hBridge3 : q11EdgeS001G033082P01LogY = N3.frac (3788926453) (278666833397) := rfl
  have hInt4 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3788926453 : Int) * (3788926453 : Int) * (77655204035511354559609 : Int) = (14355963666243161209 : Int) * 278666833397 * 278666833397 := rfl
  have hBridge8 : (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogY) = N3.frac (14355963666243161209) (77655204035511354559609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P01LogY ^ 2) = (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogY) := pow_two q11EdgeS001G033082P01LogY
  have hBridge10 : (q11EdgeS001G033082P01LogY ^ 2) = N3.frac (14355963666243161209) (77655204035511354559609) := hBridge9.trans hBridge8
  have hInt11 : (468286561981509015903906357756513808610105307522970641383296602303529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36364888517762216995882775390344589670546024738385653317850234459778787400179062086741560161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2958673565484785086304299425019108925570580501278023052329 : Int) * (14355963666243161209 : Int) * (36364888517762216995882775390344589670546024738385653317850234459778787400179062086741560161 : Int) = (42474610206373681016022817777849941881273203369319798873068130808648189905761 : Int) * 468286561981509015903906357756513808610105307522970641383296602303529 * 77655204035511354559609 := rfl
  have hBridge15 : (q11EdgeS001G033082P01LogP3 * (q11EdgeS001G033082P01LogY ^ 2)) = N3.frac (42474610206373681016022817777849941881273203369319798873068130808648189905761) (36364888517762216995882775390344589670546024738385653317850234459778787400179062086741560161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36364888517762216995882775390344589670546024738385653317850234459778787400179062086741560161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (36364888517762216995882775390344589670546024738385653317850234459778787400179062086741560161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42474610206373681016022817777849941881273203369319798873068130808648189905761 : Int) * 36364888517762216995882775390344589670546024738385653317850234459778787400179062086741560161 = (42474610206373681016022817777849941881273203369319798873068130808648189905761 : Int) * 36364888517762216995882775390344589670546024738385653317850234459778787400179062086741560161 := rfl
  have hBridge19 : (q11EdgeS001G033082P01LogP3 * (q11EdgeS001G033082P01LogY ^ 2)) = q11EdgeS001G033082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P01LogY ^ 2) 3 q11EdgeS001G033082P01LogP3 q11EdgeS001G033082P01LogP4 q11EdgeS001G033082P01LogP3_exact hBridge19
theorem q11EdgeS001G033082P01LogP5_exact : (q11EdgeS001G033082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G033082P01LogP5 := by
  have hBridge1 : q11EdgeS001G033082P01LogP5 = N3.frac (609763960860541503854283099627389081990218478677813938346780507633100697090573921592972440825049) (2823922837575449033982452357125395011400523301639233277793097479736662792866589839735427324957790848688925734137049) := rfl
  have hBridge2 : q11EdgeS001G033082P01LogP4 = N3.frac (42474610206373681016022817777849941881273203369319798873068130808648189905761) (36364888517762216995882775390344589670546024738385653317850234459778787400179062086741560161) := rfl
  have hBridge3 : q11EdgeS001G033082P01LogY = N3.frac (3788926453) (278666833397) := rfl
  have hInt4 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3788926453 : Int) * (3788926453 : Int) * (77655204035511354559609 : Int) = (14355963666243161209 : Int) * 278666833397 * 278666833397 := rfl
  have hBridge8 : (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogY) = N3.frac (14355963666243161209) (77655204035511354559609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P01LogY ^ 2) = (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogY) := pow_two q11EdgeS001G033082P01LogY
  have hBridge10 : (q11EdgeS001G033082P01LogY ^ 2) = N3.frac (14355963666243161209) (77655204035511354559609) := hBridge9.trans hBridge8
  have hInt11 : (36364888517762216995882775390344589670546024738385653317850234459778787400179062086741560161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2823922837575449033982452357125395011400523301639233277793097479736662792866589839735427324957790848688925734137049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42474610206373681016022817777849941881273203369319798873068130808648189905761 : Int) * (14355963666243161209 : Int) * (2823922837575449033982452357125395011400523301639233277793097479736662792866589839735427324957790848688925734137049 : Int) = (609763960860541503854283099627389081990218478677813938346780507633100697090573921592972440825049 : Int) * 36364888517762216995882775390344589670546024738385653317850234459778787400179062086741560161 * 77655204035511354559609 := rfl
  have hBridge15 : (q11EdgeS001G033082P01LogP4 * (q11EdgeS001G033082P01LogY ^ 2)) = N3.frac (609763960860541503854283099627389081990218478677813938346780507633100697090573921592972440825049) (2823922837575449033982452357125395011400523301639233277793097479736662792866589839735427324957790848688925734137049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2823922837575449033982452357125395011400523301639233277793097479736662792866589839735427324957790848688925734137049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2823922837575449033982452357125395011400523301639233277793097479736662792866589839735427324957790848688925734137049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (609763960860541503854283099627389081990218478677813938346780507633100697090573921592972440825049 : Int) * 2823922837575449033982452357125395011400523301639233277793097479736662792866589839735427324957790848688925734137049 = (609763960860541503854283099627389081990218478677813938346780507633100697090573921592972440825049 : Int) * 2823922837575449033982452357125395011400523301639233277793097479736662792866589839735427324957790848688925734137049 := rfl
  have hBridge19 : (q11EdgeS001G033082P01LogP4 * (q11EdgeS001G033082P01LogY ^ 2)) = q11EdgeS001G033082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P01LogY ^ 2) 4 q11EdgeS001G033082P01LogP4 q11EdgeS001G033082P01LogP5 q11EdgeS001G033082P01LogP4_exact hBridge19
theorem q11EdgeS001G033082P01LogP6_exact : (q11EdgeS001G033082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G033082P01LogP6 := by
  have hBridge1 : q11EdgeS001G033082P01LogP6 = N3.frac (8753749267098450864344565089200541437830334825990634270664183034383283875845249623399131938702156891284333872324241) (219292304132461685259629177780321757090790468453811390275206692104157134171218725543050190371699039446623556203319560721607672709045853841) := rfl
  have hBridge2 : q11EdgeS001G033082P01LogP5 = N3.frac (609763960860541503854283099627389081990218478677813938346780507633100697090573921592972440825049) (2823922837575449033982452357125395011400523301639233277793097479736662792866589839735427324957790848688925734137049) := rfl
  have hBridge3 : q11EdgeS001G033082P01LogY = N3.frac (3788926453) (278666833397) := rfl
  have hInt4 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3788926453 : Int) * (3788926453 : Int) * (77655204035511354559609 : Int) = (14355963666243161209 : Int) * 278666833397 * 278666833397 := rfl
  have hBridge8 : (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogY) = N3.frac (14355963666243161209) (77655204035511354559609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P01LogY ^ 2) = (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogY) := pow_two q11EdgeS001G033082P01LogY
  have hBridge10 : (q11EdgeS001G033082P01LogY ^ 2) = N3.frac (14355963666243161209) (77655204035511354559609) := hBridge9.trans hBridge8
  have hInt11 : (2823922837575449033982452357125395011400523301639233277793097479736662792866589839735427324957790848688925734137049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (219292304132461685259629177780321757090790468453811390275206692104157134171218725543050190371699039446623556203319560721607672709045853841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (609763960860541503854283099627389081990218478677813938346780507633100697090573921592972440825049 : Int) * (14355963666243161209 : Int) * (219292304132461685259629177780321757090790468453811390275206692104157134171218725543050190371699039446623556203319560721607672709045853841 : Int) = (8753749267098450864344565089200541437830334825990634270664183034383283875845249623399131938702156891284333872324241 : Int) * 2823922837575449033982452357125395011400523301639233277793097479736662792866589839735427324957790848688925734137049 * 77655204035511354559609 := rfl
  have hBridge15 : (q11EdgeS001G033082P01LogP5 * (q11EdgeS001G033082P01LogY ^ 2)) = N3.frac (8753749267098450864344565089200541437830334825990634270664183034383283875845249623399131938702156891284333872324241) (219292304132461685259629177780321757090790468453811390275206692104157134171218725543050190371699039446623556203319560721607672709045853841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (219292304132461685259629177780321757090790468453811390275206692104157134171218725543050190371699039446623556203319560721607672709045853841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (219292304132461685259629177780321757090790468453811390275206692104157134171218725543050190371699039446623556203319560721607672709045853841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8753749267098450864344565089200541437830334825990634270664183034383283875845249623399131938702156891284333872324241 : Int) * 219292304132461685259629177780321757090790468453811390275206692104157134171218725543050190371699039446623556203319560721607672709045853841 = (8753749267098450864344565089200541437830334825990634270664183034383283875845249623399131938702156891284333872324241 : Int) * 219292304132461685259629177780321757090790468453811390275206692104157134171218725543050190371699039446623556203319560721607672709045853841 := rfl
  have hBridge19 : (q11EdgeS001G033082P01LogP5 * (q11EdgeS001G033082P01LogY ^ 2)) = q11EdgeS001G033082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P01LogY ^ 2) 5 q11EdgeS001G033082P01LogP5 q11EdgeS001G033082P01LogP6 q11EdgeS001G033082P01LogP5_exact hBridge19
def q11EdgeS001G033082P01LogPositive : QI := ⟨((1554147891191 : Rat) / 1099511627776), ((1554147891193 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G033082P01LogPositive_exact : logPos q11EdgeS001G033082P01LogArgument q11EdgeS001G033082P01LogK = q11EdgeS001G033082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G033082P01LogArgument q11EdgeS001G033082P01LogK q11EdgeS001G033082P01LogDown q11EdgeS001G033082P01LogUp q11EdgeS001G033082P01LogY q11EdgeS001G033082P01LogH0 q11EdgeS001G033082P01LogP6 q11EdgeS001G033082P01LogPositive
    q11EdgeS001G033082P01LogDown_exact q11EdgeS001G033082P01LogUp_exact q11EdgeS001G033082P01LogY_exact q11EdgeS001G033082P01LogH0_exact q11EdgeS001G033082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P01LogDown = N3.frac (141227879925) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G033082P01LogUp = N3.frac (1129823039401) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G033082P01LogY = N3.frac (3788926453) (278666833397) := rfl
  have hBridge7 : q11EdgeS001G033082P01LogH0 = N3.frac (9785495670325944908834645980308687958769037127192967527793082288716923900803879081567831042276228375212109246973156492) (9784892632198930902749197417439493714502813240179943307553082767287536577282733794683255680978745290707127668784874785) := rfl
  have hBridge8 : q11EdgeS001G033082P01LogP6 = N3.frac (8753749267098450864344565089200541437830334825990634270664183034383283875845249623399131938702156891284333872324241) (219292304132461685259629177780321757090790468453811390275206692104157134171218725543050190371699039446623556203319560721607672709045853841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (141227879925 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141227879924 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G033082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (278666833397 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278666833396 rfl
  have hInt15 : (0 : Int) * 278666833397 ≤ (3788926453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3788926453 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G033082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9784892632198930902749197417439493714502813240179943307553082767287536577282733794683255680978745290707127668784874785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2726725044944512275637925406001074057267384139889030007986800047245467676976191193327700415236857795823581478397683699145101194645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3788926453 : Int) * (9785495670325944908834645980308687958769037127192967527793082288716923900803879081567831042276228375212109246973156492 : Int) * (2726725044944512275637925406001074057267384139889030007986800047245467676976191193327700415236857795823581478397683699145101194645 : Int) = (37076523401014939797304263557681704912702578088560560301625222194125336396543765417165699749914963023910370211782502813447482876 : Int) * 278666833397 * 9784892632198930902749197417439493714502813240179943307553082767287536577282733794683255680978745290707127668784874785 := rfl
  have hBridge21 : (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogH0) = N3.frac (37076523401014939797304263557681704912702578088560560301625222194125336396543765417165699749914963023910370211782502813447482876) (2726725044944512275637925406001074057267384139889030007986800047245467676976191193327700415236857795823581478397683699145101194645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2726725044944512275637925406001074057267384139889030007986800047245467676976191193327700415236857795823581478397683699145101194645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2726725044944512275637925406001074057267384139889030007986800047245467676976191193327700415236857795823581478397683699145101194645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (37076523401014939797304263557681704912702578088560560301625222194125336396543765417165699749914963023910370211782502813447482876 : Int) * (2726725044944512275637925406001074057267384139889030007986800047245467676976191193327700415236857795823581478397683699145101194645 : Int) = (74153046802029879594608527115363409825405156177121120603250444388250672793087530834331399499829926047820740423565005626894965752 : Int) * 1 * 2726725044944512275637925406001074057267384139889030007986800047245467676976191193327700415236857795823581478397683699145101194645 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogH0)) = N3.frac (74153046802029879594608527115363409825405156177121120603250444388250672793087530834331399499829926047820740423565005626894965752) (2726725044944512275637925406001074057267384139889030007986800047245467676976191193327700415236857795823581478397683699145101194645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (219292304132461685259629177780321757090790468453811390275206692104157134171218725543050190371699039446623556203319560721607672709045853841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (61109491980924955065730934774509017348273610875653842883481969248328631479199984263351835751519389729297177610686117885959470428808584607143559527877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3788926453 : Int) * (8753749267098450864344565089200541437830334825990634270664183034383283875845249623399131938702156891284333872324241 : Int) * (61109491980924955065730934774509017348273610875653842883481969248328631479199984263351835751519389729297177610686117885959470428808584607143559527877 : Int) = (33167312161038683035235837173252236075718010548043066118367884978608632818198434032485258779785776733543457753333241318047173 : Int) * 278666833397 * 219292304132461685259629177780321757090790468453811390275206692104157134171218725543050190371699039446623556203319560721607672709045853841 := rfl
  have hBridge31 : (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogP6) = N3.frac (33167312161038683035235837173252236075718010548043066118367884978608632818198434032485258779785776733543457753333241318047173) (61109491980924955065730934774509017348273610875653842883481969248328631479199984263351835751519389729297177610686117885959470428808584607143559527877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (278666833397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3788926453 : Int) * (3788926453 : Int) * (77655204035511354559609 : Int) = (14355963666243161209 : Int) * 278666833397 * 278666833397 := rfl
  have hBridge36 : (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogY) = N3.frac (14355963666243161209) (77655204035511354559609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G033082P01LogY ^ 2) = (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogY) := pow_two q11EdgeS001G033082P01LogY
  have hBridge38 : (q11EdgeS001G033082P01LogY ^ 2) = N3.frac (14355963666243161209) (77655204035511354559609) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 77655204035511354559609 - (14355963666243161209 : Int) * 1) * (77655204035511354559609 : Int) = (77640848071845111398400 : Int) * 1 * 77655204035511354559609 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G033082P01LogY ^ 2)) = N3.frac (77640848071845111398400) (77655204035511354559609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (61109491980924955065730934774509017348273610875653842883481969248328631479199984263351835751519389729297177610686117885959470428808584607143559527877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (77655204035511354559609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (61098194790254519663429726023847248466105910787058698511640594058444521127884146719179083774345577850605399550480385923966256940738368004303303475200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (77640848071845111398400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (33167312161038683035235837173252236075718010548043066118367884978608632818198434032485258779785776733543457753333241318047173 : Int) * 77655204035511354559609 * (61098194790254519663429726023847248466105910787058698511640594058444521127884146719179083774345577850605399550480385923966256940738368004303303475200 : Int) = (33167312161038683035235837173252236075718010548043066118367884978608632818198434032485258779785776733543457753333241318047173 : Int) * 61109491980924955065730934774509017348273610875653842883481969248328631479199984263351835751519389729297177610686117885959470428808584607143559527877 * (77640848071845111398400 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogP6) / ((1 : Rat) - (q11EdgeS001G033082P01LogY ^ 2))) = N3.frac (33167312161038683035235837173252236075718010548043066118367884978608632818198434032485258779785776733543457753333241318047173) (61098194790254519663429726023847248466105910787058698511640594058444521127884146719179083774345577850605399550480385923966256940738368004303303475200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (61098194790254519663429726023847248466105910787058698511640594058444521127884146719179083774345577850605399550480385923966256940738368004303303475200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (30549097395127259831714863011923624233052955393529349255820297029222260563942073359589541887172788925302699775240192961983128470369184002151651737600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (33167312161038683035235837173252236075718010548043066118367884978608632818198434032485258779785776733543457753333241318047173 : Int) * (30549097395127259831714863011923624233052955393529349255820297029222260563942073359589541887172788925302699775240192961983128470369184002151651737600 : Int) = (33167312161038683035235837173252236075718010548043066118367884978608632818198434032485258779785776733543457753333241318047173 : Int) * 1 * 61098194790254519663429726023847248466105910787058698511640594058444521127884146719179083774345577850605399550480385923966256940738368004303303475200 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogP6) / ((1 : Rat) - (q11EdgeS001G033082P01LogY ^ 2)))) = N3.frac (33167312161038683035235837173252236075718010548043066118367884978608632818198434032485258779785776733543457753333241318047173) (30549097395127259831714863011923624233052955393529349255820297029222260563942073359589541887172788925302699775240192961983128470369184002151651737600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G033082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G033082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G033082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G033082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1129823039401 : Int) * 137438953472 - (141227879925 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS001G033082P01LogUp - q11EdgeS001G033082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1129823039400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (141227879925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1129823039400 : Int) = (1 : Int) * 1099511627776 * (141227879925 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G033082P01LogUp - q11EdgeS001G033082P01LogDown) / q11EdgeS001G033082P01LogDown) = N3.frac (1) (1129823039400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2726725044944512275637925406001074057267384139889030007986800047245467676976191193327700415236857795823581478397683699145101194645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (30549097395127259831714863011923624233052955393529349255820297029222260563942073359589541887172788925302699775240192961983128470369184002151651737600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (641531045297672456466012123250396108894112063264116334372226237613667471842783540551380379630628567431356695280044052201645697877752864045184686489600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((74153046802029879594608527115363409825405156177121120603250444388250672793087530834331399499829926047820740423565005626894965752 : Int) * 30549097395127259831714863011923624233052955393529349255820297029222260563942073359589541887172788925302699775240192961983128470369184002151651737600 - (33167312161038683035235837173252236075718010548043066118367884978608632818198434032485258779785776733543457753333241318047173 : Int) * 2726725044944512275637925406001074057267384139889030007986800047245467676976191193327700415236857795823581478397683699145101194645) * (641531045297672456466012123250396108894112063264116334372226237613667471842783540551380379630628567431356695280044052201645697877752864045184686489600 : Int) = (17446380123699460245714175740953095853286015975206114861544388254598470060563084453587446480735380276456063013302537108633730671158177994503814426327 : Int) * 2726725044944512275637925406001074057267384139889030007986800047245467676976191193327700415236857795823581478397683699145101194645 * 30549097395127259831714863011923624233052955393529349255820297029222260563942073359589541887172788925302699775240192961983128470369184002151651737600 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogP6) / ((1 : Rat) - (q11EdgeS001G033082P01LogY ^ 2))))) = N3.frac (17446380123699460245714175740953095853286015975206114861544388254598470060563084453587446480735380276456063013302537108633730671158177994503814426327) (641531045297672456466012123250396108894112063264116334372226237613667471842783540551380379630628567431356695280044052201645697877752864045184686489600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G033082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (641531045297672456466012123250396108894112063264116334372226237613667471842783540551380379630628567431356695280044052201645697877752864045184686489600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (12236233621552895669288866486556932618982545151979757964558148147843694149833365260150535194981166218402036576844101947815813024096543579963392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((17446380123699460245714175740953095853286015975206114861544388254598470060563084453587446480735380276456063013302537108633730671158177994503814426327 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 641531045297672456466012123250396108894112063264116334372226237613667471842783540551380379630628567431356695280044052201645697877752864045184686489600) * (12236233621552895669288866486556932618982545151979757964558148147843694149833365260150535194981166218402036576844101947815813024096543579963392000000000000000000000 : Int) = (17295784963669050351934921396373011222346721351838428296917563663267624880506406896192712527514067716195984107005446901715821169056567070841228215448483004506271803 : Int) * 641531045297672456466012123250396108894112063264116334372226237613667471842783540551380379630628567431356695280044052201645697877752864045184686489600 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogP6) / ((1 : Rat) - (q11EdgeS001G033082P01LogY ^ 2))))) + ((q11EdgeS001G033082P01LogK : Rat) * L2.lo)) = N3.frac (17295784963669050351934921396373011222346721351838428296917563663267624880506406896192712527514067716195984107005446901715821169056567070841228215448483004506271803) (12236233621552895669288866486556932618982545151979757964558148147843694149833365260150535194981166218402036576844101947815813024096543579963392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2726725044944512275637925406001074057267384139889030007986800047245467676976191193327700415236857795823581478397683699145101194645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (30549097395127259831714863011923624233052955393529349255820297029222260563942073359589541887172788925302699775240192961983128470369184002151651737600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (641531045297672456466012123250396108894112063264116334372226237613667471842783540551380379630628567431356695280044052201645697877752864045184686489600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((74153046802029879594608527115363409825405156177121120603250444388250672793087530834331399499829926047820740423565005626894965752 : Int) * 30549097395127259831714863011923624233052955393529349255820297029222260563942073359589541887172788925302699775240192961983128470369184002151651737600 + (33167312161038683035235837173252236075718010548043066118367884978608632818198434032485258779785776733543457753333241318047173 : Int) * 2726725044944512275637925406001074057267384139889030007986800047245467676976191193327700415236857795823581478397683699145101194645) * (641531045297672456466012123250396108894112063264116334372226237613667471842783540551380379630628567431356695280044052201645697877752864045184686489600 : Int) = (17446380123699460245715568768063859477973495880367391455459568411041487869340055904756548043313744610685427394171288111256539496383817990639172407593 : Int) * 2726725044944512275637925406001074057267384139889030007986800047245467676976191193327700415236857795823581478397683699145101194645 * 30549097395127259831714863011923624233052955393529349255820297029222260563942073359589541887172788925302699775240192961983128470369184002151651737600 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogP6) / ((1 : Rat) - (q11EdgeS001G033082P01LogY ^ 2))))) = N3.frac (17446380123699460245715568768063859477973495880367391455459568411041487869340055904756548043313744610685427394171288111256539496383817990639172407593) (641531045297672456466012123250396108894112063264116334372226237613667471842783540551380379630628567431356695280044052201645697877752864045184686489600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (641531045297672456466012123250396108894112063264116334372226237613667471842783540551380379630628567431356695280044052201645697877752864045184686489600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1129823039400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (641531045297672456466012123250396108894112063264116334372226237613667471842783540551380379630628567431356695280044052201645697877752864045184686489600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((17446380123699460245715568768063859477973495880367391455459568411041487869340055904756548043313744610685427394171288111256539496383817990639172407593 : Int) * 1129823039400 + (1 : Int) * 641531045297672456466012123250396108894112063264116334372226237613667471842783540551380379630628567431356695280044052201645697877752864045184686489600) * (641531045297672456466012123250396108894112063264116334372226237613667471842783540551380379630628567431356695280044052201645697877752864045184686489600 : Int) = (17446380124267275755689911088477698370388629709062540352831324675451956960375718380239594508573656692834660088807163400241236804019236792559696302377 : Int) * 641531045297672456466012123250396108894112063264116334372226237613667471842783540551380379630628567431356695280044052201645697877752864045184686489600 * 1129823039400 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogP6) / ((1 : Rat) - (q11EdgeS001G033082P01LogY ^ 2))))) + ((q11EdgeS001G033082P01LogUp - q11EdgeS001G033082P01LogDown) / q11EdgeS001G033082P01LogDown)) = N3.frac (17446380124267275755689911088477698370388629709062540352831324675451956960375718380239594508573656692834660088807163400241236804019236792559696302377) (641531045297672456466012123250396108894112063264116334372226237613667471842783540551380379630628567431356695280044052201645697877752864045184686489600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G033082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (641531045297672456466012123250396108894112063264116334372226237613667471842783540551380379630628567431356695280044052201645697877752864045184686489600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (12236233621552895669288866486556932618982545151979757964558148147843694149833365260150535194981166218402036576844101947815813024096543579963392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((17446380124267275755689911088477698370388629709062540352831324675451956960375718380239594508573656692834660088807163400241236804019236792559696302377 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 641531045297672456466012123250396108894112063264116334372226237613667471842783540551380379630628567431356695280044052201645697877752864045184686489600) * (12236233621552895669288866486556932618982545151979757964558148147843694149833365260150535194981166218402036576844101947815813024096543579963392000000000000000000000 : Int) = (17295784963679880573325813376317620815357330749351955551195272871706149499962833257312545195275371493842646968538914832060788429864007769511790449789255742545104837 : Int) * 641531045297672456466012123250396108894112063264116334372226237613667471842783540551380379630628567431356695280044052201645697877752864045184686489600 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogP6) / ((1 : Rat) - (q11EdgeS001G033082P01LogY ^ 2))))) + ((q11EdgeS001G033082P01LogUp - q11EdgeS001G033082P01LogDown) / q11EdgeS001G033082P01LogDown)) + ((q11EdgeS001G033082P01LogK : Rat) * L2.hi)) = N3.frac (17295784963679880573325813376317620815357330749351955551195272871706149499962833257312545195275371493842646968538914832060788429864007769511790449789255742545104837) (12236233621552895669288866486556932618982545151979757964558148147843694149833365260150535194981166218402036576844101947815813024096543579963392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (12236233621552895669288866486556932618982545151979757964558148147843694149833365260150535194981166218402036576844101947815813024096543579963392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1554147891191 : Int) * 12236233621552895669288866486556932618982545151979757964558148147843694149833365260150535194981166218402036576844101947815813024096543579963392000000000000000000000 ≤ (17295784963669050351934921396373011222346721351838428296917563663267624880506406896192712527514067716195984107005446901715821169056567070841228215448483004506271803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10577002723142703047490291403955816229284067556657404616056014636248734516047827625814296082364000405875223639737081079109669491023783039581306154562053317620400128 rfl
  have hInt114 : (17295784963669050351934921396373011222346721351838428296917563663267624880506406896192712527514067716195984107005446901715821169056567070841228215448483004506271803 : Int) * 1099511627776 < ((1554147891191 : Int)+1) * 12236233621552895669288866486556932618982545151979757964558148147843694149833365260150535194981166218402036576844101947815813024096543579963392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1659230898410192621798575082601116389698477595322353348502133511594959633785537634336239112617165812526812937107020868706143533072760540382085845437946682379599871 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogP6) / ((1 : Rat) - (q11EdgeS001G033082P01LogY ^ 2))))) + ((q11EdgeS001G033082P01LogK : Rat) * L2.lo))) = N3.frac (1554147891191) 1099511627776 := root129_rdn_cert (1554147891191 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (12236233621552895669288866486556932618982545151979757964558148147843694149833365260150535194981166218402036576844101947815813024096543579963392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1554147891193 : Int)-1) * 12236233621552895669288866486556932618982545151979757964558148147843694149833365260150535194981166218402036576844101947815813024096543579963392000000000000000000000 < (17295784963679880573325813376317620815357330749351955551195272871706149499962833257312545195275371493842646968538914832060788429864007769511790449789255742545104837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10248723452263903027682664845318894708122520734901557574124546054791348984958077092635475271683079646422606658781717271110907154787840912752513641323796430441152511 rfl
  have hInt118 : (17295784963679880573325813376317620815357330749351955551195272871706149499962833257312545195275371493842646968538914832060788429864007769511790449789255742545104837 : Int) * 1099511627776 ≤ (1554147891193 : Int) * 12236233621552895669288866486556932618982545151979757964558148147843694149833365260150535194981166218402036576844101947815813024096543579963392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1987510169288992641606201641238037910860024417078200390433602093052345164875288167515059923298086571979429918062384676704905869308702667210878358676203569558847488 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogP6) / ((1 : Rat) - (q11EdgeS001G033082P01LogY ^ 2))))) + ((q11EdgeS001G033082P01LogUp - q11EdgeS001G033082P01LogDown) / q11EdgeS001G033082P01LogDown)) + ((q11EdgeS001G033082P01LogK : Rat) * L2.hi))) = N3.frac (1554147891193) 1099511627776 := root129_rup_cert (1554147891193 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G033082P01LogPositive.lo = N3.frac (1554147891191) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G033082P01LogPositive.hi = N3.frac (1554147891193) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1554147891191 : Int) * 1099511627776 = (1554147891191 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogP6) / ((1 : Rat) - (q11EdgeS001G033082P01LogY ^ 2))))) + ((q11EdgeS001G033082P01LogK : Rat) * L2.lo))) = q11EdgeS001G033082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1554147891193 : Int) * 1099511627776 = (1554147891193 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G033082P01LogY * q11EdgeS001G033082P01LogP6) / ((1 : Rat) - (q11EdgeS001G033082P01LogY ^ 2))))) + ((q11EdgeS001G033082P01LogUp - q11EdgeS001G033082P01LogDown) / q11EdgeS001G033082P01LogDown)) + ((q11EdgeS001G033082P01LogK : Rat) * L2.hi))) = q11EdgeS001G033082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G033082P01LogValue : QI := ⟨((1554147891191 : Rat) / 1099511627776), ((1554147891193 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G033082P01LogValue_exact : logI q11EdgeS001G033082P01LogArgument = q11EdgeS001G033082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G033082P01LogArgument q11EdgeS001G033082P01LogK q11EdgeS001G033082P01LogPositive q11EdgeS001G033082P01LogValue q11EdgeS001G033082P01LogK_exact q11EdgeS001G033082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P01LogArgument = N3.frac (25853089631619437910589057146875965684348529) (6289872766044980184733568102428051506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6289872766044980184733568102428051506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6289872766044980184733568102428051506249999 rfl
  have hInt7 : (0 : Int) * 6289872766044980184733568102428051506250000 < (25853089631619437910589057146875965684348529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25853089631619437910589057146875965684348528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G033082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082P01LogPositive.lo = N3.frac (1554147891191) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G033082P01LogPositive.hi = N3.frac (1554147891193) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G033082P01LogValue.lo = N3.frac (1554147891191) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G033082P01LogValue.hi = N3.frac (1554147891193) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1554147891191 : Int) * 1099511627776 = (1554147891191 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G033082P01LogPositive.lo = q11EdgeS001G033082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1554147891193 : Int) * 1099511627776 = (1554147891193 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G033082P01LogPositive.hi = q11EdgeS001G033082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G033082P01AtanMagnitude : Rat := ((5074318423292776330727 : Rat) / 323082297025000000000)
def q11EdgeS001G033082P01AtanReduced : Rat := ((323082297025000000000 : Rat) / 5074318423292776330727)
def q11EdgeS001G033082P01AtanRatio : Rat := ((323082297025000000000 : Rat) / 5074318423292776330727)
def q11EdgeS001G033082P01AtanDown : Rat := ((70006001333 : Rat) / 1099511627776)
def q11EdgeS001G033082P01AtanUp : Rat := ((35003000667 : Rat) / 549755813888)
def q11EdgeS001G033082P01AtanIndex : Nat := 0
theorem q11EdgeS001G033082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G033082P01AtanArgument = q11EdgeS001G033082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G033082P01AtanArgument = N3.frac (5074318423292776330727) (323082297025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (323082297025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 323082297024999999999 rfl
  have hInt5 : (0 : Int) * 323082297025000000000 ≤ (5074318423292776330727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5074318423292776330727 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G033082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G033082P01AtanMagnitude = N3.frac (5074318423292776330727) (323082297025000000000) := rfl
  have hInt8 : (323082297025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (323082297025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5074318423292776330727 : Int) * 323082297025000000000 = (5074318423292776330727 : Int) * 323082297025000000000 := rfl
  have hBridge11 : q11EdgeS001G033082P01AtanArgument = q11EdgeS001G033082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G033082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G033082P01AtanMagnitude = q11EdgeS001G033082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G033082P01AtanMagnitude = N3.frac (5074318423292776330727) (323082297025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (323082297025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 323082297024999999999 rfl
  have hInt5 : (1 : Int) * 323082297025000000000 < (5074318423292776330727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4751236126267776330726 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G033082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (323082297025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5074318423292776330727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5074318423292776330727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 323082297025000000000 * (5074318423292776330727 : Int) = (323082297025000000000 : Int) * 1 * (5074318423292776330727 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G033082P01AtanMagnitude) = N3.frac (323082297025000000000) (5074318423292776330727) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G033082P01AtanReduced = N3.frac (323082297025000000000) (5074318423292776330727) := rfl
  have hInt14 : (5074318423292776330727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5074318423292776330727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (323082297025000000000 : Int) * 5074318423292776330727 = (323082297025000000000 : Int) * 5074318423292776330727 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G033082P01AtanMagnitude) = q11EdgeS001G033082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G033082P01AtanIndex_exact : atIdx q11EdgeS001G033082P01AtanReduced = q11EdgeS001G033082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G033082P01AtanReduced = N3.frac (323082297025000000000) (5074318423292776330727) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5074318423292776330727 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5074318423292776330726 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (323082297025000000000 : Int) * 8 < (1 : Int) * 5074318423292776330727 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2489660047092776330726 rfl
  have hBridge13 : q11EdgeS001G033082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G033082P01AtanIndex]
theorem q11EdgeS001G033082P01AtanRatio_exact : (q11EdgeS001G033082P01AtanReduced - (q11EdgeS001G033082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G033082P01AtanReduced * ((q11EdgeS001G033082P01AtanIndex : Rat) / 4)) = q11EdgeS001G033082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G033082P01AtanReduced = N3.frac (323082297025000000000) (5074318423292776330727) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G033082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G033082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G033082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G033082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5074318423292776330727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5074318423292776330727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((323082297025000000000 : Int) * 1 - (0 : Int) * 5074318423292776330727) * (5074318423292776330727 : Int) = (323082297025000000000 : Int) * 5074318423292776330727 * 1 := rfl
  have hBridge16 : (q11EdgeS001G033082P01AtanReduced - ((q11EdgeS001G033082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (323082297025000000000) (5074318423292776330727) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5074318423292776330727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (323082297025000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5074318423292776330727 * 1 := rfl
  have hBridge22 : (q11EdgeS001G033082P01AtanReduced * ((q11EdgeS001G033082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G033082P01AtanReduced * ((q11EdgeS001G033082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5074318423292776330727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5074318423292776330727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (323082297025000000000 : Int) * 1 * (5074318423292776330727 : Int) = (323082297025000000000 : Int) * 5074318423292776330727 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082P01AtanReduced - ((q11EdgeS001G033082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082P01AtanReduced * ((q11EdgeS001G033082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (323082297025000000000) (5074318423292776330727) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G033082P01AtanRatio = N3.frac (323082297025000000000) (5074318423292776330727) := rfl
  have hInt35 : (5074318423292776330727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5074318423292776330727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (323082297025000000000 : Int) * 5074318423292776330727 = (323082297025000000000 : Int) * 5074318423292776330727 := rfl
  have hBridge38 : ((q11EdgeS001G033082P01AtanReduced - ((q11EdgeS001G033082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082P01AtanReduced * ((q11EdgeS001G033082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G033082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G033082P01AtanDown_exact : rdn q11EdgeS001G033082P01AtanRatio = q11EdgeS001G033082P01AtanDown := by
  have hBridge1 : q11EdgeS001G033082P01AtanRatio = N3.frac (323082297025000000000) (5074318423292776330727) := rfl
  have hInt2 : 0 < (5074318423292776330727 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (70006001333 : Int) * 5074318423292776330727 ≤ (323082297025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2466314108254789140909 rfl
  have hInt4 : (323082297025000000000 : Int) * 1099511627776 < ((70006001333 : Int)+1) * 5074318423292776330727 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2608004315037987189817 rfl
  have hBridge5 : (rdn q11EdgeS001G033082P01AtanRatio) = N3.frac (70006001333) 1099511627776 := root129_rdn_cert (70006001333 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082P01AtanDown = N3.frac (70006001333) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70006001333 : Int) * 1099511627776 = (70006001333 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G033082P01AtanRatio) = q11EdgeS001G033082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G033082P01AtanUp_exact : rup q11EdgeS001G033082P01AtanRatio = q11EdgeS001G033082P01AtanUp := by
  have hBridge1 : q11EdgeS001G033082P01AtanRatio = N3.frac (323082297025000000000) (5074318423292776330727) := rfl
  have hInt2 : 0 < (5074318423292776330727 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((70006001334 : Int)-1) * 5074318423292776330727 < (323082297025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2466314108254789140908 rfl
  have hInt4 : (323082297025000000000 : Int) * 1099511627776 ≤ (70006001334 : Int) * 5074318423292776330727 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2608004315037987189818 rfl
  have hBridge5 : (rup q11EdgeS001G033082P01AtanRatio) = N3.frac (70006001334) 1099511627776 := root129_rup_cert (70006001334 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082P01AtanUp = N3.frac (35003000667) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70006001334 : Int) * 549755813888 = (35003000667 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G033082P01AtanRatio) = q11EdgeS001G033082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G033082P01AtanH0 : Rat := ((8935434459696533467763908715701743860677887484905299721401570635851364593464234463468312225310688838204834197913661585568893 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G033082P01AtanH1 : Rat := ((2461081636347938246331097024514881013054797808496794320450442185276746229982937459231529230726994523 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G033082P01AtanH2 : Rat := ((1220890677699880965087177496074734631441048043974061131912397809495509260813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G033082P01AtanH3 : Rat := ((144233969318770127203490037251929940446316406191119 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G033082P01AtanH4 : Rat := ((13254076453757196941775935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G033082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082P01AtanP1 : Rat := ((4900840222635997776889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G033082P01AtanP2 : Rat := ((24018234887806856256564879630923750222518321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G033082P01AtanP3 : Rat := ((117709531614883042502988494559806874162660621647699633223072883369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G033082P01AtanP4 : Rat := ((576875607125862428950092646479574894127241787727202605015602800143005107561903180659041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G033082P01AtanP5 : Rat := ((2827175178859988011910771944122635980091774364023363809091528041297479725140006082336703346596110217898703449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G033082P01AtanP6 : Rat := ((13855533832995150483840839543793792721392028067475143261049151108469436545184848077947954140522305363427362728467718448559476790161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G033082P01AtanH6_exact : hsum (-q11EdgeS001G033082P01AtanDown ^ 2) 6 0 = q11EdgeS001G033082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G033082P01AtanDown = N3.frac (70006001333) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70006001333 : Int) * (70006001333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4900840222635997776889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanDown) = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P01AtanDown ^ 2) = (q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanDown) := pow_two q11EdgeS001G033082P01AtanDown
  have hBridge8 : (q11EdgeS001G033082P01AtanDown ^ 2) = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P01AtanDown ^ 2)) = N3.frac (-4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G033082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G033082P01AtanH5_exact : hsum (-q11EdgeS001G033082P01AtanDown ^ 2) 5 1 = q11EdgeS001G033082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G033082P01AtanDown = N3.frac (70006001333) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70006001333 : Int) * (70006001333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4900840222635997776889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanDown) = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P01AtanDown ^ 2) = (q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanDown) := pow_two q11EdgeS001G033082P01AtanDown
  have hBridge8 : (q11EdgeS001G033082P01AtanDown ^ 2) = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P01AtanDown ^ 2)) = N3.frac (-4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4900840222635997776889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P01AtanDown ^ 2)) * q11EdgeS001G033082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082P01AtanDown ^ 2)) * q11EdgeS001G033082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082P01AtanDown ^ 2)) * q11EdgeS001G033082P01AtanH6)) = q11EdgeS001G033082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P01AtanDown ^ 2) 5 0 q11EdgeS001G033082P01AtanH6 q11EdgeS001G033082P01AtanH5 q11EdgeS001G033082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c18493b15953b9f7 : q11EdgeS001G033082P01AtanH4 = N3.frac (13254076453757196941775935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G033082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P01AtanH4_exact : hsum (-q11EdgeS001G033082P01AtanDown ^ 2) 4 2 = q11EdgeS001G033082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G033082P01AtanDown = N3.frac (70006001333) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70006001333 : Int) * (70006001333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4900840222635997776889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanDown) = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P01AtanDown ^ 2) = (q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanDown) := pow_two q11EdgeS001G033082P01AtanDown
  have hBridge8 : (q11EdgeS001G033082P01AtanDown ^ 2) = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P01AtanDown ^ 2)) = N3.frac (-4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P01AtanH4 = N3.frac (13254076453757196941775935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c18493b15953b9f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4900840222635997776889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4900840222635997776889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P01AtanDown ^ 2)) * q11EdgeS001G033082P01AtanH5) = N3.frac (-4900840222635997776889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4900840222635997776889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13254076453757196941775935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082P01AtanDown ^ 2)) * q11EdgeS001G033082P01AtanH5)) = N3.frac (13254076453757196941775935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13254076453757196941775935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13254076453757196941775935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082P01AtanDown ^ 2)) * q11EdgeS001G033082P01AtanH5)) = q11EdgeS001G033082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P01AtanDown ^ 2) 4 1 q11EdgeS001G033082P01AtanH5 q11EdgeS001G033082P01AtanH4 q11EdgeS001G033082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_79df90c2ea8072ab : q11EdgeS001G033082P01AtanH3 = N3.frac (144233969318770127203490037251929940446316406191119) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G033082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P01AtanH3_exact : hsum (-q11EdgeS001G033082P01AtanDown ^ 2) 3 3 = q11EdgeS001G033082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G033082P01AtanDown = N3.frac (70006001333) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70006001333 : Int) * (70006001333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4900840222635997776889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanDown) = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P01AtanDown ^ 2) = (q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanDown) := pow_two q11EdgeS001G033082P01AtanDown
  have hBridge8 : (q11EdgeS001G033082P01AtanDown ^ 2) = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P01AtanDown ^ 2)) = N3.frac (-4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P01AtanH3 = N3.frac (144233969318770127203490037251929940446316406191119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_79df90c2ea8072ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P01AtanH4 = N3.frac (13254076453757196941775935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c18493b15953b9f7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4900840222635997776889 : Int) * (13254076453757196941775935 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-64956110998465956953537312426011214231559366215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P01AtanDown ^ 2)) * q11EdgeS001G033082P01AtanH4) = N3.frac (-64956110998465956953537312426011214231559366215) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-64956110998465956953537312426011214231559366215 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144233969318770127203490037251929940446316406191119 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082P01AtanDown ^ 2)) * q11EdgeS001G033082P01AtanH4)) = N3.frac (144233969318770127203490037251929940446316406191119) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144233969318770127203490037251929940446316406191119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144233969318770127203490037251929940446316406191119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082P01AtanDown ^ 2)) * q11EdgeS001G033082P01AtanH4)) = q11EdgeS001G033082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P01AtanDown ^ 2) 3 2 q11EdgeS001G033082P01AtanH4 q11EdgeS001G033082P01AtanH3 q11EdgeS001G033082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4031b548fb5ade4c : q11EdgeS001G033082P01AtanH2 = N3.frac (1220890677699880965087177496074734631441048043974061131912397809495509260813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G033082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P01AtanH2_exact : hsum (-q11EdgeS001G033082P01AtanDown ^ 2) 2 4 = q11EdgeS001G033082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G033082P01AtanDown = N3.frac (70006001333) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70006001333 : Int) * (70006001333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4900840222635997776889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanDown) = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P01AtanDown ^ 2) = (q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanDown) := pow_two q11EdgeS001G033082P01AtanDown
  have hBridge8 : (q11EdgeS001G033082P01AtanDown ^ 2) = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P01AtanDown ^ 2)) = N3.frac (-4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P01AtanH2 = N3.frac (1220890677699880965087177496074734631441048043974061131912397809495509260813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4031b548fb5ade4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P01AtanH3 = N3.frac (144233969318770127203490037251929940446316406191119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_79df90c2ea8072ab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4900840222635997776889 : Int) * (144233969318770127203490037251929940446316406191119 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-706867638307875062809534388021580005479659312148561213175057600055248791 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P01AtanDown ^ 2)) * q11EdgeS001G033082P01AtanH3) = N3.frac (-706867638307875062809534388021580005479659312148561213175057600055248791) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-706867638307875062809534388021580005479659312148561213175057600055248791 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220890677699880965087177496074734631441048043974061131912397809495509260813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082P01AtanDown ^ 2)) * q11EdgeS001G033082P01AtanH3)) = N3.frac (1220890677699880965087177496074734631441048043974061131912397809495509260813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220890677699880965087177496074734631441048043974061131912397809495509260813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220890677699880965087177496074734631441048043974061131912397809495509260813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082P01AtanDown ^ 2)) * q11EdgeS001G033082P01AtanH3)) = q11EdgeS001G033082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P01AtanDown ^ 2) 2 3 q11EdgeS001G033082P01AtanH3 q11EdgeS001G033082P01AtanH2 q11EdgeS001G033082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cba3bfa97479f878 : q11EdgeS001G033082P01AtanH1 = N3.frac (2461081636347938246331097024514881013054797808496794320450442185276746229982937459231529230726994523) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G033082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P01AtanH1_exact : hsum (-q11EdgeS001G033082P01AtanDown ^ 2) 1 5 = q11EdgeS001G033082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G033082P01AtanDown = N3.frac (70006001333) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70006001333 : Int) * (70006001333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4900840222635997776889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanDown) = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P01AtanDown ^ 2) = (q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanDown) := pow_two q11EdgeS001G033082P01AtanDown
  have hBridge8 : (q11EdgeS001G033082P01AtanDown ^ 2) = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P01AtanDown ^ 2)) = N3.frac (-4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P01AtanH1 = N3.frac (2461081636347938246331097024514881013054797808496794320450442185276746229982937459231529230726994523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cba3bfa97479f878
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P01AtanH2 = N3.frac (1220890677699880965087177496074734631441048043974061131912397809495509260813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4031b548fb5ade4c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4900840222635997776889 : Int) * (1220890677699880965087177496074734631441048043974061131912397809495509260813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5983390140712898835153046110951679311325914825139628838390871757917553293702376044991979684750757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P01AtanDown ^ 2)) * q11EdgeS001G033082P01AtanH2) = N3.frac (-5983390140712898835153046110951679311325914825139628838390871757917553293702376044991979684750757) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5983390140712898835153046110951679311325914825139628838390871757917553293702376044991979684750757 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461081636347938246331097024514881013054797808496794320450442185276746229982937459231529230726994523 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082P01AtanDown ^ 2)) * q11EdgeS001G033082P01AtanH2)) = N3.frac (2461081636347938246331097024514881013054797808496794320450442185276746229982937459231529230726994523) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461081636347938246331097024514881013054797808496794320450442185276746229982937459231529230726994523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461081636347938246331097024514881013054797808496794320450442185276746229982937459231529230726994523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082P01AtanDown ^ 2)) * q11EdgeS001G033082P01AtanH2)) = q11EdgeS001G033082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P01AtanDown ^ 2) 1 4 q11EdgeS001G033082P01AtanH2 q11EdgeS001G033082P01AtanH1 q11EdgeS001G033082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0c2975a33999142b : q11EdgeS001G033082P01AtanH0 = N3.frac (8935434459696533467763908715701743860677887484905299721401570635851364593464234463468312225310688838204834197913661585568893) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G033082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P01AtanH0_exact : hsum (-q11EdgeS001G033082P01AtanDown ^ 2) 0 6 = q11EdgeS001G033082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G033082P01AtanDown = N3.frac (70006001333) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70006001333 : Int) * (70006001333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4900840222635997776889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanDown) = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P01AtanDown ^ 2) = (q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanDown) := pow_two q11EdgeS001G033082P01AtanDown
  have hBridge8 : (q11EdgeS001G033082P01AtanDown ^ 2) = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P01AtanDown ^ 2)) = N3.frac (-4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P01AtanH0 = N3.frac (8935434459696533467763908715701743860677887484905299721401570635851364593464234463468312225310688838204834197913661585568893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0c2975a33999142b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P01AtanH1 = N3.frac (2461081636347938246331097024514881013054797808496794320450442185276746229982937459231529230726994523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cba3bfa97479f878
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4900840222635997776889 : Int) * (2461081636347938246331097024514881013054797808496794320450442185276746229982937459231529230726994523 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-12061367874604795393851215288692283874543087247959750556664034561979416824120275923408923804988747720570292971908478978947 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P01AtanDown ^ 2)) * q11EdgeS001G033082P01AtanH1) = N3.frac (-12061367874604795393851215288692283874543087247959750556664034561979416824120275923408923804988747720570292971908478978947) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-12061367874604795393851215288692283874543087247959750556664034561979416824120275923408923804988747720570292971908478978947 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8935434459696533467763908715701743860677887484905299721401570635851364593464234463468312225310688838204834197913661585568893 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082P01AtanDown ^ 2)) * q11EdgeS001G033082P01AtanH1)) = N3.frac (8935434459696533467763908715701743860677887484905299721401570635851364593464234463468312225310688838204834197913661585568893) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8935434459696533467763908715701743860677887484905299721401570635851364593464234463468312225310688838204834197913661585568893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8935434459696533467763908715701743860677887484905299721401570635851364593464234463468312225310688838204834197913661585568893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082P01AtanDown ^ 2)) * q11EdgeS001G033082P01AtanH1)) = q11EdgeS001G033082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P01AtanDown ^ 2) 0 5 q11EdgeS001G033082P01AtanH1 q11EdgeS001G033082P01AtanH0 q11EdgeS001G033082P01AtanH1_exact hBridge33
theorem q11EdgeS001G033082P01AtanP0_exact : (q11EdgeS001G033082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G033082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G033082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d9e3ac9d2fa40577 : q11EdgeS001G033082P01AtanP1 = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G033082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P01AtanP1_exact : (q11EdgeS001G033082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G033082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G033082P01AtanP1 = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d9e3ac9d2fa40577
  have hBridge2 : q11EdgeS001G033082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082P01AtanDown = N3.frac (70006001333) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70006001333 : Int) * (70006001333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4900840222635997776889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanDown) = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P01AtanDown ^ 2) = (q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanDown) := pow_two q11EdgeS001G033082P01AtanDown
  have hBridge10 : (q11EdgeS001G033082P01AtanDown ^ 2) = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4900840222635997776889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4900840222635997776889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P01AtanP0 * (q11EdgeS001G033082P01AtanDown ^ 2)) = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4900840222635997776889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4900840222635997776889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P01AtanP0 * (q11EdgeS001G033082P01AtanDown ^ 2)) = q11EdgeS001G033082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P01AtanDown ^ 2) 0 q11EdgeS001G033082P01AtanP0 q11EdgeS001G033082P01AtanP1 q11EdgeS001G033082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2d7487abebc6fb33 : q11EdgeS001G033082P01AtanP2 = N3.frac (24018234887806856256564879630923750222518321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G033082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P01AtanP2_exact : (q11EdgeS001G033082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G033082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G033082P01AtanP2 = N3.frac (24018234887806856256564879630923750222518321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2d7487abebc6fb33
  have hBridge2 : q11EdgeS001G033082P01AtanP1 = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d9e3ac9d2fa40577
  have hBridge3 : q11EdgeS001G033082P01AtanDown = N3.frac (70006001333) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70006001333 : Int) * (70006001333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4900840222635997776889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanDown) = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P01AtanDown ^ 2) = (q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanDown) := pow_two q11EdgeS001G033082P01AtanDown
  have hBridge10 : (q11EdgeS001G033082P01AtanDown ^ 2) = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4900840222635997776889 : Int) * (4900840222635997776889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (24018234887806856256564879630923750222518321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P01AtanP1 * (q11EdgeS001G033082P01AtanDown ^ 2)) = N3.frac (24018234887806856256564879630923750222518321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24018234887806856256564879630923750222518321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (24018234887806856256564879630923750222518321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P01AtanP1 * (q11EdgeS001G033082P01AtanDown ^ 2)) = q11EdgeS001G033082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P01AtanDown ^ 2) 1 q11EdgeS001G033082P01AtanP1 q11EdgeS001G033082P01AtanP2 q11EdgeS001G033082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0602313e93904814 : q11EdgeS001G033082P01AtanP3 = N3.frac (117709531614883042502988494559806874162660621647699633223072883369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G033082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P01AtanP3_exact : (q11EdgeS001G033082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G033082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G033082P01AtanP3 = N3.frac (117709531614883042502988494559806874162660621647699633223072883369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0602313e93904814
  have hBridge2 : q11EdgeS001G033082P01AtanP2 = N3.frac (24018234887806856256564879630923750222518321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2d7487abebc6fb33
  have hBridge3 : q11EdgeS001G033082P01AtanDown = N3.frac (70006001333) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70006001333 : Int) * (70006001333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4900840222635997776889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanDown) = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P01AtanDown ^ 2) = (q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanDown) := pow_two q11EdgeS001G033082P01AtanDown
  have hBridge10 : (q11EdgeS001G033082P01AtanDown ^ 2) = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24018234887806856256564879630923750222518321 : Int) * (4900840222635997776889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (117709531614883042502988494559806874162660621647699633223072883369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P01AtanP2 * (q11EdgeS001G033082P01AtanDown ^ 2)) = N3.frac (117709531614883042502988494559806874162660621647699633223072883369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (117709531614883042502988494559806874162660621647699633223072883369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (117709531614883042502988494559806874162660621647699633223072883369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P01AtanP2 * (q11EdgeS001G033082P01AtanDown ^ 2)) = q11EdgeS001G033082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P01AtanDown ^ 2) 2 q11EdgeS001G033082P01AtanP2 q11EdgeS001G033082P01AtanP3 q11EdgeS001G033082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7aba1a1059ad73b6 : q11EdgeS001G033082P01AtanP4 = N3.frac (576875607125862428950092646479574894127241787727202605015602800143005107561903180659041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G033082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P01AtanP4_exact : (q11EdgeS001G033082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G033082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G033082P01AtanP4 = N3.frac (576875607125862428950092646479574894127241787727202605015602800143005107561903180659041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7aba1a1059ad73b6
  have hBridge2 : q11EdgeS001G033082P01AtanP3 = N3.frac (117709531614883042502988494559806874162660621647699633223072883369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0602313e93904814
  have hBridge3 : q11EdgeS001G033082P01AtanDown = N3.frac (70006001333) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70006001333 : Int) * (70006001333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4900840222635997776889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanDown) = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P01AtanDown ^ 2) = (q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanDown) := pow_two q11EdgeS001G033082P01AtanDown
  have hBridge10 : (q11EdgeS001G033082P01AtanDown ^ 2) = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (117709531614883042502988494559806874162660621647699633223072883369 : Int) * (4900840222635997776889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (576875607125862428950092646479574894127241787727202605015602800143005107561903180659041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P01AtanP3 * (q11EdgeS001G033082P01AtanDown ^ 2)) = N3.frac (576875607125862428950092646479574894127241787727202605015602800143005107561903180659041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (576875607125862428950092646479574894127241787727202605015602800143005107561903180659041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (576875607125862428950092646479574894127241787727202605015602800143005107561903180659041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P01AtanP3 * (q11EdgeS001G033082P01AtanDown ^ 2)) = q11EdgeS001G033082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P01AtanDown ^ 2) 3 q11EdgeS001G033082P01AtanP3 q11EdgeS001G033082P01AtanP4 q11EdgeS001G033082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_39a61345e547341f : q11EdgeS001G033082P01AtanP5 = N3.frac (2827175178859988011910771944122635980091774364023363809091528041297479725140006082336703346596110217898703449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G033082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P01AtanP5_exact : (q11EdgeS001G033082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G033082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G033082P01AtanP5 = N3.frac (2827175178859988011910771944122635980091774364023363809091528041297479725140006082336703346596110217898703449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_39a61345e547341f
  have hBridge2 : q11EdgeS001G033082P01AtanP4 = N3.frac (576875607125862428950092646479574894127241787727202605015602800143005107561903180659041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7aba1a1059ad73b6
  have hBridge3 : q11EdgeS001G033082P01AtanDown = N3.frac (70006001333) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70006001333 : Int) * (70006001333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4900840222635997776889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanDown) = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P01AtanDown ^ 2) = (q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanDown) := pow_two q11EdgeS001G033082P01AtanDown
  have hBridge10 : (q11EdgeS001G033082P01AtanDown ^ 2) = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (576875607125862428950092646479574894127241787727202605015602800143005107561903180659041 : Int) * (4900840222635997776889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2827175178859988011910771944122635980091774364023363809091528041297479725140006082336703346596110217898703449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P01AtanP4 * (q11EdgeS001G033082P01AtanDown ^ 2)) = N3.frac (2827175178859988011910771944122635980091774364023363809091528041297479725140006082336703346596110217898703449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2827175178859988011910771944122635980091774364023363809091528041297479725140006082336703346596110217898703449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2827175178859988011910771944122635980091774364023363809091528041297479725140006082336703346596110217898703449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P01AtanP4 * (q11EdgeS001G033082P01AtanDown ^ 2)) = q11EdgeS001G033082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P01AtanDown ^ 2) 4 q11EdgeS001G033082P01AtanP4 q11EdgeS001G033082P01AtanP5 q11EdgeS001G033082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_08ab51517ecd83d3 : q11EdgeS001G033082P01AtanP6 = N3.frac (13855533832995150483840839543793792721392028067475143261049151108469436545184848077947954140522305363427362728467718448559476790161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G033082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P01AtanP6_exact : (q11EdgeS001G033082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G033082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G033082P01AtanP6 = N3.frac (13855533832995150483840839543793792721392028067475143261049151108469436545184848077947954140522305363427362728467718448559476790161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_08ab51517ecd83d3
  have hBridge2 : q11EdgeS001G033082P01AtanP5 = N3.frac (2827175178859988011910771944122635980091774364023363809091528041297479725140006082336703346596110217898703449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_39a61345e547341f
  have hBridge3 : q11EdgeS001G033082P01AtanDown = N3.frac (70006001333) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70006001333 : Int) * (70006001333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4900840222635997776889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanDown) = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P01AtanDown ^ 2) = (q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanDown) := pow_two q11EdgeS001G033082P01AtanDown
  have hBridge10 : (q11EdgeS001G033082P01AtanDown ^ 2) = N3.frac (4900840222635997776889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2827175178859988011910771944122635980091774364023363809091528041297479725140006082336703346596110217898703449 : Int) * (4900840222635997776889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (13855533832995150483840839543793792721392028067475143261049151108469436545184848077947954140522305363427362728467718448559476790161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P01AtanP5 * (q11EdgeS001G033082P01AtanDown ^ 2)) = N3.frac (13855533832995150483840839543793792721392028067475143261049151108469436545184848077947954140522305363427362728467718448559476790161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13855533832995150483840839543793792721392028067475143261049151108469436545184848077947954140522305363427362728467718448559476790161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (13855533832995150483840839543793792721392028067475143261049151108469436545184848077947954140522305363427362728467718448559476790161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P01AtanP5 * (q11EdgeS001G033082P01AtanDown ^ 2)) = q11EdgeS001G033082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P01AtanDown ^ 2) 5 q11EdgeS001G033082P01AtanP5 q11EdgeS001G033082P01AtanP6 q11EdgeS001G033082P01AtanP5_exact hBridge19
def q11EdgeS001G033082P01AtanSeries : QI := ⟨((9830915224131334655830500252524699049387901014491451280189191103377614824277061428234783935526235795427784631167696475850986585296939448431537705258206488534227 : Rat) / (45045 * 2 ^ 520)), ((9830915224271960541175187598437054885884972065018737240634915264029436575717163880956450715632422668093150306578324497083352347879575170747340271498972411880237 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G033082P01AtanShifted : QI := ⟨((9830915224131334655830500252524699049387901014491451280189191103377614824277061428234783935526235795427784631167696475850986585296939448431537705258206488534227 : Rat) / (45045 * 2 ^ 520)), ((9830915224271960541175187598437054885884972065018737240634915264029436575717163880956450715632422668093150306578324497083352347879575170747340271498972411880237 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G033082P01AtanPositive : QI := ⟨((4444764768568992228455699308793808472401569316062852878246354620851540097712452188871398261766837084324489328163088294337456755646123223228238147288580112930712727202044436807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4444764768571674454371946664682438655106980661626051718466338264257248596321146961000823286979059286908470220782118599671638475301145059708216860631521092199689959043340312249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G033082P01AtanValue : QI := ⟨((1657197194057 : Rat) / 1099511627776), ((1657197194059 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_dbbbd73c8d263094 : q11EdgeS001G033082P01AtanSeries.lo = N3.frac (9830915224131334655830500252524699049387901014491451280189191103377614824277061428234783935526235795427784631167696475850986585296939448431537705258206488534227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b7d32deaf10f92d8 : q11EdgeS001G033082P01AtanSeries.hi = N3.frac (9830915224271960541175187598437054885884972065018737240634915264029436575717163880956450715632422668093150306578324497083352347879575170747340271498972411880237) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P01AtanSeries_exact : atser q11EdgeS001G033082P01AtanRatio = q11EdgeS001G033082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G033082P01AtanRatio q11EdgeS001G033082P01AtanDown q11EdgeS001G033082P01AtanUp q11EdgeS001G033082P01AtanH0 q11EdgeS001G033082P01AtanP6 q11EdgeS001G033082P01AtanSeries
    q11EdgeS001G033082P01AtanDown_exact q11EdgeS001G033082P01AtanUp_exact q11EdgeS001G033082P01AtanH0_exact q11EdgeS001G033082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P01AtanDown = N3.frac (70006001333) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G033082P01AtanUp = N3.frac (35003000667) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G033082P01AtanH0 = N3.frac (8935434459696533467763908715701743860677887484905299721401570635851364593464234463468312225310688838204834197913661585568893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0c2975a33999142b
  have hBridge7 : q11EdgeS001G033082P01AtanP6 = N3.frac (13855533832995150483840839543793792721392028067475143261049151108469436545184848077947954140522305363427362728467718448559476790161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_08ab51517ecd83d3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (70006001333 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70006001333 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G033082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (70006001333 : Int) * (8935434459696533467763908715701743860677887484905299721401570635851364593464234463468312225310688838204834197913661585568893 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (625534036696449656719759306080706598741040757551904429675202882561704287319926200937387205448360279146515844186187778778246816921334369 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanH0) = N3.frac (625534036696449656719759306080706598741040757551904429675202882561704287319926200937387205448360279146515844186187778778246816921334369) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (70006001333 : Int) * (13855533832995150483840839543793792721392028067475143261049151108469436545184848077947954140522305363427362728467718448559476790161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (969970519982085104154297408062667365130896014507238293077372839478029802371969389276226965466027378588329004617785614757323424101793527284613 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanP6) = N3.frac (969970519982085104154297408062667365130896014507238293077372839478029802371969389276226965466027378588329004617785614757323424101793527284613) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (969970519982085104154297408062667365130896014507238293077372839478029802371969389276226965466027378588329004617785614757323424101793527284613 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (969970519982085104154297408062667365130896014507238293077372839478029802371969389276226965466027378588329004617785614757323424101793527284613 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanP6) / (13 : Rat)) = N3.frac (969970519982085104154297408062667365130896014507238293077372839478029802371969389276226965466027378588329004617785614757323424101793527284613) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((625534036696449656719759306080706598741040757551904429675202882561704287319926200937387205448360279146515844186187778778246816921334369 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (969970519982085104154297408062667365130896014507238293077372839478029802371969389276226965466027378588329004617785614757323424101793527284613 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9830915224131334655830500252524699049387901014491451280189191103377614824277061428234783935526235795427784631167696475850986585296939448431537705258206488534227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanH0) - ((q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanP6) / (13 : Rat))) = N3.frac (9830915224131334655830500252524699049387901014491451280189191103377614824277061428234783935526235795427784631167696475850986585296939448431537705258206488534227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((625534036696449656719759306080706598741040757551904429675202882561704287319926200937387205448360279146515844186187778778246816921334369 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (969970519982085104154297408062667365130896014507238293077372839478029802371969389276226965466027378588329004617785614757323424101793527284613 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9830915224131341377726203728374470838668938888776291637298571638538985850470839010981314373274103479680655310737430092970988586551249716682866730687350570902317 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanH0) + ((q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanP6) / (13 : Rat))) = N3.frac (9830915224131341377726203728374470838668938888776291637298571638538985850470839010981314373274103479680655310737430092970988586551249716682866730687350570902317) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((35003000667 : Int) * 1099511627776 - (70006001333 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G033082P01AtanUp - q11EdgeS001G033082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9830915224131341377726203728374470838668938888776291637298571638538985850470839010981314373274103479680655310737430092970988586551249716682866730687350570902317 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9830915224271960541175187598437054885884972065018737240634915264029436575717163880956450715632422668093150306578324497083352347879575170747340271498972411880237 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanH0) + ((q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G033082P01AtanUp - q11EdgeS001G033082P01AtanDown)) = N3.frac (9830915224271960541175187598437054885884972065018737240634915264029436575717163880956450715632422668093150306578324497083352347879575170747340271498972411880237) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G033082P01AtanSeries.lo = N3.frac (9830915224131334655830500252524699049387901014491451280189191103377614824277061428234783935526235795427784631167696475850986585296939448431537705258206488534227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dbbbd73c8d263094
  have hBridge52 : q11EdgeS001G033082P01AtanSeries.hi = N3.frac (9830915224271960541175187598437054885884972065018737240634915264029436575717163880956450715632422668093150306578324497083352347879575170747340271498972411880237) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7d32deaf10f92d8
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9830915224131334655830500252524699049387901014491451280189191103377614824277061428234783935526235795427784631167696475850986585296939448431537705258206488534227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9830915224131334655830500252524699049387901014491451280189191103377614824277061428234783935526235795427784631167696475850986585296939448431537705258206488534227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanH0) - ((q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanP6) / (13 : Rat))) = q11EdgeS001G033082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9830915224271960541175187598437054885884972065018737240634915264029436575717163880956450715632422668093150306578324497083352347879575170747340271498972411880237 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9830915224271960541175187598437054885884972065018737240634915264029436575717163880956450715632422668093150306578324497083352347879575170747340271498972411880237 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanH0) + ((q11EdgeS001G033082P01AtanDown * q11EdgeS001G033082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G033082P01AtanUp - q11EdgeS001G033082P01AtanDown)) = q11EdgeS001G033082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_29e63af3555fdb90 : q11EdgeS001G033082P01AtanShifted.lo = N3.frac (9830915224131334655830500252524699049387901014491451280189191103377614824277061428234783935526235795427784631167696475850986585296939448431537705258206488534227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c6de95eb439ce98 : q11EdgeS001G033082P01AtanShifted.hi = N3.frac (9830915224271960541175187598437054885884972065018737240634915264029436575717163880956450715632422668093150306578324497083352347879575170747340271498972411880237) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P01AtanShifted_exact : atanS q11EdgeS001G033082P01AtanReduced = q11EdgeS001G033082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G033082P01AtanReduced q11EdgeS001G033082P01AtanRatio q11EdgeS001G033082P01AtanIndex q11EdgeS001G033082P01AtanSeries q11EdgeS001G033082P01AtanShifted
    q11EdgeS001G033082P01AtanIndex_exact q11EdgeS001G033082P01AtanRatio_exact q11EdgeS001G033082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P01AtanSeries.lo = N3.frac (9830915224131334655830500252524699049387901014491451280189191103377614824277061428234783935526235795427784631167696475850986585296939448431537705258206488534227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dbbbd73c8d263094
  have hBridge5 : q11EdgeS001G033082P01AtanSeries.hi = N3.frac (9830915224271960541175187598437054885884972065018737240634915264029436575717163880956450715632422668093150306578324497083352347879575170747340271498972411880237) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7d32deaf10f92d8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9830915224131334655830500252524699049387901014491451280189191103377614824277061428234783935526235795427784631167696475850986585296939448431537705258206488534227 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9830915224131334655830500252524699049387901014491451280189191103377614824277061428234783935526235795427784631167696475850986585296939448431537705258206488534227 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G033082P01AtanSeries.lo) = N3.frac (9830915224131334655830500252524699049387901014491451280189191103377614824277061428234783935526235795427784631167696475850986585296939448431537705258206488534227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9830915224271960541175187598437054885884972065018737240634915264029436575717163880956450715632422668093150306578324497083352347879575170747340271498972411880237 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9830915224271960541175187598437054885884972065018737240634915264029436575717163880956450715632422668093150306578324497083352347879575170747340271498972411880237 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G033082P01AtanSeries.hi) = N3.frac (9830915224271960541175187598437054885884972065018737240634915264029436575717163880956450715632422668093150306578324497083352347879575170747340271498972411880237) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G033082P01AtanShifted.lo = N3.frac (9830915224131334655830500252524699049387901014491451280189191103377614824277061428234783935526235795427784631167696475850986585296939448431537705258206488534227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29e63af3555fdb90
  have hBridge17 : q11EdgeS001G033082P01AtanShifted.hi = N3.frac (9830915224271960541175187598437054885884972065018737240634915264029436575717163880956450715632422668093150306578324497083352347879575170747340271498972411880237) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c6de95eb439ce98
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (9830915224131334655830500252524699049387901014491451280189191103377614824277061428234783935526235795427784631167696475850986585296939448431537705258206488534227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9830915224131334655830500252524699049387901014491451280189191103377614824277061428234783935526235795427784631167696475850986585296939448431537705258206488534227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G033082P01AtanSeries.lo) = q11EdgeS001G033082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (9830915224271960541175187598437054885884972065018737240634915264029436575717163880956450715632422668093150306578324497083352347879575170747340271498972411880237 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9830915224271960541175187598437054885884972065018737240634915264029436575717163880956450715632422668093150306578324497083352347879575170747340271498972411880237 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G033082P01AtanSeries.hi) = q11EdgeS001G033082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G033082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a0221e01e7fdb3fb : q11EdgeS001G033082P01AtanPositive.lo = N3.frac (4444764768568992228455699308793808472401569316062852878246354620851540097712452188871398261766837084324489328163088294337456755646123223228238147288580112930712727202044436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fd506e4cafbc649b : q11EdgeS001G033082P01AtanPositive.hi = N3.frac (4444764768571674454371946664682438655106980661626051718466338264257248596321146961000823286979059286908470220782118599671638475301145059708216860631521092199689959043340312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P01AtanPositive_exact : atanP q11EdgeS001G033082P01AtanMagnitude = q11EdgeS001G033082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G033082P01AtanMagnitude q11EdgeS001G033082P01AtanReduced q11EdgeS001G033082P01AtanShifted q11EdgeS001G033082P01AtanPositive
    q11EdgeS001G033082P01AtanReduced_exact q11EdgeS001G033082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P01AtanMagnitude = N3.frac (5074318423292776330727) (323082297025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (323082297025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 323082297024999999999 rfl
  have hInt7 : (1 : Int) * 323082297025000000000 < (5074318423292776330727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4751236126267776330726 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G033082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G033082P01AtanShifted.lo = N3.frac (9830915224131334655830500252524699049387901014491451280189191103377614824277061428234783935526235795427784631167696475850986585296939448431537705258206488534227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29e63af3555fdb90
  have hBridge24 : q11EdgeS001G033082P01AtanShifted.hi = N3.frac (9830915224271960541175187598437054885884972065018737240634915264029436575717163880956450715632422668093150306578324497083352347879575170747340271498972411880237) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c6de95eb439ce98
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9830915224271960541175187598437054885884972065018737240634915264029436575717163880956450715632422668093150306578324497083352347879575170747340271498972411880237 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4444764768568992228455699308793808472401569316062852878246354620851540097712452188871398261766837084324489328163088294337456755646123223228238147288580112930712727202044436807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082P01AtanShifted.hi) = N3.frac (4444764768568992228455699308793808472401569316062852878246354620851540097712452188871398261766837084324489328163088294337456755646123223228238147288580112930712727202044436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9830915224131334655830500252524699049387901014491451280189191103377614824277061428234783935526235795427784631167696475850986585296939448431537705258206488534227 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4444764768571674454371946664682438655106980661626051718466338264257248596321146961000823286979059286908470220782118599671638475301145059708216860631521092199689959043340312249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082P01AtanShifted.lo) = N3.frac (4444764768571674454371946664682438655106980661626051718466338264257248596321146961000823286979059286908470220782118599671638475301145059708216860631521092199689959043340312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G033082P01AtanPositive.lo = N3.frac (4444764768568992228455699308793808472401569316062852878246354620851540097712452188871398261766837084324489328163088294337456755646123223228238147288580112930712727202044436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0221e01e7fdb3fb
  have hBridge46 : q11EdgeS001G033082P01AtanPositive.hi = N3.frac (4444764768571674454371946664682438655106980661626051718466338264257248596321146961000823286979059286908470220782118599671638475301145059708216860631521092199689959043340312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd506e4cafbc649b
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4444764768568992228455699308793808472401569316062852878246354620851540097712452188871398261766837084324489328163088294337456755646123223228238147288580112930712727202044436807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4444764768568992228455699308793808472401569316062852878246354620851540097712452188871398261766837084324489328163088294337456755646123223228238147288580112930712727202044436807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082P01AtanShifted.hi) = q11EdgeS001G033082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4444764768571674454371946664682438655106980661626051718466338264257248596321146961000823286979059286908470220782118599671638475301145059708216860631521092199689959043340312249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4444764768571674454371946664682438655106980661626051718466338264257248596321146961000823286979059286908470220782118599671638475301145059708216860631521092199689959043340312249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082P01AtanShifted.lo) = q11EdgeS001G033082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G033082P01AtanValue_exact : atanI q11EdgeS001G033082P01AtanArgument = q11EdgeS001G033082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G033082P01AtanArgument q11EdgeS001G033082P01AtanMagnitude q11EdgeS001G033082P01AtanPositive q11EdgeS001G033082P01AtanValue
    q11EdgeS001G033082P01AtanMagnitude_exact q11EdgeS001G033082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P01AtanArgument = N3.frac (5074318423292776330727) (323082297025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (323082297025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 323082297024999999999 rfl
  have hInt7 : (0 : Int) * 323082297025000000000 ≤ (5074318423292776330727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5074318423292776330727 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G033082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082P01AtanPositive.lo = N3.frac (4444764768568992228455699308793808472401569316062852878246354620851540097712452188871398261766837084324489328163088294337456755646123223228238147288580112930712727202044436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0221e01e7fdb3fb
  have hBridge10 : q11EdgeS001G033082P01AtanPositive.hi = N3.frac (4444764768571674454371946664682438655106980661626051718466338264257248596321146961000823286979059286908470220782118599671638475301145059708216860631521092199689959043340312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd506e4cafbc649b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1657197194057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4444764768568992228455699308793808472401569316062852878246354620851540097712452188871398261766837084324489328163088294337456755646123223228238147288580112930712727202044436807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1074912279998232353787734217618909100528258730302107953838178711797485434318976787214400027050783647300982955956254231147943172232192040953690353310083200960112748749737951232 rfl
  have hInt13 : (4444764768568992228455699308793808472401569316062852878246354620851540097712452188871398261766837084324489328163088294337456755646123223228238147288580112930712727202044436807 : Int) * 1099511627776 < ((1657197194057 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1874085318655401856907148380253074975703714088978089115007318481720321502861994519279937999125623407876250857774264636824260654189996109648053317195185637439887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G033082P01AtanPositive.lo) = N3.frac (1657197194057) 1099511627776 := root129_rdn_cert (1657197194057 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1657197194059 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4444764768571674454371946664682438655106980661626051718466338264257248596321146961000823286979059286908470220782118599671638475301145059708216860631521092199689959043340312249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1075053264580701461656602777058037068147478202851464570098361194082698667903512698760335814195241177755223994886173594051691946736297031879073317933441083065878453218101428223 rfl
  have hInt17 : (4444764768571674454371946664682438655106980661626051718466338264257248596321146961000823286979059286908470220782118599671638475301145059708216860631521092199689959043340312249 : Int) * 1099511627776 ≤ (1657197194059 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1873944334072932749038279820813947008084494616428732498747135999435108269277458607734002211981165877422009818844345273920511879685891118722670352571827755334121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G033082P01AtanPositive.hi) = N3.frac (1657197194059) 1099511627776 := root129_rup_cert (1657197194059 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G033082P01AtanValue.lo = N3.frac (1657197194057) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G033082P01AtanValue.hi = N3.frac (1657197194059) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1657197194057 : Int) * 1099511627776 = (1657197194057 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G033082P01AtanPositive.lo) = q11EdgeS001G033082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1657197194059 : Int) * 1099511627776 = (1657197194059 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G033082P01AtanPositive.hi) = q11EdgeS001G033082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G033082P01 : EV := ⟨⟨((-27431148525 : Rat) / 68719476736), ((-109724594099 : Rat) / 274877906944)⟩, ⟨((1554147891191 : Rat) / 2199023255552), ((1554147891193 : Rat) / 2199023255552)⟩, ⟨((1657197194057 : Rat) / 1099511627776), ((1657197194059 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G033082P01AtU_exact : edge q11EdgeS001G033082P01U q11EdgeS001G033082Y = q11EdgeS001G033082P01 := by
  refine q11Edge082_exact q11EdgeS001G033082P01U q11EdgeS001G033082Y q11EdgeS001G033082P01LogArgument q11EdgeS001G033082P01AtanArgument q11EdgeS001G033082P01LogValue q11EdgeS001G033082P01AtanValue q11EdgeS001G033082P01
    q11EdgeS001G033082P01LogArgument_exact q11EdgeS001G033082P01AtanArgument_exact q11EdgeS001G033082P01LogValue_exact q11EdgeS001G033082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P01U = N3.frac (5074318423292776330727) (2507961874918552302500) := rfl
  have hBridge5 : q11EdgeS001G033082Y = N3.frac (129232918810000000) (1003184749967420921) := rfl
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
  have hInt17 : 0 < (2507961874918552302500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2507961874918552302499 rfl
  have hInt18 : (0 : Int) * 2507961874918552302500 ≤ (5074318423292776330727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5074318423292776330727 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G033082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003184749967420921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003184749967420920 rfl
  have hInt22 : (0 : Int) * 1003184749967420921 ≤ (129232918810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129232918810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G033082P01LogValue.lo = N3.frac (1554147891191) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G033082P01LogValue.hi = N3.frac (1554147891193) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1554147891191 : Int) * (2199023255552 : Int) = (1554147891191 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P01LogValue.lo) = N3.frac (1554147891191) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1554147891193 : Int) * (2199023255552 : Int) = (1554147891193 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P01LogValue.hi) = N3.frac (1554147891193) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G033082P01AtanValue.lo = N3.frac (1657197194057) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G033082P01AtanValue.hi = N3.frac (1657197194059) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1554147891191 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-644875364361 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P01LogValue.lo) - (1 : Rat)) = N3.frac (-644875364361) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2507961874918552302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5515066486983692699086335508480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5074318423292776330727 : Int) * (-644875364361 : Int) * (5515066486983692699086335508480000 : Int) = (-3272302942104664165656850765020447 : Int) * 2507961874918552302500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P01LogValue.lo) - (1 : Rat))) = N3.frac (-3272302942104664165656850765020447) (5515066486983692699086335508480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (129232918810000000 : Int) * (1657197194057 : Int) * (8617291385912019842322399232 : Int) = (1673159612747875746188828125 : Int) * 1003184749967420921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G033082Y * q11EdgeS001G033082P01AtanValue.lo) = N3.frac (1673159612747875746188828125) (8617291385912019842322399232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5515066486983692699086335508480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5515066486983692699086335508480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3272302942104664165656850765020447 : Int) * 8617291385912019842322399232 + (1673159612747875746188828125 : Int) * 5515066486983692699086335508480000) * (5515066486983692699086335508480000 : Int) = (-2201480789946023688096000765020447 : Int) * 5515066486983692699086335508480000 * 8617291385912019842322399232 := rfl
  have hBridge57 : ((q11EdgeS001G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P01AtanValue.lo)) = N3.frac (-2201480789946023688096000765020447) (5515066486983692699086335508480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1554147891193 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-644875364359 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P01LogValue.hi) - (1 : Rat)) = N3.frac (-644875364359) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2507961874918552302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5515066486983692699086335508480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5074318423292776330727 : Int) * (-644875364359 : Int) * (5515066486983692699086335508480000 : Int) = (-3272302942094515528810265212358993 : Int) * 2507961874918552302500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3272302942094515528810265212358993) (5515066486983692699086335508480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (129232918810000000 : Int) * (1657197194059 : Int) * (8617291385912019842322399232 : Int) = (1673159612749895010545234375 : Int) * 1003184749967420921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G033082Y * q11EdgeS001G033082P01AtanValue.hi) = N3.frac (1673159612749895010545234375) (8617291385912019842322399232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5515066486983692699086335508480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5515066486983692699086335508480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3272302942094515528810265212358993 : Int) * 8617291385912019842322399232 + (1673159612749895010545234375 : Int) * 5515066486983692699086335508480000) * (5515066486983692699086335508480000 : Int) = (-2201480789934582722061315212358993 : Int) * 5515066486983692699086335508480000 * 8617291385912019842322399232 := rfl
  have hBridge77 : ((q11EdgeS001G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P01AtanValue.hi)) = N3.frac (-2201480789934582722061315212358993) (5515066486983692699086335508480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5515066486983692699086335508480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-438898376400 : Int) * 5515066486983692699086335508480000 ≤ (-2201480789946023688096000765020447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4047618428437702794167468978864128 rfl
  have hInt80 : (-2201480789946023688096000765020447 : Int) * 1099511627776 < ((-438898376400 : Int)+1) * 5515066486983692699086335508480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1467448058545989904918866529615871 rfl
  have hBridge81 : (rdn ((q11EdgeS001G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P01AtanValue.lo))) = N3.frac (-438898376400) 1099511627776 := root129_rdn_cert (-438898376400 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5515066486983692699086335508480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-438898376396 : Int)-1) * 5515066486983692699086335508480000 < (-2201480789934582722061315212358993 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81894155613664780013919044370431 rfl
  have hInt84 : (-2201480789934582722061315212358993 : Int) * 1099511627776 ≤ (-438898376396 : Int) * 5515066486983692699086335508480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5433172331370027919072416464109568 rfl
  have hBridge85 : (rup ((q11EdgeS001G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P01AtanValue.hi))) = N3.frac (-438898376396) 1099511627776 := root129_rup_cert (-438898376396 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G033082P01.g.lo = N3.frac (-27431148525) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-438898376400 : Int) * 68719476736 = (-27431148525 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P01AtanValue.lo))) = q11EdgeS001G033082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G033082P01.g.hi = N3.frac (-109724594099) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-438898376396 : Int) * 274877906944 = (-109724594099 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P01AtanValue.hi))) = q11EdgeS001G033082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G033082P01.l.lo = N3.frac (1554147891191) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1554147891191 : Int) * 2199023255552 = (1554147891191 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P01LogValue.lo) = q11EdgeS001G033082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G033082P01.l.hi = N3.frac (1554147891193) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1554147891193 : Int) * 2199023255552 = (1554147891193 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P01LogValue.hi) = q11EdgeS001G033082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G033082P01.a.lo = N3.frac (1657197194057) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1657197194057 : Int) * 1099511627776 = (1657197194057 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G033082P01AtanValue.lo = q11EdgeS001G033082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G033082P01.a.hi = N3.frac (1657197194059) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1657197194059 : Int) * 1099511627776 = (1657197194059 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G033082P01AtanValue.hi = q11EdgeS001G033082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G033082P01_exact : edge (q11EdgeS001G033082X - pinnedEdge 1) q11EdgeS001G033082Y = q11EdgeS001G033082P01 := by
  rw [q11EdgeS001G033082P01U_exact]
  exact q11EdgeS001G033082P01AtU_exact

end Li2Lean.P0.Q11Data
end
