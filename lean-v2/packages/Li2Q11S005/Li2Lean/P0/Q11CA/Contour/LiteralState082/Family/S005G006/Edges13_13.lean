/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G006.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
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
private theorem root129_rdn_floor (x : Rat) :
    rdn x = (((⌊x * (1099511627776 : Rat)⌋ : Int) : Rat) / 1099511627776) := by
  have hx : x * (1099511627776 : Rat) =
      ((x.num * (1099511627776 : Int) : Int) : Rat) / (x.den : Rat) := by
    rw [Int.cast_mul]
    calc
      x * (1099511627776 : Rat) = ((x.num : Rat) / x.den) * 1099511627776 :=
        (congrArg (fun r : Rat => r * (1099511627776 : Rat)) (Rat.num_div_den x)).symm
      _ = _ := by push_cast <;> ring
  change ((x.num * 1099511627776 / (x.den : Int) : Int) : Rat) / 1099511627776 = _
  rw [hx, Rat.floor_intCast_div_natCast]

private theorem root129_rdn_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : m * (b : Int) ≤ a * 1099511627776)
    (hu : a * 1099511627776 < (m + 1) * (b : Int)) :
    rdn x = N3.frac m 1099511627776 := by
  rw [root129_rdn_floor, N3.floor_mul m hd h hl hu]
  rfl

private theorem root129_rup_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : (m - 1) * (b : Int) < a * 1099511627776)
    (hu : a * 1099511627776 ≤ m * (b : Int)) :
    rup x = N3.frac m 1099511627776 := by
  have hn : -x = N3.frac (-a) b := (congrArg (fun u : Rat => -u) h).trans (N3.neg a b)
  have hnlo : (-m) * (b : Int) ≤ (-a) * 1099511627776 := by nlinarith only [hu]
  have hnhi : (-a) * 1099511627776 < (-m + 1) * (b : Int) := by nlinarith only [hl]
  rw [rup, root129_rdn_cert (-m) hd hn hnlo hnhi, N3.neg, neg_neg]

private theorem root129_pow2z_nonneg (k : Int) (h : 0 ≤ k) :
    pow2z k = (2 : Rat) ^ k.toNat := by rw [pow2z, if_pos h]

private theorem root129_pow2z_neg (k : Int) (h : k < 0) :
    pow2z k = 1 / (2 : Rat) ^ (-k).toNat := by rw [pow2z, if_neg (not_le_of_gt h)]

private theorem root129_logRed_upper (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : (4 : Rat) / 3 < q / pow2z k) : logRed q = k + 1 := by
  unfold logRed
  dsimp only
  rw [hk, if_pos hu]

private theorem root129_logRed_lower (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : q / pow2z k ≤ (4 : Rat) / 3) (hl : q / pow2z k < (2 : Rat) / 3) :
    logRed q = k - 1 := by
  unfold logRed
  dsimp only
  rw [hk, if_neg (not_lt_of_ge hu), if_pos hl]

private theorem root129_logRed_middle (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : q / pow2z k ≤ (4 : Rat) / 3) (hl : (2 : Rat) / 3 ≤ q / pow2z k) :
    logRed q = k := by
  unfold logRed
  dsimp only
  rw [hk, if_neg (not_lt_of_ge hu), if_neg (not_lt_of_ge hl)]

private theorem root129_logRed_zero : logRed (0 : Rat) = -1 := by
  change logRed (0 : Rat) = (0 : Int) - 1
  apply root129_logRed_lower
  · rfl
  · simpa only [zero_div, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat] using
      (N3.le (a := 0) (b := 1) (c := 4) (d := 3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · simpa only [zero_div, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat] using
      (N3.lt (a := 0) (b := 1) (c := 2) (d := 3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))

def q11EdgeS005G006082F04U : Rat := ((53300358209071649290021 : Rat) / 9314763485464078645000)
def q11EdgeS005G006082F04LogArgument : Rat := ((2954063441185962427439307291885538513370180441 : Rat) / 86764818790134910858443924638745036025000000)
def q11EdgeS005G006082F04AtanArgument : Rat := ((53300358209071649290021 : Rat) / 10636505815850000000000)
theorem q11EdgeS005G006082F04U_exact : q11EdgeS005G006082X + frequencyEdge 4 = q11EdgeS005G006082F04U := by
  have hBridge1 : q11EdgeS005G006082X = N3.frac (11383922524483295387521) (9314763485464078645000) := by simp only [q11EdgeS005G006082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11383922524483295387521 : Int) * 2 + (9 : Int) * 9314763485464078645000) * (9314763485464078645000 : Int) = (53300358209071649290021 : Int) * 9314763485464078645000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082X + frequencyEdge 4) = N3.frac (53300358209071649290021) (9314763485464078645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G006082F04U = N3.frac (53300358209071649290021) (9314763485464078645000) := by simp only [q11EdgeS005G006082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (53300358209071649290021 : Int) * 9314763485464078645000 = (53300358209071649290021 : Int) * 9314763485464078645000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G006082X + frequencyEdge 4) = q11EdgeS005G006082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G006082F04LogArgument_exact : q11EdgeS005G006082F04U ^ 2 + q11EdgeS005G006082Y ^ 2 = q11EdgeS005G006082F04LogArgument := by
  have hBridge1 : q11EdgeS005G006082F04U = N3.frac (53300358209071649290021) (9314763485464078645000) := by simp only [q11EdgeS005G006082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (53300358209071649290021 : Int) * (53300358209071649290021 : Int) * (86764818790134910858443924638745036025000000 : Int) = (2840928185215351553328084791885538513370180441 : Int) * 9314763485464078645000 * 9314763485464078645000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F04U * q11EdgeS005G006082F04U) = N3.frac (2840928185215351553328084791885538513370180441) (86764818790134910858443924638745036025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F04U ^ 2) = (q11EdgeS005G006082F04U * q11EdgeS005G006082F04U) := pow_two q11EdgeS005G006082F04U
  have hBridge8 : (q11EdgeS005G006082F04U ^ 2) = N3.frac (2840928185215351553328084791885538513370180441) (86764818790134910858443924638745036025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082Y = N3.frac (2127301163170000000) (1862952697092815729) := by simp only [q11EdgeS005G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3470592751605396434337756985549801441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2127301163170000000 : Int) * (2127301163170000000 : Int) * (3470592751605396434337756985549801441 : Int) = (4525410238824434964448900000000000000 : Int) * 1862952697092815729 * 1862952697092815729 := by decide +kernel
  have hBridge14 : (q11EdgeS005G006082Y * q11EdgeS005G006082Y) = N3.frac (4525410238824434964448900000000000000) (3470592751605396434337756985549801441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G006082Y ^ 2) = (q11EdgeS005G006082Y * q11EdgeS005G006082Y) := pow_two q11EdgeS005G006082Y
  have hBridge16 : (q11EdgeS005G006082Y ^ 2) = N3.frac (4525410238824434964448900000000000000) (3470592751605396434337756985549801441) := hBridge15.trans hBridge14
  have hInt17 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3470592751605396434337756985549801441 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((2840928185215351553328084791885538513370180441 : Int) * 3470592751605396434337756985549801441 + (4525410238824434964448900000000000000 : Int) * 86764818790134910858443924638745036025000000) * (86764818790134910858443924638745036025000000 : Int) = (2954063441185962427439307291885538513370180441 : Int) * 86764818790134910858443924638745036025000000 * 3470592751605396434337756985549801441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G006082F04U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = N3.frac (2954063441185962427439307291885538513370180441) (86764818790134910858443924638745036025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G006082F04LogArgument = N3.frac (2954063441185962427439307291885538513370180441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2954063441185962427439307291885538513370180441 : Int) * 86764818790134910858443924638745036025000000 = (2954063441185962427439307291885538513370180441 : Int) * 86764818790134910858443924638745036025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G006082F04U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = q11EdgeS005G006082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G006082F04AtanArgument_exact : q11EdgeS005G006082F04U / q11EdgeS005G006082Y = q11EdgeS005G006082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G006082F04U = N3.frac (53300358209071649290021) (9314763485464078645000) := by simp only [q11EdgeS005G006082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082Y = N3.frac (2127301163170000000) (1862952697092815729) := by simp only [q11EdgeS005G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2127301163170000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (53300358209071649290021 : Int) * 1862952697092815729 * (10636505815850000000000 : Int) = (53300358209071649290021 : Int) * 9314763485464078645000 * (2127301163170000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F04U / q11EdgeS005G006082Y) = N3.frac (53300358209071649290021) (10636505815850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G006082F04AtanArgument = N3.frac (53300358209071649290021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (53300358209071649290021 : Int) * 10636505815850000000000 = (53300358209071649290021 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082F04U / q11EdgeS005G006082Y) = q11EdgeS005G006082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G006082F04LogK : Int := 5
def q11EdgeS005G006082F04LogDown : Rat := ((1169838747743 : Rat) / 1099511627776)
def q11EdgeS005G006082F04LogUp : Rat := ((36557460867 : Rat) / 34359738368)
def q11EdgeS005G006082F04LogY : Rat := ((70327119967 : Rat) / 2269350375519)
theorem q11EdgeS005G006082F04LogK_exact : logRed q11EdgeS005G006082F04LogArgument = q11EdgeS005G006082F04LogK := by
  have hBridge1 : q11EdgeS005G006082F04LogArgument = N3.frac (2954063441185962427439307291885538513370180441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (86764818790134910858443924638745036025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-6392074644901449631582046338234934836210839 : Int) * 2954063441185962427439307291885538513370180441 + (217629613997212089651981165515438403424004086 : Int) * 86764818790134910858443924638745036025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G006082F04LogArgument.num = (2954063441185962427439307291885538513370180441 : Int) ∧ q11EdgeS005G006082F04LogArgument.den = (86764818790134910858443924638745036025000000 : Nat) := N3.canonical hInt2 (-6392074644901449631582046338234934836210839) (217629613997212089651981165515438403424004086) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 151 ≤ 2954063441185962427439307291885538513370180441 := by decide +kernel
  have hInt6 : (2954063441185962427439307291885538513370180441 : Nat) < 2 ^ (151 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2954063441185962427439307291885538513370180441 = 151 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 86764818790134910858443924638745036025000000 := by decide +kernel
  have hInt9 : (86764818790134910858443924638745036025000000 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 86764818790134910858443924638745036025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 6) = 64 := by decide +kernel
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5552948402568634294940411176879682305600000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (64 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2954063441185962427439307291885538513370180441 : Int) * 1 * (5552948402568634294940411176879682305600000000 : Int) = (2954063441185962427439307291885538513370180441 : Int) * 86764818790134910858443924638745036025000000 * (64 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082F04LogArgument / pow2z (6 : Int)) = N3.frac (2954063441185962427439307291885538513370180441) (5552948402568634294940411176879682305600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge30 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge38 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (5552948402568634294940411176879682305600000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (2954063441185962427439307291885538513370180441 : Int) * 3 ≤ (4 : Int) * 5552948402568634294940411176879682305600000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G006082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (5552948402568634294940411176879682305600000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (2954063441185962427439307291885538513370180441 : Int) * 3 < (2 : Int) * 5552948402568634294940411176879682305600000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G006082F04LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (151 : Int) - 145 = 6 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G006082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G006082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2954063441185962427439307291885538513370180441 : Int) - (Nat.log2 86764818790134910858443924638745036025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G006082F04LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS005G006082F04LogDown_exact : rdn (q11EdgeS005G006082F04LogArgument / pow2z q11EdgeS005G006082F04LogK) = q11EdgeS005G006082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G006082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G006082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F04LogArgument = N3.frac (2954063441185962427439307291885538513370180441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2776474201284317147470205588439841152800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2954063441185962427439307291885538513370180441 : Int) * 1 * (2776474201284317147470205588439841152800000000 : Int) = (2954063441185962427439307291885538513370180441 : Int) * 86764818790134910858443924638745036025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F04LogArgument / pow2z q11EdgeS005G006082F04LogK) = N3.frac (2954063441185962427439307291885538513370180441) (2776474201284317147470205588439841152800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2776474201284317147470205588439841152800000000 : Nat) := by decide +kernel
  have hInt17 : (1169838747743 : Int) * 2776474201284317147470205588439841152800000000 ≤ (2954063441185962427439307291885538513370180441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2954063441185962427439307291885538513370180441 : Int) * 1099511627776 < ((1169838747743 : Int)+1) * 2776474201284317147470205588439841152800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G006082F04LogArgument / pow2z q11EdgeS005G006082F04LogK)) = N3.frac (1169838747743) 1099511627776 := root129_rdn_cert (1169838747743 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082F04LogDown = N3.frac (1169838747743) (1099511627776) := by simp only [q11EdgeS005G006082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1169838747743 : Int) * 1099511627776 = (1169838747743 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G006082F04LogArgument / pow2z q11EdgeS005G006082F04LogK)) = q11EdgeS005G006082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082F04LogUp_exact : rup (q11EdgeS005G006082F04LogArgument / pow2z q11EdgeS005G006082F04LogK) = q11EdgeS005G006082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G006082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G006082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F04LogArgument = N3.frac (2954063441185962427439307291885538513370180441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2776474201284317147470205588439841152800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2954063441185962427439307291885538513370180441 : Int) * 1 * (2776474201284317147470205588439841152800000000 : Int) = (2954063441185962427439307291885538513370180441 : Int) * 86764818790134910858443924638745036025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F04LogArgument / pow2z q11EdgeS005G006082F04LogK) = N3.frac (2954063441185962427439307291885538513370180441) (2776474201284317147470205588439841152800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2776474201284317147470205588439841152800000000 : Nat) := by decide +kernel
  have hInt17 : ((1169838747744 : Int)-1) * 2776474201284317147470205588439841152800000000 < (2954063441185962427439307291885538513370180441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2954063441185962427439307291885538513370180441 : Int) * 1099511627776 ≤ (1169838747744 : Int) * 2776474201284317147470205588439841152800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G006082F04LogArgument / pow2z q11EdgeS005G006082F04LogK)) = N3.frac (1169838747744) 1099511627776 := root129_rup_cert (1169838747744 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082F04LogUp = N3.frac (36557460867) (34359738368) := by simp only [q11EdgeS005G006082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1169838747744 : Int) * 34359738368 = (36557460867 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G006082F04LogArgument / pow2z q11EdgeS005G006082F04LogK)) = q11EdgeS005G006082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082F04LogY_exact : logCoordinate q11EdgeS005G006082F04LogDown = q11EdgeS005G006082F04LogY := by
  have hBridge1 : q11EdgeS005G006082F04LogDown = N3.frac (1169838747743) (1099511627776) := by simp only [q11EdgeS005G006082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1169838747743 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (70327119967 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082F04LogDown - (1 : Rat)) = N3.frac (70327119967) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1169838747743 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2269350375519 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082F04LogDown + (1 : Rat)) = N3.frac (2269350375519) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (70327119967 : Int) * 1099511627776 * (2269350375519 : Int) = (70327119967 : Int) * 1099511627776 * (2269350375519 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G006082F04LogDown - (1 : Rat)) / (q11EdgeS005G006082F04LogDown + (1 : Rat))) = N3.frac (70327119967) (2269350375519) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G006082F04LogDown = ((q11EdgeS005G006082F04LogDown - (1 : Rat)) / (q11EdgeS005G006082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G006082F04LogDown = N3.frac (70327119967) (2269350375519) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G006082F04LogY = N3.frac (70327119967) (2269350375519) := by simp only [q11EdgeS005G006082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (70327119967 : Int) * 2269350375519 = (70327119967 : Int) * 2269350375519 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G006082F04LogDown = q11EdgeS005G006082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G006082F04LogH0 : Rat := ((465044058105571793266304144530512270094140614344593955396389368239696183836765560761562842737708030605864017617448130112936964 : Rat) / 464895147144165789652414493455607200810615941847488295528022551535733646563770800751652115631795437498289712556035198665442795)
def q11EdgeS005G006082F04LogH1 : Rat := ((30107937263177538338789168730492644989286057558753290140097874312925195189948367709881326496573461721 : Rat) / 90271759030629191451490187679690410687767899518390434499132803093697235659035677896231848280329943595)
def q11EdgeS005G006082F04LogH2 : Rat := ((3508139326217074094744017522270670017281322568601506062184776033221894505504 : Rat) / 17528663244912189631507795002463978694329352448802954655813980872992069836395)
def q11EdgeS005G006082F04LogH3 : Rat := ((97320017961044482943779478231031519935752213279805 : Rat) / 680731246301037060588881052264604338819744725440239)
def q11EdgeS005G006082F04LogH4 : Rat := ((2099776871473191287053436 : Rat) / 18883154131850163153237657)
def q11EdgeS005G006082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082F04LogP1 : Rat := ((4945903802852810081089 : Rat) / 5149951126868226314519361)
def q11EdgeS005G006082F04LogP2 : Rat := ((24461964427073888449611311835163026755425921 : Rat) / 26521996609131314048917443594724844369600443848321)
def q11EdgeS005G006082F04LogP3 : Rat := ((120986522885114906484505588863447974656165833052081098258742507969 : Rat) / 136586986323991088037723077941277756059709239860802244071277773036301842881)
def q11EdgeS005G006082F04LogP4 : Rat := ((598387703631428351580921643680110059841840999049442768869226667669134773062214118698241 : Rat) / 703416304134772920401222241659925278086503113130315074019216647483355083057420866723884532054519041)
def q11EdgeS005G006082F04LogP5 : Rat := ((2959568018971041756831251980422165005042398740388282441446115476064194031430448072645365888021209578331664449 : Rat) / 3622559588136356802486346702251484681641163183227181523594980921057664778418993252610276225702302110376283474462611937652801)
def q11EdgeS005G006082F04LogP6 : Rat := ((14637738719830432995259553853376080484623767479689563247071787519432033889683923771573917578741504955812838249546225354088028504961 : Rat) / 18656004833070128516836724165152053509307633419207371718232046153193264373815468959222473584015758654756784856467315673615007962024991822556810380161)
theorem q11EdgeS005G006082F04LogH6_exact : hsum (q11EdgeS005G006082F04LogY ^ 2) 6 0 = q11EdgeS005G006082F04LogH6 := by
  have hBridge1 : q11EdgeS005G006082F04LogY = N3.frac (70327119967) (2269350375519) := by simp only [q11EdgeS005G006082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (70327119967 : Int) * (70327119967 : Int) * (5149951126868226314519361 : Int) = (4945903802852810081089 : Int) * 2269350375519 * 2269350375519 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogY) = N3.frac (4945903802852810081089) (5149951126868226314519361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F04LogY ^ 2) = (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogY) := pow_two q11EdgeS005G006082F04LogY
  have hBridge8 : (q11EdgeS005G006082F04LogY ^ 2) = N3.frac (4945903802852810081089) (5149951126868226314519361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G006082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G006082F04LogH5_exact : hsum (q11EdgeS005G006082F04LogY ^ 2) 5 1 = q11EdgeS005G006082F04LogH5 := by
  have hBridge1 : q11EdgeS005G006082F04LogY = N3.frac (70327119967) (2269350375519) := by simp only [q11EdgeS005G006082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (70327119967 : Int) * (70327119967 : Int) * (5149951126868226314519361 : Int) = (4945903802852810081089 : Int) * 2269350375519 * 2269350375519 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogY) = N3.frac (4945903802852810081089) (5149951126868226314519361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F04LogY ^ 2) = (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogY) := pow_two q11EdgeS005G006082F04LogY
  have hBridge8 : (q11EdgeS005G006082F04LogY ^ 2) = N3.frac (4945903802852810081089) (5149951126868226314519361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4945903802852810081089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5149951126868226314519361 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F04LogY ^ 2) * q11EdgeS005G006082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082F04LogY ^ 2) * q11EdgeS005G006082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082F04LogY ^ 2) * q11EdgeS005G006082F04LogH6)) = q11EdgeS005G006082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F04LogY ^ 2) 5 0 q11EdgeS005G006082F04LogH6 q11EdgeS005G006082F04LogH5 q11EdgeS005G006082F04LogH6_exact hBridge32
theorem q11EdgeS005G006082F04LogH4_exact : hsum (q11EdgeS005G006082F04LogY ^ 2) 4 2 = q11EdgeS005G006082F04LogH4 := by
  have hBridge1 : q11EdgeS005G006082F04LogY = N3.frac (70327119967) (2269350375519) := by simp only [q11EdgeS005G006082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (70327119967 : Int) * (70327119967 : Int) * (5149951126868226314519361 : Int) = (4945903802852810081089 : Int) * 2269350375519 * 2269350375519 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogY) = N3.frac (4945903802852810081089) (5149951126868226314519361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F04LogY ^ 2) = (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogY) := pow_two q11EdgeS005G006082F04LogY
  have hBridge8 : (q11EdgeS005G006082F04LogY ^ 2) = N3.frac (4945903802852810081089) (5149951126868226314519361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F04LogH4 = N3.frac (2099776871473191287053436) (18883154131850163153237657) := by simp only [q11EdgeS005G006082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (56649462395550489459712971 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4945903802852810081089 : Int) * (1 : Int) * (56649462395550489459712971 : Int) = (4945903802852810081089 : Int) * 5149951126868226314519361 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F04LogY ^ 2) * q11EdgeS005G006082F04LogH5) = N3.frac (4945903802852810081089) (56649462395550489459712971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (56649462395550489459712971 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (18883154131850163153237657 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 56649462395550489459712971 + (4945903802852810081089 : Int) * 9) * (18883154131850163153237657 : Int) = (2099776871473191287053436 : Int) * 9 * 56649462395550489459712971 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082F04LogY ^ 2) * q11EdgeS005G006082F04LogH5)) = N3.frac (2099776871473191287053436) (18883154131850163153237657) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18883154131850163153237657 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18883154131850163153237657 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2099776871473191287053436 : Int) * 18883154131850163153237657 = (2099776871473191287053436 : Int) * 18883154131850163153237657 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082F04LogY ^ 2) * q11EdgeS005G006082F04LogH5)) = q11EdgeS005G006082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F04LogY ^ 2) 4 1 q11EdgeS005G006082F04LogH5 q11EdgeS005G006082F04LogH4 q11EdgeS005G006082F04LogH5_exact hBridge32
theorem q11EdgeS005G006082F04LogH3_exact : hsum (q11EdgeS005G006082F04LogY ^ 2) 3 3 = q11EdgeS005G006082F04LogH3 := by
  have hBridge1 : q11EdgeS005G006082F04LogY = N3.frac (70327119967) (2269350375519) := by simp only [q11EdgeS005G006082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (70327119967 : Int) * (70327119967 : Int) * (5149951126868226314519361 : Int) = (4945903802852810081089 : Int) * 2269350375519 * 2269350375519 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogY) = N3.frac (4945903802852810081089) (5149951126868226314519361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F04LogY ^ 2) = (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogY) := pow_two q11EdgeS005G006082F04LogY
  have hBridge8 : (q11EdgeS005G006082F04LogY ^ 2) = N3.frac (4945903802852810081089) (5149951126868226314519361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F04LogH3 = N3.frac (97320017961044482943779478231031519935752213279805) (680731246301037060588881052264604338819744725440239) := by simp only [q11EdgeS005G006082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F04LogH4 = N3.frac (2099776871473191287053436) (18883154131850163153237657) := by simp only [q11EdgeS005G006082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18883154131850163153237657 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (97247320900148151512697293180657762688534960777177 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4945903802852810081089 : Int) * (2099776871473191287053436 : Int) * (97247320900148151512697293180657762688534960777177 : Int) = (10385294413761633011740721481965321031036071804 : Int) * 5149951126868226314519361 * 18883154131850163153237657 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F04LogY ^ 2) * q11EdgeS005G006082F04LogH4) = N3.frac (10385294413761633011740721481965321031036071804) (97247320900148151512697293180657762688534960777177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (97247320900148151512697293180657762688534960777177 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (680731246301037060588881052264604338819744725440239 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 97247320900148151512697293180657762688534960777177 + (10385294413761633011740721481965321031036071804 : Int) * 7) * (680731246301037060588881052264604338819744725440239 : Int) = (97320017961044482943779478231031519935752213279805 : Int) * 7 * 97247320900148151512697293180657762688534960777177 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082F04LogY ^ 2) * q11EdgeS005G006082F04LogH4)) = N3.frac (97320017961044482943779478231031519935752213279805) (680731246301037060588881052264604338819744725440239) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (680731246301037060588881052264604338819744725440239 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (680731246301037060588881052264604338819744725440239 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (97320017961044482943779478231031519935752213279805 : Int) * 680731246301037060588881052264604338819744725440239 = (97320017961044482943779478231031519935752213279805 : Int) * 680731246301037060588881052264604338819744725440239 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082F04LogY ^ 2) * q11EdgeS005G006082F04LogH4)) = q11EdgeS005G006082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F04LogY ^ 2) 3 2 q11EdgeS005G006082F04LogH4 q11EdgeS005G006082F04LogH3 q11EdgeS005G006082F04LogH4_exact hBridge32
theorem q11EdgeS005G006082F04LogH2_exact : hsum (q11EdgeS005G006082F04LogY ^ 2) 2 4 = q11EdgeS005G006082F04LogH2 := by
  have hBridge1 : q11EdgeS005G006082F04LogY = N3.frac (70327119967) (2269350375519) := by simp only [q11EdgeS005G006082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (70327119967 : Int) * (70327119967 : Int) * (5149951126868226314519361 : Int) = (4945903802852810081089 : Int) * 2269350375519 * 2269350375519 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogY) = N3.frac (4945903802852810081089) (5149951126868226314519361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F04LogY ^ 2) = (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogY) := pow_two q11EdgeS005G006082F04LogY
  have hBridge8 : (q11EdgeS005G006082F04LogY ^ 2) = N3.frac (4945903802852810081089) (5149951126868226314519361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F04LogH2 = N3.frac (3508139326217074094744017522270670017281322568601506062184776033221894505504) (17528663244912189631507795002463978694329352448802954655813980872992069836395) := by simp only [q11EdgeS005G006082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F04LogH3 = N3.frac (97320017961044482943779478231031519935752213279805) (680731246301037060588881052264604338819744725440239) := by simp only [q11EdgeS005G006082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (680731246301037060588881052264604338819744725440239 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3505732648982437926301559000492795738865870489760590931162796174598413967279 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4945903802852810081089 : Int) * (97320017961044482943779478231031519935752213279805 : Int) * (3505732648982437926301559000492795738865870489760590931162796174598413967279 : Int) = (481335446927233688491704355574855683090415768183026204395971724696107645 : Int) * 5149951126868226314519361 * 680731246301037060588881052264604338819744725440239 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F04LogY ^ 2) * q11EdgeS005G006082F04LogH3) = N3.frac (481335446927233688491704355574855683090415768183026204395971724696107645) (3505732648982437926301559000492795738865870489760590931162796174598413967279) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3505732648982437926301559000492795738865870489760590931162796174598413967279 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17528663244912189631507795002463978694329352448802954655813980872992069836395 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3505732648982437926301559000492795738865870489760590931162796174598413967279 + (481335446927233688491704355574855683090415768183026204395971724696107645 : Int) * 5) * (17528663244912189631507795002463978694329352448802954655813980872992069836395 : Int) = (3508139326217074094744017522270670017281322568601506062184776033221894505504 : Int) * 5 * 3505732648982437926301559000492795738865870489760590931162796174598413967279 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082F04LogY ^ 2) * q11EdgeS005G006082F04LogH3)) = N3.frac (3508139326217074094744017522270670017281322568601506062184776033221894505504) (17528663244912189631507795002463978694329352448802954655813980872992069836395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17528663244912189631507795002463978694329352448802954655813980872992069836395 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17528663244912189631507795002463978694329352448802954655813980872992069836395 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3508139326217074094744017522270670017281322568601506062184776033221894505504 : Int) * 17528663244912189631507795002463978694329352448802954655813980872992069836395 = (3508139326217074094744017522270670017281322568601506062184776033221894505504 : Int) * 17528663244912189631507795002463978694329352448802954655813980872992069836395 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082F04LogY ^ 2) * q11EdgeS005G006082F04LogH3)) = q11EdgeS005G006082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F04LogY ^ 2) 2 3 q11EdgeS005G006082F04LogH3 q11EdgeS005G006082F04LogH2 q11EdgeS005G006082F04LogH3_exact hBridge32
theorem q11EdgeS005G006082F04LogH1_exact : hsum (q11EdgeS005G006082F04LogY ^ 2) 1 5 = q11EdgeS005G006082F04LogH1 := by
  have hBridge1 : q11EdgeS005G006082F04LogY = N3.frac (70327119967) (2269350375519) := by simp only [q11EdgeS005G006082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (70327119967 : Int) * (70327119967 : Int) * (5149951126868226314519361 : Int) = (4945903802852810081089 : Int) * 2269350375519 * 2269350375519 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogY) = N3.frac (4945903802852810081089) (5149951126868226314519361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F04LogY ^ 2) = (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogY) := pow_two q11EdgeS005G006082F04LogY
  have hBridge8 : (q11EdgeS005G006082F04LogY ^ 2) = N3.frac (4945903802852810081089) (5149951126868226314519361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F04LogH1 = N3.frac (30107937263177538338789168730492644989286057558753290140097874312925195189948367709881326496573461721) (90271759030629191451490187679690410687767899518390434499132803093697235659035677896231848280329943595) := by simp only [q11EdgeS005G006082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F04LogH2 = N3.frac (3508139326217074094744017522270670017281322568601506062184776033221894505504) (17528663244912189631507795002463978694329352448802954655813980872992069836395) := by simp only [q11EdgeS005G006082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17528663244912189631507795002463978694329352448802954655813980872992069836395 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (90271759030629191451490187679690410687767899518390434499132803093697235659035677896231848280329943595 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4945903802852810081089 : Int) * (3508139326217074094744017522270670017281322568601506062184776033221894505504 : Int) * (90271759030629191451490187679690410687767899518390434499132803093697235659035677896231848280329943595 : Int) = (17350919634474521625772837262508093363424385956478640386939948359449970269808411137377069796813856 : Int) * 5149951126868226314519361 * 17528663244912189631507795002463978694329352448802954655813980872992069836395 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F04LogY ^ 2) * q11EdgeS005G006082F04LogH2) = N3.frac (17350919634474521625772837262508093363424385956478640386939948359449970269808411137377069796813856) (90271759030629191451490187679690410687767899518390434499132803093697235659035677896231848280329943595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (90271759030629191451490187679690410687767899518390434499132803093697235659035677896231848280329943595 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (90271759030629191451490187679690410687767899518390434499132803093697235659035677896231848280329943595 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 90271759030629191451490187679690410687767899518390434499132803093697235659035677896231848280329943595 + (17350919634474521625772837262508093363424385956478640386939948359449970269808411137377069796813856 : Int) * 3) * (90271759030629191451490187679690410687767899518390434499132803093697235659035677896231848280329943595 : Int) = (30107937263177538338789168730492644989286057558753290140097874312925195189948367709881326496573461721 : Int) * 3 * 90271759030629191451490187679690410687767899518390434499132803093697235659035677896231848280329943595 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082F04LogY ^ 2) * q11EdgeS005G006082F04LogH2)) = N3.frac (30107937263177538338789168730492644989286057558753290140097874312925195189948367709881326496573461721) (90271759030629191451490187679690410687767899518390434499132803093697235659035677896231848280329943595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90271759030629191451490187679690410687767899518390434499132803093697235659035677896231848280329943595 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (90271759030629191451490187679690410687767899518390434499132803093697235659035677896231848280329943595 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (30107937263177538338789168730492644989286057558753290140097874312925195189948367709881326496573461721 : Int) * 90271759030629191451490187679690410687767899518390434499132803093697235659035677896231848280329943595 = (30107937263177538338789168730492644989286057558753290140097874312925195189948367709881326496573461721 : Int) * 90271759030629191451490187679690410687767899518390434499132803093697235659035677896231848280329943595 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082F04LogY ^ 2) * q11EdgeS005G006082F04LogH2)) = q11EdgeS005G006082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F04LogY ^ 2) 1 4 q11EdgeS005G006082F04LogH2 q11EdgeS005G006082F04LogH1 q11EdgeS005G006082F04LogH2_exact hBridge32
theorem q11EdgeS005G006082F04LogH0_exact : hsum (q11EdgeS005G006082F04LogY ^ 2) 0 6 = q11EdgeS005G006082F04LogH0 := by
  have hBridge1 : q11EdgeS005G006082F04LogY = N3.frac (70327119967) (2269350375519) := by simp only [q11EdgeS005G006082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (70327119967 : Int) * (70327119967 : Int) * (5149951126868226314519361 : Int) = (4945903802852810081089 : Int) * 2269350375519 * 2269350375519 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogY) = N3.frac (4945903802852810081089) (5149951126868226314519361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F04LogY ^ 2) = (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogY) := pow_two q11EdgeS005G006082F04LogY
  have hBridge8 : (q11EdgeS005G006082F04LogY ^ 2) = N3.frac (4945903802852810081089) (5149951126868226314519361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F04LogH0 = N3.frac (465044058105571793266304144530512270094140614344593955396389368239696183836765560761562842737708030605864017617448130112936964) (464895147144165789652414493455607200810615941847488295528022551535733646563770800751652115631795437498289712556035198665442795) := by simp only [q11EdgeS005G006082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F04LogH1 = N3.frac (30107937263177538338789168730492644989286057558753290140097874312925195189948367709881326496573461721) (90271759030629191451490187679690410687767899518390434499132803093697235659035677896231848280329943595) := by simp only [q11EdgeS005G006082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (90271759030629191451490187679690410687767899518390434499132803093697235659035677896231848280329943595 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (464895147144165789652414493455607200810615941847488295528022551535733646563770800751652115631795437498289712556035198665442795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4945903802852810081089 : Int) * (30107937263177538338789168730492644989286057558753290140097874312925195189948367709881326496573461721 : Int) * (464895147144165789652414493455607200810615941847488295528022551535733646563770800751652115631795437498289712556035198665442795 : Int) = (148910961406003613889651074905069283524672497105659868366816703962537272994760009910727105912593107574305061412931447494169 : Int) * 5149951126868226314519361 * 90271759030629191451490187679690410687767899518390434499132803093697235659035677896231848280329943595 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F04LogY ^ 2) * q11EdgeS005G006082F04LogH1) = N3.frac (148910961406003613889651074905069283524672497105659868366816703962537272994760009910727105912593107574305061412931447494169) (464895147144165789652414493455607200810615941847488295528022551535733646563770800751652115631795437498289712556035198665442795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (464895147144165789652414493455607200810615941847488295528022551535733646563770800751652115631795437498289712556035198665442795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (464895147144165789652414493455607200810615941847488295528022551535733646563770800751652115631795437498289712556035198665442795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 464895147144165789652414493455607200810615941847488295528022551535733646563770800751652115631795437498289712556035198665442795 + (148910961406003613889651074905069283524672497105659868366816703962537272994760009910727105912593107574305061412931447494169 : Int) * 1) * (464895147144165789652414493455607200810615941847488295528022551535733646563770800751652115631795437498289712556035198665442795 : Int) = (465044058105571793266304144530512270094140614344593955396389368239696183836765560761562842737708030605864017617448130112936964 : Int) * 1 * 464895147144165789652414493455607200810615941847488295528022551535733646563770800751652115631795437498289712556035198665442795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082F04LogY ^ 2) * q11EdgeS005G006082F04LogH1)) = N3.frac (465044058105571793266304144530512270094140614344593955396389368239696183836765560761562842737708030605864017617448130112936964) (464895147144165789652414493455607200810615941847488295528022551535733646563770800751652115631795437498289712556035198665442795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (464895147144165789652414493455607200810615941847488295528022551535733646563770800751652115631795437498289712556035198665442795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (464895147144165789652414493455607200810615941847488295528022551535733646563770800751652115631795437498289712556035198665442795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (465044058105571793266304144530512270094140614344593955396389368239696183836765560761562842737708030605864017617448130112936964 : Int) * 464895147144165789652414493455607200810615941847488295528022551535733646563770800751652115631795437498289712556035198665442795 = (465044058105571793266304144530512270094140614344593955396389368239696183836765560761562842737708030605864017617448130112936964 : Int) * 464895147144165789652414493455607200810615941847488295528022551535733646563770800751652115631795437498289712556035198665442795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082F04LogY ^ 2) * q11EdgeS005G006082F04LogH1)) = q11EdgeS005G006082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F04LogY ^ 2) 0 5 q11EdgeS005G006082F04LogH1 q11EdgeS005G006082F04LogH0 q11EdgeS005G006082F04LogH1_exact hBridge32
theorem q11EdgeS005G006082F04LogP0_exact : (q11EdgeS005G006082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G006082F04LogP0 := by
  have hBridge1 : q11EdgeS005G006082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G006082F04LogP1_exact : (q11EdgeS005G006082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G006082F04LogP1 := by
  have hBridge1 : q11EdgeS005G006082F04LogP1 = N3.frac (4945903802852810081089) (5149951126868226314519361) := by simp only [q11EdgeS005G006082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F04LogY = N3.frac (70327119967) (2269350375519) := by simp only [q11EdgeS005G006082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (70327119967 : Int) * (70327119967 : Int) * (5149951126868226314519361 : Int) = (4945903802852810081089 : Int) * 2269350375519 * 2269350375519 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogY) = N3.frac (4945903802852810081089) (5149951126868226314519361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F04LogY ^ 2) = (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogY) := pow_two q11EdgeS005G006082F04LogY
  have hBridge10 : (q11EdgeS005G006082F04LogY ^ 2) = N3.frac (4945903802852810081089) (5149951126868226314519361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (4945903802852810081089 : Int) * (5149951126868226314519361 : Int) = (4945903802852810081089 : Int) * 1 * 5149951126868226314519361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F04LogP0 * (q11EdgeS005G006082F04LogY ^ 2)) = N3.frac (4945903802852810081089) (5149951126868226314519361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4945903802852810081089 : Int) * 5149951126868226314519361 = (4945903802852810081089 : Int) * 5149951126868226314519361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F04LogP0 * (q11EdgeS005G006082F04LogY ^ 2)) = q11EdgeS005G006082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F04LogY ^ 2) 0 q11EdgeS005G006082F04LogP0 q11EdgeS005G006082F04LogP1 q11EdgeS005G006082F04LogP0_exact hBridge19
theorem q11EdgeS005G006082F04LogP2_exact : (q11EdgeS005G006082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G006082F04LogP2 := by
  have hBridge1 : q11EdgeS005G006082F04LogP2 = N3.frac (24461964427073888449611311835163026755425921) (26521996609131314048917443594724844369600443848321) := by simp only [q11EdgeS005G006082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F04LogP1 = N3.frac (4945903802852810081089) (5149951126868226314519361) := by simp only [q11EdgeS005G006082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F04LogY = N3.frac (70327119967) (2269350375519) := by simp only [q11EdgeS005G006082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (70327119967 : Int) * (70327119967 : Int) * (5149951126868226314519361 : Int) = (4945903802852810081089 : Int) * 2269350375519 * 2269350375519 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogY) = N3.frac (4945903802852810081089) (5149951126868226314519361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F04LogY ^ 2) = (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogY) := pow_two q11EdgeS005G006082F04LogY
  have hBridge10 : (q11EdgeS005G006082F04LogY ^ 2) = N3.frac (4945903802852810081089) (5149951126868226314519361) := hBridge9.trans hBridge8
  have hInt11 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (26521996609131314048917443594724844369600443848321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4945903802852810081089 : Int) * (4945903802852810081089 : Int) * (26521996609131314048917443594724844369600443848321 : Int) = (24461964427073888449611311835163026755425921 : Int) * 5149951126868226314519361 * 5149951126868226314519361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F04LogP1 * (q11EdgeS005G006082F04LogY ^ 2)) = N3.frac (24461964427073888449611311835163026755425921) (26521996609131314048917443594724844369600443848321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26521996609131314048917443594724844369600443848321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (26521996609131314048917443594724844369600443848321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24461964427073888449611311835163026755425921 : Int) * 26521996609131314048917443594724844369600443848321 = (24461964427073888449611311835163026755425921 : Int) * 26521996609131314048917443594724844369600443848321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F04LogP1 * (q11EdgeS005G006082F04LogY ^ 2)) = q11EdgeS005G006082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F04LogY ^ 2) 1 q11EdgeS005G006082F04LogP1 q11EdgeS005G006082F04LogP2 q11EdgeS005G006082F04LogP1_exact hBridge19
theorem q11EdgeS005G006082F04LogP3_exact : (q11EdgeS005G006082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G006082F04LogP3 := by
  have hBridge1 : q11EdgeS005G006082F04LogP3 = N3.frac (120986522885114906484505588863447974656165833052081098258742507969) (136586986323991088037723077941277756059709239860802244071277773036301842881) := by simp only [q11EdgeS005G006082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F04LogP2 = N3.frac (24461964427073888449611311835163026755425921) (26521996609131314048917443594724844369600443848321) := by simp only [q11EdgeS005G006082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F04LogY = N3.frac (70327119967) (2269350375519) := by simp only [q11EdgeS005G006082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (70327119967 : Int) * (70327119967 : Int) * (5149951126868226314519361 : Int) = (4945903802852810081089 : Int) * 2269350375519 * 2269350375519 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogY) = N3.frac (4945903802852810081089) (5149951126868226314519361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F04LogY ^ 2) = (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogY) := pow_two q11EdgeS005G006082F04LogY
  have hBridge10 : (q11EdgeS005G006082F04LogY ^ 2) = N3.frac (4945903802852810081089) (5149951126868226314519361) := hBridge9.trans hBridge8
  have hInt11 : (26521996609131314048917443594724844369600443848321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (136586986323991088037723077941277756059709239860802244071277773036301842881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24461964427073888449611311835163026755425921 : Int) * (4945903802852810081089 : Int) * (136586986323991088037723077941277756059709239860802244071277773036301842881 : Int) = (120986522885114906484505588863447974656165833052081098258742507969 : Int) * 26521996609131314048917443594724844369600443848321 * 5149951126868226314519361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F04LogP2 * (q11EdgeS005G006082F04LogY ^ 2)) = N3.frac (120986522885114906484505588863447974656165833052081098258742507969) (136586986323991088037723077941277756059709239860802244071277773036301842881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (136586986323991088037723077941277756059709239860802244071277773036301842881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (136586986323991088037723077941277756059709239860802244071277773036301842881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (120986522885114906484505588863447974656165833052081098258742507969 : Int) * 136586986323991088037723077941277756059709239860802244071277773036301842881 = (120986522885114906484505588863447974656165833052081098258742507969 : Int) * 136586986323991088037723077941277756059709239860802244071277773036301842881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F04LogP2 * (q11EdgeS005G006082F04LogY ^ 2)) = q11EdgeS005G006082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F04LogY ^ 2) 2 q11EdgeS005G006082F04LogP2 q11EdgeS005G006082F04LogP3 q11EdgeS005G006082F04LogP2_exact hBridge19
theorem q11EdgeS005G006082F04LogP4_exact : (q11EdgeS005G006082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G006082F04LogP4 := by
  have hBridge1 : q11EdgeS005G006082F04LogP4 = N3.frac (598387703631428351580921643680110059841840999049442768869226667669134773062214118698241) (703416304134772920401222241659925278086503113130315074019216647483355083057420866723884532054519041) := by simp only [q11EdgeS005G006082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F04LogP3 = N3.frac (120986522885114906484505588863447974656165833052081098258742507969) (136586986323991088037723077941277756059709239860802244071277773036301842881) := by simp only [q11EdgeS005G006082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F04LogY = N3.frac (70327119967) (2269350375519) := by simp only [q11EdgeS005G006082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (70327119967 : Int) * (70327119967 : Int) * (5149951126868226314519361 : Int) = (4945903802852810081089 : Int) * 2269350375519 * 2269350375519 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogY) = N3.frac (4945903802852810081089) (5149951126868226314519361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F04LogY ^ 2) = (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogY) := pow_two q11EdgeS005G006082F04LogY
  have hBridge10 : (q11EdgeS005G006082F04LogY ^ 2) = N3.frac (4945903802852810081089) (5149951126868226314519361) := hBridge9.trans hBridge8
  have hInt11 : (136586986323991088037723077941277756059709239860802244071277773036301842881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (703416304134772920401222241659925278086503113130315074019216647483355083057420866723884532054519041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (120986522885114906484505588863447974656165833052081098258742507969 : Int) * (4945903802852810081089 : Int) * (703416304134772920401222241659925278086503113130315074019216647483355083057420866723884532054519041 : Int) = (598387703631428351580921643680110059841840999049442768869226667669134773062214118698241 : Int) * 136586986323991088037723077941277756059709239860802244071277773036301842881 * 5149951126868226314519361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F04LogP3 * (q11EdgeS005G006082F04LogY ^ 2)) = N3.frac (598387703631428351580921643680110059841840999049442768869226667669134773062214118698241) (703416304134772920401222241659925278086503113130315074019216647483355083057420866723884532054519041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (703416304134772920401222241659925278086503113130315074019216647483355083057420866723884532054519041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (703416304134772920401222241659925278086503113130315074019216647483355083057420866723884532054519041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (598387703631428351580921643680110059841840999049442768869226667669134773062214118698241 : Int) * 703416304134772920401222241659925278086503113130315074019216647483355083057420866723884532054519041 = (598387703631428351580921643680110059841840999049442768869226667669134773062214118698241 : Int) * 703416304134772920401222241659925278086503113130315074019216647483355083057420866723884532054519041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F04LogP3 * (q11EdgeS005G006082F04LogY ^ 2)) = q11EdgeS005G006082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F04LogY ^ 2) 3 q11EdgeS005G006082F04LogP3 q11EdgeS005G006082F04LogP4 q11EdgeS005G006082F04LogP3_exact hBridge19
theorem q11EdgeS005G006082F04LogP5_exact : (q11EdgeS005G006082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G006082F04LogP5 := by
  have hBridge1 : q11EdgeS005G006082F04LogP5 = N3.frac (2959568018971041756831251980422165005042398740388282441446115476064194031430448072645365888021209578331664449) (3622559588136356802486346702251484681641163183227181523594980921057664778418993252610276225702302110376283474462611937652801) := by simp only [q11EdgeS005G006082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F04LogP4 = N3.frac (598387703631428351580921643680110059841840999049442768869226667669134773062214118698241) (703416304134772920401222241659925278086503113130315074019216647483355083057420866723884532054519041) := by simp only [q11EdgeS005G006082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F04LogY = N3.frac (70327119967) (2269350375519) := by simp only [q11EdgeS005G006082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (70327119967 : Int) * (70327119967 : Int) * (5149951126868226314519361 : Int) = (4945903802852810081089 : Int) * 2269350375519 * 2269350375519 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogY) = N3.frac (4945903802852810081089) (5149951126868226314519361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F04LogY ^ 2) = (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogY) := pow_two q11EdgeS005G006082F04LogY
  have hBridge10 : (q11EdgeS005G006082F04LogY ^ 2) = N3.frac (4945903802852810081089) (5149951126868226314519361) := hBridge9.trans hBridge8
  have hInt11 : (703416304134772920401222241659925278086503113130315074019216647483355083057420866723884532054519041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3622559588136356802486346702251484681641163183227181523594980921057664778418993252610276225702302110376283474462611937652801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (598387703631428351580921643680110059841840999049442768869226667669134773062214118698241 : Int) * (4945903802852810081089 : Int) * (3622559588136356802486346702251484681641163183227181523594980921057664778418993252610276225702302110376283474462611937652801 : Int) = (2959568018971041756831251980422165005042398740388282441446115476064194031430448072645365888021209578331664449 : Int) * 703416304134772920401222241659925278086503113130315074019216647483355083057420866723884532054519041 * 5149951126868226314519361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F04LogP4 * (q11EdgeS005G006082F04LogY ^ 2)) = N3.frac (2959568018971041756831251980422165005042398740388282441446115476064194031430448072645365888021209578331664449) (3622559588136356802486346702251484681641163183227181523594980921057664778418993252610276225702302110376283474462611937652801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3622559588136356802486346702251484681641163183227181523594980921057664778418993252610276225702302110376283474462611937652801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3622559588136356802486346702251484681641163183227181523594980921057664778418993252610276225702302110376283474462611937652801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2959568018971041756831251980422165005042398740388282441446115476064194031430448072645365888021209578331664449 : Int) * 3622559588136356802486346702251484681641163183227181523594980921057664778418993252610276225702302110376283474462611937652801 = (2959568018971041756831251980422165005042398740388282441446115476064194031430448072645365888021209578331664449 : Int) * 3622559588136356802486346702251484681641163183227181523594980921057664778418993252610276225702302110376283474462611937652801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F04LogP4 * (q11EdgeS005G006082F04LogY ^ 2)) = q11EdgeS005G006082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F04LogY ^ 2) 4 q11EdgeS005G006082F04LogP4 q11EdgeS005G006082F04LogP5 q11EdgeS005G006082F04LogP4_exact hBridge19
theorem q11EdgeS005G006082F04LogP6_exact : (q11EdgeS005G006082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G006082F04LogP6 := by
  have hBridge1 : q11EdgeS005G006082F04LogP6 = N3.frac (14637738719830432995259553853376080484623767479689563247071787519432033889683923771573917578741504955812838249546225354088028504961) (18656004833070128516836724165152053509307633419207371718232046153193264373815468959222473584015758654756784856467315673615007962024991822556810380161) := by simp only [q11EdgeS005G006082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F04LogP5 = N3.frac (2959568018971041756831251980422165005042398740388282441446115476064194031430448072645365888021209578331664449) (3622559588136356802486346702251484681641163183227181523594980921057664778418993252610276225702302110376283474462611937652801) := by simp only [q11EdgeS005G006082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F04LogY = N3.frac (70327119967) (2269350375519) := by simp only [q11EdgeS005G006082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (70327119967 : Int) * (70327119967 : Int) * (5149951126868226314519361 : Int) = (4945903802852810081089 : Int) * 2269350375519 * 2269350375519 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogY) = N3.frac (4945903802852810081089) (5149951126868226314519361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F04LogY ^ 2) = (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogY) := pow_two q11EdgeS005G006082F04LogY
  have hBridge10 : (q11EdgeS005G006082F04LogY ^ 2) = N3.frac (4945903802852810081089) (5149951126868226314519361) := hBridge9.trans hBridge8
  have hInt11 : (3622559588136356802486346702251484681641163183227181523594980921057664778418993252610276225702302110376283474462611937652801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18656004833070128516836724165152053509307633419207371718232046153193264373815468959222473584015758654756784856467315673615007962024991822556810380161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2959568018971041756831251980422165005042398740388282441446115476064194031430448072645365888021209578331664449 : Int) * (4945903802852810081089 : Int) * (18656004833070128516836724165152053509307633419207371718232046153193264373815468959222473584015758654756784856467315673615007962024991822556810380161 : Int) = (14637738719830432995259553853376080484623767479689563247071787519432033889683923771573917578741504955812838249546225354088028504961 : Int) * 3622559588136356802486346702251484681641163183227181523594980921057664778418993252610276225702302110376283474462611937652801 * 5149951126868226314519361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F04LogP5 * (q11EdgeS005G006082F04LogY ^ 2)) = N3.frac (14637738719830432995259553853376080484623767479689563247071787519432033889683923771573917578741504955812838249546225354088028504961) (18656004833070128516836724165152053509307633419207371718232046153193264373815468959222473584015758654756784856467315673615007962024991822556810380161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18656004833070128516836724165152053509307633419207371718232046153193264373815468959222473584015758654756784856467315673615007962024991822556810380161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18656004833070128516836724165152053509307633419207371718232046153193264373815468959222473584015758654756784856467315673615007962024991822556810380161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14637738719830432995259553853376080484623767479689563247071787519432033889683923771573917578741504955812838249546225354088028504961 : Int) * 18656004833070128516836724165152053509307633419207371718232046153193264373815468959222473584015758654756784856467315673615007962024991822556810380161 = (14637738719830432995259553853376080484623767479689563247071787519432033889683923771573917578741504955812838249546225354088028504961 : Int) * 18656004833070128516836724165152053509307633419207371718232046153193264373815468959222473584015758654756784856467315673615007962024991822556810380161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F04LogP5 * (q11EdgeS005G006082F04LogY ^ 2)) = q11EdgeS005G006082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F04LogY ^ 2) 5 q11EdgeS005G006082F04LogP5 q11EdgeS005G006082F04LogP6 q11EdgeS005G006082F04LogP5_exact hBridge19
def q11EdgeS005G006082F04LogPositive : QI := ⟨((3878786436383 : Rat) / 1099511627776), ((3878786436385 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G006082F04LogPositive_exact : logPos q11EdgeS005G006082F04LogArgument q11EdgeS005G006082F04LogK = q11EdgeS005G006082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G006082F04LogArgument q11EdgeS005G006082F04LogK q11EdgeS005G006082F04LogDown q11EdgeS005G006082F04LogUp q11EdgeS005G006082F04LogY q11EdgeS005G006082F04LogH0 q11EdgeS005G006082F04LogP6 q11EdgeS005G006082F04LogPositive
    q11EdgeS005G006082F04LogDown_exact q11EdgeS005G006082F04LogUp_exact q11EdgeS005G006082F04LogY_exact q11EdgeS005G006082F04LogH0_exact q11EdgeS005G006082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F04LogDown = N3.frac (1169838747743) (1099511627776) := by simp only [q11EdgeS005G006082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082F04LogUp = N3.frac (36557460867) (34359738368) := by simp only [q11EdgeS005G006082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082F04LogY = N3.frac (70327119967) (2269350375519) := by simp only [q11EdgeS005G006082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G006082F04LogH0 = N3.frac (465044058105571793266304144530512270094140614344593955396389368239696183836765560761562842737708030605864017617448130112936964) (464895147144165789652414493455607200810615941847488295528022551535733646563770800751652115631795437498289712556035198665442795) := by simp only [q11EdgeS005G006082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082F04LogP6 = N3.frac (14637738719830432995259553853376080484623767479689563247071787519432033889683923771573917578741504955812838249546225354088028504961) (18656004833070128516836724165152053509307633419207371718232046153193264373815468959222473584015758654756784856467315673615007962024991822556810380161) := by simp only [q11EdgeS005G006082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1169838747743 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G006082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2269350375519 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2269350375519 ≤ (70327119967 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G006082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (464895147144165789652414493455607200810615941847488295528022551535733646563770800751652115631795437498289712556035198665442795 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1055009976748573395177699995208520369115731728833285430083475225715117680976656490666409056068665786022934653109293047421204374481662935605 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (70327119967 : Int) * (465044058105571793266304144530512270094140614344593955396389368239696183836765560761562842737708030605864017617448130112936964 : Int) * (1055009976748573395177699995208520369115731728833285430083475225715117680976656490666409056068665786022934653109293047421204374481662935605 : Int) = (32705209264331066256170694351106643310876133368779340179064922138836453132320297936932457923624347383037906460670876158852343125936760188 : Int) * 2269350375519 * 464895147144165789652414493455607200810615941847488295528022551535733646563770800751652115631795437498289712556035198665442795 := by decide +kernel
  have hBridge21 : (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogH0) = N3.frac (32705209264331066256170694351106643310876133368779340179064922138836453132320297936932457923624347383037906460670876158852343125936760188) (1055009976748573395177699995208520369115731728833285430083475225715117680976656490666409056068665786022934653109293047421204374481662935605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1055009976748573395177699995208520369115731728833285430083475225715117680976656490666409056068665786022934653109293047421204374481662935605 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1055009976748573395177699995208520369115731728833285430083475225715117680976656490666409056068665786022934653109293047421204374481662935605 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (32705209264331066256170694351106643310876133368779340179064922138836453132320297936932457923624347383037906460670876158852343125936760188 : Int) * (1055009976748573395177699995208520369115731728833285430083475225715117680976656490666409056068665786022934653109293047421204374481662935605 : Int) = (65410418528662132512341388702213286621752266737558680358129844277672906264640595873864915847248694766075812921341752317704686251873520376 : Int) * 1 * 1055009976748573395177699995208520369115731728833285430083475225715117680976656490666409056068665786022934653109293047421204374481662935605 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogH0)) = N3.frac (65410418528662132512341388702213286621752266737558680358129844277672906264640595873864915847248694766075812921341752317704686251873520376) (1055009976748573395177699995208520369115731728833285430083475225715117680976656490666409056068665786022934653109293047421204374481662935605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (18656004833070128516836724165152053509307633419207371718232046153193264373815468959222473584015758654756784856467315673615007962024991822556810380161 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (42337011573611975059345010498197634405081259661571442956102914196528873907699578873422608526150219699185983989637195339668132758855590084182201850929242497678559 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (70327119967 : Int) * (14637738719830432995259553853376080484623767479689563247071787519432033889683923771573917578741504955812838249546225354088028504961 : Int) * (42337011573611975059345010498197634405081259661571442956102914196528873907699578873422608526150219699185983989637195339668132758855590084182201850929242497678559 : Int) = (1029430006995115863155173786149276740210383194403641150394651662340229991062610950794762005968323987909574509574603673788965834546907901656287 : Int) * 2269350375519 * 18656004833070128516836724165152053509307633419207371718232046153193264373815468959222473584015758654756784856467315673615007962024991822556810380161 := by decide +kernel
  have hBridge31 : (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogP6) = N3.frac (1029430006995115863155173786149276740210383194403641150394651662340229991062610950794762005968323987909574509574603673788965834546907901656287) (42337011573611975059345010498197634405081259661571442956102914196528873907699578873422608526150219699185983989637195339668132758855590084182201850929242497678559) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2269350375519 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (70327119967 : Int) * (70327119967 : Int) * (5149951126868226314519361 : Int) = (4945903802852810081089 : Int) * 2269350375519 * 2269350375519 := by decide +kernel
  have hBridge36 : (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogY) = N3.frac (4945903802852810081089) (5149951126868226314519361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G006082F04LogY ^ 2) = (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogY) := pow_two q11EdgeS005G006082F04LogY
  have hBridge38 : (q11EdgeS005G006082F04LogY ^ 2) = N3.frac (4945903802852810081089) (5149951126868226314519361) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5149951126868226314519361 - (4945903802852810081089 : Int) * 1) * (5149951126868226314519361 : Int) = (5145005223065373504438272 : Int) * 1 * 5149951126868226314519361 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G006082F04LogY ^ 2)) = N3.frac (5145005223065373504438272) (5149951126868226314519361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (42337011573611975059345010498197634405081259661571442956102914196528873907699578873422608526150219699185983989637195339668132758855590084182201850929242497678559 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5149951126868226314519361 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (42296352005902506821185742266351215456632826668560290684780631472347868872989182246165762940810334786747704661508303944116668457809470891578843415911059127533568 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5145005223065373504438272 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1029430006995115863155173786149276740210383194403641150394651662340229991062610950794762005968323987909574509574603673788965834546907901656287 : Int) * 5149951126868226314519361 * (42296352005902506821185742266351215456632826668560290684780631472347868872989182246165762940810334786747704661508303944116668457809470891578843415911059127533568 : Int) = (1029430006995115863155173786149276740210383194403641150394651662340229991062610950794762005968323987909574509574603673788965834546907901656287 : Int) * 42337011573611975059345010498197634405081259661571442956102914196528873907699578873422608526150219699185983989637195339668132758855590084182201850929242497678559 * (5145005223065373504438272 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogP6) / ((1 : Rat) - (q11EdgeS005G006082F04LogY ^ 2))) = N3.frac (1029430006995115863155173786149276740210383194403641150394651662340229991062610950794762005968323987909574509574603673788965834546907901656287) (42296352005902506821185742266351215456632826668560290684780631472347868872989182246165762940810334786747704661508303944116668457809470891578843415911059127533568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (42296352005902506821185742266351215456632826668560290684780631472347868872989182246165762940810334786747704661508303944116668457809470891578843415911059127533568 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (21148176002951253410592871133175607728316413334280145342390315736173934436494591123082881470405167393373852330754151972058334228904735445789421707955529563766784 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1029430006995115863155173786149276740210383194403641150394651662340229991062610950794762005968323987909574509574603673788965834546907901656287 : Int) * (21148176002951253410592871133175607728316413334280145342390315736173934436494591123082881470405167393373852330754151972058334228904735445789421707955529563766784 : Int) = (1029430006995115863155173786149276740210383194403641150394651662340229991062610950794762005968323987909574509574603673788965834546907901656287 : Int) * 1 * 42296352005902506821185742266351215456632826668560290684780631472347868872989182246165762940810334786747704661508303944116668457809470891578843415911059127533568 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogP6) / ((1 : Rat) - (q11EdgeS005G006082F04LogY ^ 2)))) = N3.frac (1029430006995115863155173786149276740210383194403641150394651662340229991062610950794762005968323987909574509574603673788965834546907901656287) (21148176002951253410592871133175607728316413334280145342390315736173934436494591123082881470405167393373852330754151972058334228904735445789421707955529563766784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS005G006082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G006082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G006082F04LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G006082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((36557460867 : Int) * 1099511627776 - (1169838747743 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G006082F04LogUp - q11EdgeS005G006082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1169838747743 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1169838747743 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1169838747743 : Int) = (1 : Int) * 1099511627776 * (1169838747743 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G006082F04LogUp - q11EdgeS005G006082F04LogDown) / q11EdgeS005G006082F04LogDown) = N3.frac (1) (1169838747743) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1055009976748573395177699995208520369115731728833285430083475225715117680976656490666409056068665786022934653109293047421204374481662935605 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (21148176002951253410592871133175607728316413334280145342390315736173934436494591123082881470405167393373852330754151972058334228904735445789421707955529563766784 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (8142047761136232563078255386272608975401819133697855956820271558426964758050417582386909366105989446448933147340348509242458678128323146628927357562878882050211840 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((65410418528662132512341388702213286621752266737558680358129844277672906264640595873864915847248694766075812921341752317704686251873520376 : Int) * 21148176002951253410592871133175607728316413334280145342390315736173934436494591123082881470405167393373852330754151972058334228904735445789421707955529563766784 - (1029430006995115863155173786149276740210383194403641150394651662340229991062610950794762005968323987909574509574603673788965834546907901656287 : Int) * 1055009976748573395177699995208520369115731728833285430083475225715117680976656490666409056068665786022934653109293047421204374481662935605) * (8142047761136232563078255386272608975401819133697855956820271558426964758050417582386909366105989446448933147340348509242458678128323146628927357562878882050211840 : Int) = (504805417459288132500130367030578054624833119314446360862649012318149165771793203921783365827728373280751309245341894677909511136732072970059539738603901401674913 : Int) * 1055009976748573395177699995208520369115731728833285430083475225715117680976656490666409056068665786022934653109293047421204374481662935605 * 21148176002951253410592871133175607728316413334280145342390315736173934436494591123082881470405167393373852330754151972058334228904735445789421707955529563766784 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogP6) / ((1 : Rat) - (q11EdgeS005G006082F04LogY ^ 2))))) = N3.frac (504805417459288132500130367030578054624833119314446360862649012318149165771793203921783365827728373280751309245341894677909511136732072970059539738603901401674913) (8142047761136232563078255386272608975401819133697855956820271558426964758050417582386909366105989446448933147340348509242458678128323146628927357562878882050211840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G006082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (8142047761136232563078255386272608975401819133697855956820271558426964758050417582386909366105989446448933147340348509242458678128323146628927357562878882050211840 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (155297236654972697507443530774547748096500761674840087067037039917506499444015838287103831598396099976519263216788263497208760798040831501558825637109353676800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((504805417459288132500130367030578054624833119314446360862649012318149165771793203921783365827728373280751309245341894677909511136732072970059539738603901401674913 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 8142047761136232563078255386272608975401819133697855956820271558426964758050417582386909366105989446448933147340348509242458678128323146628927357562878882050211840) * (155297236654972697507443530774547748096500761674840087067037039917506499444015838287103831598396099976519263216788263497208760798040831501558825637109353676800000000000000000000 : Int) = (547847607908997752792292667745905868121947270421869664899045910372992443122648187740417116551703919886259353632482516423343197617998551426599514678743337609134135107184611900253 : Int) * 8142047761136232563078255386272608975401819133697855956820271558426964758050417582386909366105989446448933147340348509242458678128323146628927357562878882050211840 * 200000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogP6) / ((1 : Rat) - (q11EdgeS005G006082F04LogY ^ 2))))) + ((q11EdgeS005G006082F04LogK : Rat) * L2.lo)) = N3.frac (547847607908997752792292667745905868121947270421869664899045910372992443122648187740417116551703919886259353632482516423343197617998551426599514678743337609134135107184611900253) (155297236654972697507443530774547748096500761674840087067037039917506499444015838287103831598396099976519263216788263497208760798040831501558825637109353676800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1055009976748573395177699995208520369115731728833285430083475225715117680976656490666409056068665786022934653109293047421204374481662935605 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (21148176002951253410592871133175607728316413334280145342390315736173934436494591123082881470405167393373852330754151972058334228904735445789421707955529563766784 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (8142047761136232563078255386272608975401819133697855956820271558426964758050417582386909366105989446448933147340348509242458678128323146628927357562878882050211840 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((65410418528662132512341388702213286621752266737558680358129844277672906264640595873864915847248694766075812921341752317704686251873520376 : Int) * 21148176002951253410592871133175607728316413334280145342390315736173934436494591123082881470405167393373852330754151972058334228904735445789421707955529563766784 + (1029430006995115863155173786149276740210383194403641150394651662340229991062610950794762005968323987909574509574603673788965834546907901656287 : Int) * 1055009976748573395177699995208520369115731728833285430083475225715117680976656490666409056068665786022934653109293047421204374481662935605) * (8142047761136232563078255386272608975401819133697855956820271558426964758050417582386909366105989446448933147340348509242458678128323146628927357562878882050211840 : Int) = (504805417459288133292791472416817269254316934649389450824644072008952851575674983923760458945938805392718053840951365368281883509176901787563232339722985677015903 : Int) * 1055009976748573395177699995208520369115731728833285430083475225715117680976656490666409056068665786022934653109293047421204374481662935605 * 21148176002951253410592871133175607728316413334280145342390315736173934436494591123082881470405167393373852330754151972058334228904735445789421707955529563766784 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogP6) / ((1 : Rat) - (q11EdgeS005G006082F04LogY ^ 2))))) = N3.frac (504805417459288133292791472416817269254316934649389450824644072008952851575674983923760458945938805392718053840951365368281883509176901787563232339722985677015903) (8142047761136232563078255386272608975401819133697855956820271558426964758050417582386909366105989446448933147340348509242458678128323146628927357562878882050211840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (8142047761136232563078255386272608975401819133697855956820271558426964758050417582386909366105989446448933147340348509242458678128323146628927357562878882050211840 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1169838747743 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (8142047761136232563078255386272608975401819133697855956820271558426964758050417582386909366105989446448933147340348509242458678128323146628927357562878882050211840 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((504805417459288133292791472416817269254316934649389450824644072008952851575674983923760458945938805392718053840951365368281883509176901787563232339722985677015903 : Int) * 1169838747743 + (1 : Int) * 8142047761136232563078255386272608975401819133697855956820271558426964758050417582386909366105989446448933147340348509242458678128323146628927357562878882050211840) * (8142047761136232563078255386272608975401819133697855956820271558426964758050417582386909366105989446448933147340348509242458678128323146628927357562878882050211840 : Int) = (504805417466248107713919935490523108237361980438934794130036969788319488085584972254132710031002520426174412058662937706533943698393029672871462883265506981202783 : Int) * 8142047761136232563078255386272608975401819133697855956820271558426964758050417582386909366105989446448933147340348509242458678128323146628927357562878882050211840 * 1169838747743 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogP6) / ((1 : Rat) - (q11EdgeS005G006082F04LogY ^ 2))))) + ((q11EdgeS005G006082F04LogUp - q11EdgeS005G006082F04LogDown) / q11EdgeS005G006082F04LogDown)) = N3.frac (504805417466248107713919935490523108237361980438934794130036969788319488085584972254132710031002520426174412058662937706533943698393029672871462883265506981202783) (8142047761136232563078255386272608975401819133697855956820271558426964758050417582386909366105989446448933147340348509242458678128323146628927357562878882050211840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G006082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (8142047761136232563078255386272608975401819133697855956820271558426964758050417582386909366105989446448933147340348509242458678128323146628927357562878882050211840 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (155297236654972697507443530774547748096500761674840087067037039917506499444015838287103831598396099976519263216788263497208760798040831501558825637109353676800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((504805417466248107713919935490523108237361980438934794130036969788319488085584972254132710031002520426174412058662937706533943698393029672871462883265506981202783 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 8142047761136232563078255386272608975401819133697855956820271558426964758050417582386909366105989446448933147340348509242458678128323146628927357562878882050211840) * (155297236654972697507443530774547748096500761674840087067037039917506499444015838287103831598396099976519263216788263497208760798040831501558825637109353676800000000000000000000 : Int) = (547847607909130503785153458137172237301251777449607310585088639810604206163150604849419881596746458244134369838152892061558626891572669072798249277576483157242665281207561012387 : Int) * 8142047761136232563078255386272608975401819133697855956820271558426964758050417582386909366105989446448933147340348509242458678128323146628927357562878882050211840 * 100000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogP6) / ((1 : Rat) - (q11EdgeS005G006082F04LogY ^ 2))))) + ((q11EdgeS005G006082F04LogUp - q11EdgeS005G006082F04LogDown) / q11EdgeS005G006082F04LogDown)) + ((q11EdgeS005G006082F04LogK : Rat) * L2.hi)) = N3.frac (547847607909130503785153458137172237301251777449607310585088639810604206163150604849419881596746458244134369838152892061558626891572669072798249277576483157242665281207561012387) (155297236654972697507443530774547748096500761674840087067037039917506499444015838287103831598396099976519263216788263497208760798040831501558825637109353676800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (155297236654972697507443530774547748096500761674840087067037039917506499444015838287103831598396099976519263216788263497208760798040831501558825637109353676800000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3878786436383 : Int) * 155297236654972697507443530774547748096500761674840087067037039917506499444015838287103831598396099976519263216788263497208760798040831501558825637109353676800000000000000000000 ≤ (547847607908997752792292667745905868121947270421869664899045910372992443122648187740417116551703919886259353632482516423343197617998551426599514678743337609134135107184611900253 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (547847607908997752792292667745905868121947270421869664899045910372992443122648187740417116551703919886259353632482516423343197617998551426599514678743337609134135107184611900253 : Int) * 1099511627776 < ((3878786436383 : Int)+1) * 155297236654972697507443530774547748096500761674840087067037039917506499444015838287103831598396099976519263216788263497208760798040831501558825637109353676800000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogP6) / ((1 : Rat) - (q11EdgeS005G006082F04LogY ^ 2))))) + ((q11EdgeS005G006082F04LogK : Rat) * L2.lo))) = N3.frac (3878786436383) 1099511627776 := root129_rdn_cert (3878786436383 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (155297236654972697507443530774547748096500761674840087067037039917506499444015838287103831598396099976519263216788263497208760798040831501558825637109353676800000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3878786436385 : Int)-1) * 155297236654972697507443530774547748096500761674840087067037039917506499444015838287103831598396099976519263216788263497208760798040831501558825637109353676800000000000000000000 < (547847607909130503785153458137172237301251777449607310585088639810604206163150604849419881596746458244134369838152892061558626891572669072798249277576483157242665281207561012387 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (547847607909130503785153458137172237301251777449607310585088639810604206163150604849419881596746458244134369838152892061558626891572669072798249277576483157242665281207561012387 : Int) * 1099511627776 ≤ (3878786436385 : Int) * 155297236654972697507443530774547748096500761674840087067037039917506499444015838287103831598396099976519263216788263497208760798040831501558825637109353676800000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogP6) / ((1 : Rat) - (q11EdgeS005G006082F04LogY ^ 2))))) + ((q11EdgeS005G006082F04LogUp - q11EdgeS005G006082F04LogDown) / q11EdgeS005G006082F04LogDown)) + ((q11EdgeS005G006082F04LogK : Rat) * L2.hi))) = N3.frac (3878786436385) 1099511627776 := root129_rup_cert (3878786436385 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G006082F04LogPositive.lo = N3.frac (3878786436383) (1099511627776) := by simp only [q11EdgeS005G006082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G006082F04LogPositive.hi = N3.frac (3878786436385) (1099511627776) := by simp only [q11EdgeS005G006082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3878786436383 : Int) * 1099511627776 = (3878786436383 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogP6) / ((1 : Rat) - (q11EdgeS005G006082F04LogY ^ 2))))) + ((q11EdgeS005G006082F04LogK : Rat) * L2.lo))) = q11EdgeS005G006082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3878786436385 : Int) * 1099511627776 = (3878786436385 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082F04LogY * q11EdgeS005G006082F04LogP6) / ((1 : Rat) - (q11EdgeS005G006082F04LogY ^ 2))))) + ((q11EdgeS005G006082F04LogUp - q11EdgeS005G006082F04LogDown) / q11EdgeS005G006082F04LogDown)) + ((q11EdgeS005G006082F04LogK : Rat) * L2.hi))) = q11EdgeS005G006082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G006082F04LogValue : QI := ⟨((3878786436383 : Rat) / 1099511627776), ((3878786436385 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G006082F04LogValue_exact : logI q11EdgeS005G006082F04LogArgument = q11EdgeS005G006082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G006082F04LogArgument q11EdgeS005G006082F04LogK q11EdgeS005G006082F04LogPositive q11EdgeS005G006082F04LogValue q11EdgeS005G006082F04LogK_exact q11EdgeS005G006082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F04LogArgument = N3.frac (2954063441185962427439307291885538513370180441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (86764818790134910858443924638745036025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 86764818790134910858443924638745036025000000 < (2954063441185962427439307291885538513370180441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G006082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082F04LogPositive.lo = N3.frac (3878786436383) (1099511627776) := by simp only [q11EdgeS005G006082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G006082F04LogPositive.hi = N3.frac (3878786436385) (1099511627776) := by simp only [q11EdgeS005G006082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G006082F04LogValue.lo = N3.frac (3878786436383) (1099511627776) := by simp only [q11EdgeS005G006082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G006082F04LogValue.hi = N3.frac (3878786436385) (1099511627776) := by simp only [q11EdgeS005G006082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3878786436383 : Int) * 1099511627776 = (3878786436383 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G006082F04LogPositive.lo = q11EdgeS005G006082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3878786436385 : Int) * 1099511627776 = (3878786436385 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G006082F04LogPositive.hi = q11EdgeS005G006082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G006082F04AtanMagnitude : Rat := ((53300358209071649290021 : Rat) / 10636505815850000000000)
def q11EdgeS005G006082F04AtanReduced : Rat := ((10636505815850000000000 : Rat) / 53300358209071649290021)
def q11EdgeS005G006082F04AtanRatio : Rat := ((-10754334945671649290021 : Rat) / 223837938652136597160084)
def q11EdgeS005G006082F04AtanDown : Rat := ((-13206559613 : Rat) / 274877906944)
def q11EdgeS005G006082F04AtanUp : Rat := ((-52826238451 : Rat) / 1099511627776)
def q11EdgeS005G006082F04AtanIndex : Nat := 1
theorem q11EdgeS005G006082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G006082F04AtanArgument = q11EdgeS005G006082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G006082F04AtanArgument = N3.frac (53300358209071649290021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 10636505815850000000000 ≤ (53300358209071649290021 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G006082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G006082F04AtanMagnitude = N3.frac (53300358209071649290021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (53300358209071649290021 : Int) * 10636505815850000000000 = (53300358209071649290021 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082F04AtanArgument = q11EdgeS005G006082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G006082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G006082F04AtanMagnitude = q11EdgeS005G006082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G006082F04AtanMagnitude = N3.frac (53300358209071649290021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 10636505815850000000000 < (53300358209071649290021 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G006082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (53300358209071649290021 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (53300358209071649290021 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 10636505815850000000000 * (53300358209071649290021 : Int) = (10636505815850000000000 : Int) * 1 * (53300358209071649290021 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G006082F04AtanMagnitude) = N3.frac (10636505815850000000000) (53300358209071649290021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G006082F04AtanReduced = N3.frac (10636505815850000000000) (53300358209071649290021) := by simp only [q11EdgeS005G006082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (53300358209071649290021 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (53300358209071649290021 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (10636505815850000000000 : Int) * 53300358209071649290021 = (10636505815850000000000 : Int) * 53300358209071649290021 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G006082F04AtanMagnitude) = q11EdgeS005G006082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G006082F04AtanIndex_exact : atIdx q11EdgeS005G006082F04AtanReduced = q11EdgeS005G006082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G006082F04AtanReduced = N3.frac (10636505815850000000000) (53300358209071649290021) := by simp only [q11EdgeS005G006082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (53300358209071649290021 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 53300358209071649290021 ≤ (10636505815850000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (53300358209071649290021 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (10636505815850000000000 : Int) * 8 < (3 : Int) * 53300358209071649290021 := by decide +kernel
  have hBridge25 : q11EdgeS005G006082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G006082F04AtanIndex]
theorem q11EdgeS005G006082F04AtanRatio_exact : (q11EdgeS005G006082F04AtanReduced - (q11EdgeS005G006082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G006082F04AtanReduced * ((q11EdgeS005G006082F04AtanIndex : Rat) / 4)) = q11EdgeS005G006082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G006082F04AtanReduced = N3.frac (10636505815850000000000) (53300358209071649290021) := by simp only [q11EdgeS005G006082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G006082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G006082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G006082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G006082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (53300358209071649290021 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (213201432836286597160084 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((10636505815850000000000 : Int) * 4 - (1 : Int) * 53300358209071649290021) * (213201432836286597160084 : Int) = (-10754334945671649290021 : Int) * 53300358209071649290021 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G006082F04AtanReduced - ((q11EdgeS005G006082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-10754334945671649290021) (213201432836286597160084) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (53300358209071649290021 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (53300358209071649290021 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10636505815850000000000 : Int) * (1 : Int) * (53300358209071649290021 : Int) = (2659126453962500000000 : Int) * 53300358209071649290021 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082F04AtanReduced * ((q11EdgeS005G006082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (2659126453962500000000) (53300358209071649290021) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (53300358209071649290021 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (53300358209071649290021 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 53300358209071649290021 + (2659126453962500000000 : Int) * 1) * (53300358209071649290021 : Int) = (55959484663034149290021 : Int) * 1 * 53300358209071649290021 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G006082F04AtanReduced * ((q11EdgeS005G006082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (55959484663034149290021) (53300358209071649290021) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (213201432836286597160084 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (53300358209071649290021 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (223837938652136597160084 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (55959484663034149290021 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-10754334945671649290021 : Int) * 53300358209071649290021 * (223837938652136597160084 : Int) = (-10754334945671649290021 : Int) * 213201432836286597160084 * (55959484663034149290021 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G006082F04AtanReduced - ((q11EdgeS005G006082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082F04AtanReduced * ((q11EdgeS005G006082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-10754334945671649290021) (223837938652136597160084) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G006082F04AtanRatio = N3.frac (-10754334945671649290021) (223837938652136597160084) := by simp only [q11EdgeS005G006082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (223837938652136597160084 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (223837938652136597160084 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-10754334945671649290021 : Int) * 223837938652136597160084 = (-10754334945671649290021 : Int) * 223837938652136597160084 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G006082F04AtanReduced - ((q11EdgeS005G006082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082F04AtanReduced * ((q11EdgeS005G006082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G006082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G006082F04AtanDown_exact : rdn q11EdgeS005G006082F04AtanRatio = q11EdgeS005G006082F04AtanDown := by
  have hBridge1 : q11EdgeS005G006082F04AtanRatio = N3.frac (-10754334945671649290021) (223837938652136597160084) := by simp only [q11EdgeS005G006082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (223837938652136597160084 : Nat) := by decide +kernel
  have hInt3 : (-52826238452 : Int) * 223837938652136597160084 ≤ (-10754334945671649290021 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-10754334945671649290021 : Int) * 1099511627776 < ((-52826238452 : Int)+1) * 223837938652136597160084 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G006082F04AtanRatio) = N3.frac (-52826238452) 1099511627776 := root129_rdn_cert (-52826238452 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082F04AtanDown = N3.frac (-13206559613) (274877906944) := by simp only [q11EdgeS005G006082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-52826238452 : Int) * 274877906944 = (-13206559613 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G006082F04AtanRatio) = q11EdgeS005G006082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G006082F04AtanUp_exact : rup q11EdgeS005G006082F04AtanRatio = q11EdgeS005G006082F04AtanUp := by
  have hBridge1 : q11EdgeS005G006082F04AtanRatio = N3.frac (-10754334945671649290021) (223837938652136597160084) := by simp only [q11EdgeS005G006082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (223837938652136597160084 : Nat) := by decide +kernel
  have hInt3 : ((-52826238451 : Int)-1) * 223837938652136597160084 < (-10754334945671649290021 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-10754334945671649290021 : Int) * 1099511627776 ≤ (-52826238451 : Int) * 223837938652136597160084 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G006082F04AtanRatio) = N3.frac (-52826238451) 1099511627776 := root129_rup_cert (-52826238451 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082F04AtanUp = N3.frac (-52826238451) (1099511627776) := by simp only [q11EdgeS005G006082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-52826238451 : Int) * 1099511627776 = (-52826238451 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G006082F04AtanRatio) = q11EdgeS005G006082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G006082F04AtanH0 : Rat := ((8526440360207366450625514736497384480447513201309166154016466894968293507711335722471855897565804158449602769871991053 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G006082F04AtanH1 : Rat := ((37592372981634436007221142712151545907688071313564770426808050203762014433056813819402155248923 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G006082F04AtanH2 : Rat := ((298439888778935374925585974587120075356140000582673998412619852176352253 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G006082F04AtanH3 : Rat := ((564177274434457521512309670404921001392380816879 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G006082F04AtanH4 : Rat := ((829566782033752053222575 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G006082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082F04AtanP1 : Rat := ((174413216811722709769 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G006082F04AtanP2 : Rat := ((30419970198612993280985571762728208033361 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G006082F04AtanP3 : Rat := ((5305644857656831538233449252110014031249078240069345272603609 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G006082F04AtanP4 : Rat := ((925374586884502633882686426942898287233563263232227804821774598044015495288956321 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G006082F04AtanP5 : Rat := ((161397558454345092153207311849731878768703360223564276919940213732601372906798746198914614542000999849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G006082F04AtanP6 : Rat := ((28149867355580380194918825449274103792860257576833615271528671713831344855190249982716812179385421061568788844937639824881 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G006082F04AtanH6_exact : hsum (-q11EdgeS005G006082F04AtanDown ^ 2) 6 0 = q11EdgeS005G006082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G006082F04AtanDown = N3.frac (-13206559613) (274877906944) := by simp only [q11EdgeS005G006082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13206559613 : Int) * (-13206559613 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (174413216811722709769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanDown) = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F04AtanDown ^ 2) = (q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanDown) := pow_two q11EdgeS005G006082F04AtanDown
  have hBridge8 : (q11EdgeS005G006082F04AtanDown ^ 2) = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F04AtanDown ^ 2)) = N3.frac (-174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G006082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G006082F04AtanH5_exact : hsum (-q11EdgeS005G006082F04AtanDown ^ 2) 5 1 = q11EdgeS005G006082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G006082F04AtanDown = N3.frac (-13206559613) (274877906944) := by simp only [q11EdgeS005G006082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13206559613 : Int) * (-13206559613 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (174413216811722709769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanDown) = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F04AtanDown ^ 2) = (q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanDown) := pow_two q11EdgeS005G006082F04AtanDown
  have hBridge8 : (q11EdgeS005G006082F04AtanDown ^ 2) = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F04AtanDown ^ 2)) = N3.frac (-174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-174413216811722709769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F04AtanDown ^ 2)) * q11EdgeS005G006082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082F04AtanDown ^ 2)) * q11EdgeS005G006082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082F04AtanDown ^ 2)) * q11EdgeS005G006082F04AtanH6)) = q11EdgeS005G006082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F04AtanDown ^ 2) 5 0 q11EdgeS005G006082F04AtanH6 q11EdgeS005G006082F04AtanH5 q11EdgeS005G006082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_020ff99fa2abc481 : q11EdgeS005G006082F04AtanH4 = N3.frac (829566782033752053222575) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G006082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F04AtanH4_exact : hsum (-q11EdgeS005G006082F04AtanDown ^ 2) 4 2 = q11EdgeS005G006082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G006082F04AtanDown = N3.frac (-13206559613) (274877906944) := by simp only [q11EdgeS005G006082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13206559613 : Int) * (-13206559613 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (174413216811722709769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanDown) = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F04AtanDown ^ 2) = (q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanDown) := pow_two q11EdgeS005G006082F04AtanDown
  have hBridge8 : (q11EdgeS005G006082F04AtanDown ^ 2) = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F04AtanDown ^ 2)) = N3.frac (-174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F04AtanH4 = N3.frac (829566782033752053222575) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_020ff99fa2abc481
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-174413216811722709769 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-174413216811722709769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F04AtanDown ^ 2)) * q11EdgeS005G006082F04AtanH5) = N3.frac (-174413216811722709769) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-174413216811722709769 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829566782033752053222575 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082F04AtanDown ^ 2)) * q11EdgeS005G006082F04AtanH5)) = N3.frac (829566782033752053222575) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829566782033752053222575 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829566782033752053222575 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082F04AtanDown ^ 2)) * q11EdgeS005G006082F04AtanH5)) = q11EdgeS005G006082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F04AtanDown ^ 2) 4 1 q11EdgeS005G006082F04AtanH5 q11EdgeS005G006082F04AtanH4 q11EdgeS005G006082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5714cc6e3adeb84c : q11EdgeS005G006082F04AtanH3 = N3.frac (564177274434457521512309670404921001392380816879) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G006082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F04AtanH3_exact : hsum (-q11EdgeS005G006082F04AtanDown ^ 2) 3 3 = q11EdgeS005G006082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G006082F04AtanDown = N3.frac (-13206559613) (274877906944) := by simp only [q11EdgeS005G006082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13206559613 : Int) * (-13206559613 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (174413216811722709769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanDown) = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F04AtanDown ^ 2) = (q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanDown) := pow_two q11EdgeS005G006082F04AtanDown
  have hBridge8 : (q11EdgeS005G006082F04AtanDown ^ 2) = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F04AtanDown ^ 2)) = N3.frac (-174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F04AtanH3 = N3.frac (564177274434457521512309670404921001392380816879) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5714cc6e3adeb84c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F04AtanH4 = N3.frac (829566782033752053222575) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_020ff99fa2abc481
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-174413216811722709769 : Int) * (829566782033752053222575 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-144687411014655912395939071011296087883835175 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F04AtanDown ^ 2)) * q11EdgeS005G006082F04AtanH4) = N3.frac (-144687411014655912395939071011296087883835175) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-144687411014655912395939071011296087883835175 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564177274434457521512309670404921001392380816879 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082F04AtanDown ^ 2)) * q11EdgeS005G006082F04AtanH4)) = N3.frac (564177274434457521512309670404921001392380816879) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564177274434457521512309670404921001392380816879 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564177274434457521512309670404921001392380816879 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082F04AtanDown ^ 2)) * q11EdgeS005G006082F04AtanH4)) = q11EdgeS005G006082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F04AtanDown ^ 2) 3 2 q11EdgeS005G006082F04AtanH4 q11EdgeS005G006082F04AtanH3 q11EdgeS005G006082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_06d207691361ee15 : q11EdgeS005G006082F04AtanH2 = N3.frac (298439888778935374925585974587120075356140000582673998412619852176352253) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G006082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F04AtanH2_exact : hsum (-q11EdgeS005G006082F04AtanDown ^ 2) 2 4 = q11EdgeS005G006082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G006082F04AtanDown = N3.frac (-13206559613) (274877906944) := by simp only [q11EdgeS005G006082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13206559613 : Int) * (-13206559613 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (174413216811722709769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanDown) = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F04AtanDown ^ 2) = (q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanDown) := pow_two q11EdgeS005G006082F04AtanDown
  have hBridge8 : (q11EdgeS005G006082F04AtanDown ^ 2) = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F04AtanDown ^ 2)) = N3.frac (-174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F04AtanH2 = N3.frac (298439888778935374925585974587120075356140000582673998412619852176352253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_06d207691361ee15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F04AtanH3 = N3.frac (564177274434457521512309670404921001392380816879) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5714cc6e3adeb84c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-174413216811722709769 : Int) * (564177274434457521512309670404921001392380816879 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-98399973286183823536377739550717910629731354891173851571395653390951 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F04AtanDown ^ 2)) * q11EdgeS005G006082F04AtanH3) = N3.frac (-98399973286183823536377739550717910629731354891173851571395653390951) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-98399973286183823536377739550717910629731354891173851571395653390951 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298439888778935374925585974587120075356140000582673998412619852176352253 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082F04AtanDown ^ 2)) * q11EdgeS005G006082F04AtanH3)) = N3.frac (298439888778935374925585974587120075356140000582673998412619852176352253) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298439888778935374925585974587120075356140000582673998412619852176352253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298439888778935374925585974587120075356140000582673998412619852176352253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082F04AtanDown ^ 2)) * q11EdgeS005G006082F04AtanH3)) = q11EdgeS005G006082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F04AtanDown ^ 2) 2 3 q11EdgeS005G006082F04AtanH3 q11EdgeS005G006082F04AtanH2 q11EdgeS005G006082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e0fd2e86852f7432 : q11EdgeS005G006082F04AtanH1 = N3.frac (37592372981634436007221142712151545907688071313564770426808050203762014433056813819402155248923) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G006082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F04AtanH1_exact : hsum (-q11EdgeS005G006082F04AtanDown ^ 2) 1 5 = q11EdgeS005G006082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G006082F04AtanDown = N3.frac (-13206559613) (274877906944) := by simp only [q11EdgeS005G006082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13206559613 : Int) * (-13206559613 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (174413216811722709769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanDown) = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F04AtanDown ^ 2) = (q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanDown) := pow_two q11EdgeS005G006082F04AtanDown
  have hBridge8 : (q11EdgeS005G006082F04AtanDown ^ 2) = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F04AtanDown ^ 2)) = N3.frac (-174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F04AtanH1 = N3.frac (37592372981634436007221142712151545907688071313564770426808050203762014433056813819402155248923) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e0fd2e86852f7432
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F04AtanH2 = N3.frac (298439888778935374925585974587120075356140000582673998412619852176352253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_06d207691361ee15
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-174413216811722709769 : Int) * (298439888778935374925585974587120075356140000582673998412619852176352253 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-52051861026866867019733609653762508543064601381731484947825300306951986569648510867028259557 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F04AtanDown ^ 2)) * q11EdgeS005G006082F04AtanH2) = N3.frac (-52051861026866867019733609653762508543064601381731484947825300306951986569648510867028259557) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-52051861026866867019733609653762508543064601381731484947825300306951986569648510867028259557 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37592372981634436007221142712151545907688071313564770426808050203762014433056813819402155248923 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082F04AtanDown ^ 2)) * q11EdgeS005G006082F04AtanH2)) = N3.frac (37592372981634436007221142712151545907688071313564770426808050203762014433056813819402155248923) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37592372981634436007221142712151545907688071313564770426808050203762014433056813819402155248923 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37592372981634436007221142712151545907688071313564770426808050203762014433056813819402155248923 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082F04AtanDown ^ 2)) * q11EdgeS005G006082F04AtanH2)) = q11EdgeS005G006082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F04AtanDown ^ 2) 1 4 q11EdgeS005G006082F04AtanH2 q11EdgeS005G006082F04AtanH1 q11EdgeS005G006082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a860627661099b1d : q11EdgeS005G006082F04AtanH0 = N3.frac (8526440360207366450625514736497384480447513201309166154016466894968293507711335722471855897565804158449602769871991053) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G006082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F04AtanH0_exact : hsum (-q11EdgeS005G006082F04AtanDown ^ 2) 0 6 = q11EdgeS005G006082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G006082F04AtanDown = N3.frac (-13206559613) (274877906944) := by simp only [q11EdgeS005G006082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13206559613 : Int) * (-13206559613 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (174413216811722709769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanDown) = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F04AtanDown ^ 2) = (q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanDown) := pow_two q11EdgeS005G006082F04AtanDown
  have hBridge8 : (q11EdgeS005G006082F04AtanDown ^ 2) = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F04AtanDown ^ 2)) = N3.frac (-174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F04AtanH0 = N3.frac (8526440360207366450625514736497384480447513201309166154016466894968293507711335722471855897565804158449602769871991053) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a860627661099b1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F04AtanH1 = N3.frac (37592372981634436007221142712151545907688071313564770426808050203762014433056813819402155248923) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e0fd2e86852f7432
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-174413216811722709769 : Int) * (37592372981634436007221142712151545907688071313564770426808050203762014433056813819402155248923 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-6556606699312953783664885189966884215067834451007140011085395388670613428528950562546138257710385012582604278828787 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F04AtanDown ^ 2)) * q11EdgeS005G006082F04AtanH1) = N3.frac (-6556606699312953783664885189966884215067834451007140011085395388670613428528950562546138257710385012582604278828787) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-6556606699312953783664885189966884215067834451007140011085395388670613428528950562546138257710385012582604278828787 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8526440360207366450625514736497384480447513201309166154016466894968293507711335722471855897565804158449602769871991053 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082F04AtanDown ^ 2)) * q11EdgeS005G006082F04AtanH1)) = N3.frac (8526440360207366450625514736497384480447513201309166154016466894968293507711335722471855897565804158449602769871991053) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8526440360207366450625514736497384480447513201309166154016466894968293507711335722471855897565804158449602769871991053 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8526440360207366450625514736497384480447513201309166154016466894968293507711335722471855897565804158449602769871991053 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082F04AtanDown ^ 2)) * q11EdgeS005G006082F04AtanH1)) = q11EdgeS005G006082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F04AtanDown ^ 2) 0 5 q11EdgeS005G006082F04AtanH1 q11EdgeS005G006082F04AtanH0 q11EdgeS005G006082F04AtanH1_exact hBridge33
theorem q11EdgeS005G006082F04AtanP0_exact : (q11EdgeS005G006082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G006082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G006082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8109616072895a2e : q11EdgeS005G006082F04AtanP1 = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G006082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F04AtanP1_exact : (q11EdgeS005G006082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G006082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G006082F04AtanP1 = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8109616072895a2e
  have hBridge2 : q11EdgeS005G006082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F04AtanDown = N3.frac (-13206559613) (274877906944) := by simp only [q11EdgeS005G006082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13206559613 : Int) * (-13206559613 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (174413216811722709769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanDown) = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F04AtanDown ^ 2) = (q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanDown) := pow_two q11EdgeS005G006082F04AtanDown
  have hBridge10 : (q11EdgeS005G006082F04AtanDown ^ 2) = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (174413216811722709769 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (174413216811722709769 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F04AtanP0 * (q11EdgeS005G006082F04AtanDown ^ 2)) = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (174413216811722709769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (174413216811722709769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F04AtanP0 * (q11EdgeS005G006082F04AtanDown ^ 2)) = q11EdgeS005G006082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F04AtanDown ^ 2) 0 q11EdgeS005G006082F04AtanP0 q11EdgeS005G006082F04AtanP1 q11EdgeS005G006082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6797ab8d4fa56b38 : q11EdgeS005G006082F04AtanP2 = N3.frac (30419970198612993280985571762728208033361) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G006082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F04AtanP2_exact : (q11EdgeS005G006082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G006082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G006082F04AtanP2 = N3.frac (30419970198612993280985571762728208033361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6797ab8d4fa56b38
  have hBridge2 : q11EdgeS005G006082F04AtanP1 = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8109616072895a2e
  have hBridge3 : q11EdgeS005G006082F04AtanDown = N3.frac (-13206559613) (274877906944) := by simp only [q11EdgeS005G006082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13206559613 : Int) * (-13206559613 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (174413216811722709769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanDown) = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F04AtanDown ^ 2) = (q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanDown) := pow_two q11EdgeS005G006082F04AtanDown
  have hBridge10 : (q11EdgeS005G006082F04AtanDown ^ 2) = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (174413216811722709769 : Int) * (174413216811722709769 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (30419970198612993280985571762728208033361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F04AtanP1 * (q11EdgeS005G006082F04AtanDown ^ 2)) = N3.frac (30419970198612993280985571762728208033361) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30419970198612993280985571762728208033361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (30419970198612993280985571762728208033361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F04AtanP1 * (q11EdgeS005G006082F04AtanDown ^ 2)) = q11EdgeS005G006082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F04AtanDown ^ 2) 1 q11EdgeS005G006082F04AtanP1 q11EdgeS005G006082F04AtanP2 q11EdgeS005G006082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a956a629e34f1906 : q11EdgeS005G006082F04AtanP3 = N3.frac (5305644857656831538233449252110014031249078240069345272603609) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G006082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F04AtanP3_exact : (q11EdgeS005G006082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G006082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G006082F04AtanP3 = N3.frac (5305644857656831538233449252110014031249078240069345272603609) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a956a629e34f1906
  have hBridge2 : q11EdgeS005G006082F04AtanP2 = N3.frac (30419970198612993280985571762728208033361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6797ab8d4fa56b38
  have hBridge3 : q11EdgeS005G006082F04AtanDown = N3.frac (-13206559613) (274877906944) := by simp only [q11EdgeS005G006082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13206559613 : Int) * (-13206559613 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (174413216811722709769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanDown) = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F04AtanDown ^ 2) = (q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanDown) := pow_two q11EdgeS005G006082F04AtanDown
  have hBridge10 : (q11EdgeS005G006082F04AtanDown ^ 2) = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30419970198612993280985571762728208033361 : Int) * (174413216811722709769 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (5305644857656831538233449252110014031249078240069345272603609 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F04AtanP2 * (q11EdgeS005G006082F04AtanDown ^ 2)) = N3.frac (5305644857656831538233449252110014031249078240069345272603609) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5305644857656831538233449252110014031249078240069345272603609 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (5305644857656831538233449252110014031249078240069345272603609 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F04AtanP2 * (q11EdgeS005G006082F04AtanDown ^ 2)) = q11EdgeS005G006082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F04AtanDown ^ 2) 2 q11EdgeS005G006082F04AtanP2 q11EdgeS005G006082F04AtanP3 q11EdgeS005G006082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ff69e7644f00818f : q11EdgeS005G006082F04AtanP4 = N3.frac (925374586884502633882686426942898287233563263232227804821774598044015495288956321) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G006082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F04AtanP4_exact : (q11EdgeS005G006082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G006082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G006082F04AtanP4 = N3.frac (925374586884502633882686426942898287233563263232227804821774598044015495288956321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ff69e7644f00818f
  have hBridge2 : q11EdgeS005G006082F04AtanP3 = N3.frac (5305644857656831538233449252110014031249078240069345272603609) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a956a629e34f1906
  have hBridge3 : q11EdgeS005G006082F04AtanDown = N3.frac (-13206559613) (274877906944) := by simp only [q11EdgeS005G006082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13206559613 : Int) * (-13206559613 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (174413216811722709769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanDown) = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F04AtanDown ^ 2) = (q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanDown) := pow_two q11EdgeS005G006082F04AtanDown
  have hBridge10 : (q11EdgeS005G006082F04AtanDown ^ 2) = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5305644857656831538233449252110014031249078240069345272603609 : Int) * (174413216811722709769 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (925374586884502633882686426942898287233563263232227804821774598044015495288956321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F04AtanP3 * (q11EdgeS005G006082F04AtanDown ^ 2)) = N3.frac (925374586884502633882686426942898287233563263232227804821774598044015495288956321) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (925374586884502633882686426942898287233563263232227804821774598044015495288956321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (925374586884502633882686426942898287233563263232227804821774598044015495288956321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F04AtanP3 * (q11EdgeS005G006082F04AtanDown ^ 2)) = q11EdgeS005G006082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F04AtanDown ^ 2) 3 q11EdgeS005G006082F04AtanP3 q11EdgeS005G006082F04AtanP4 q11EdgeS005G006082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7ee2d0489cc27384 : q11EdgeS005G006082F04AtanP5 = N3.frac (161397558454345092153207311849731878768703360223564276919940213732601372906798746198914614542000999849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G006082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F04AtanP5_exact : (q11EdgeS005G006082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G006082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G006082F04AtanP5 = N3.frac (161397558454345092153207311849731878768703360223564276919940213732601372906798746198914614542000999849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7ee2d0489cc27384
  have hBridge2 : q11EdgeS005G006082F04AtanP4 = N3.frac (925374586884502633882686426942898287233563263232227804821774598044015495288956321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ff69e7644f00818f
  have hBridge3 : q11EdgeS005G006082F04AtanDown = N3.frac (-13206559613) (274877906944) := by simp only [q11EdgeS005G006082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13206559613 : Int) * (-13206559613 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (174413216811722709769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanDown) = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F04AtanDown ^ 2) = (q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanDown) := pow_two q11EdgeS005G006082F04AtanDown
  have hBridge10 : (q11EdgeS005G006082F04AtanDown ^ 2) = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (925374586884502633882686426942898287233563263232227804821774598044015495288956321 : Int) * (174413216811722709769 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (161397558454345092153207311849731878768703360223564276919940213732601372906798746198914614542000999849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F04AtanP4 * (q11EdgeS005G006082F04AtanDown ^ 2)) = N3.frac (161397558454345092153207311849731878768703360223564276919940213732601372906798746198914614542000999849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (161397558454345092153207311849731878768703360223564276919940213732601372906798746198914614542000999849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (161397558454345092153207311849731878768703360223564276919940213732601372906798746198914614542000999849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F04AtanP4 * (q11EdgeS005G006082F04AtanDown ^ 2)) = q11EdgeS005G006082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F04AtanDown ^ 2) 4 q11EdgeS005G006082F04AtanP4 q11EdgeS005G006082F04AtanP5 q11EdgeS005G006082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7de0aa34987c92e2 : q11EdgeS005G006082F04AtanP6 = N3.frac (28149867355580380194918825449274103792860257576833615271528671713831344855190249982716812179385421061568788844937639824881) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G006082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F04AtanP6_exact : (q11EdgeS005G006082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G006082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G006082F04AtanP6 = N3.frac (28149867355580380194918825449274103792860257576833615271528671713831344855190249982716812179385421061568788844937639824881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7de0aa34987c92e2
  have hBridge2 : q11EdgeS005G006082F04AtanP5 = N3.frac (161397558454345092153207311849731878768703360223564276919940213732601372906798746198914614542000999849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7ee2d0489cc27384
  have hBridge3 : q11EdgeS005G006082F04AtanDown = N3.frac (-13206559613) (274877906944) := by simp only [q11EdgeS005G006082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13206559613 : Int) * (-13206559613 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (174413216811722709769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanDown) = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F04AtanDown ^ 2) = (q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanDown) := pow_two q11EdgeS005G006082F04AtanDown
  have hBridge10 : (q11EdgeS005G006082F04AtanDown ^ 2) = N3.frac (174413216811722709769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (161397558454345092153207311849731878768703360223564276919940213732601372906798746198914614542000999849 : Int) * (174413216811722709769 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (28149867355580380194918825449274103792860257576833615271528671713831344855190249982716812179385421061568788844937639824881 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F04AtanP5 * (q11EdgeS005G006082F04AtanDown ^ 2)) = N3.frac (28149867355580380194918825449274103792860257576833615271528671713831344855190249982716812179385421061568788844937639824881) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28149867355580380194918825449274103792860257576833615271528671713831344855190249982716812179385421061568788844937639824881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (28149867355580380194918825449274103792860257576833615271528671713831344855190249982716812179385421061568788844937639824881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F04AtanP5 * (q11EdgeS005G006082F04AtanDown ^ 2)) = q11EdgeS005G006082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F04AtanDown ^ 2) 5 q11EdgeS005G006082F04AtanP5 q11EdgeS005G006082F04AtanP6 q11EdgeS005G006082F04AtanP5_exact hBridge19
def q11EdgeS005G006082F04AtanSeries : QI := ⟨((-8508188930787249000100830675783555579225170309857691768346254963552705498083574034378945813737409015959088843535492868525810602149294145160445131200169 : Rat) / (3465 * 2 ^ 494)), ((-8508188930626065046422813336847747712066219194855188408609490650025658361540079199075819464556434446080952925349074343864582280416369623391000205224279 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS005G006082F04AtanShifted : QI := ⟨((3329063983342969484477474411274928636632075746071988056817212863915730237279058913084969791506177420188902694942263769240531796839420906277922527064805110565748663207 : Rat) / (330448150634765625 * 2 ^ 494)), ((3329063983358341184195231079909063117968794954966919547757089666844192050803279616091216914921449011043937523878943879616672655537179760734672608321313856971975367769 : Rat) / (330448150634765625 * 2 ^ 494))⟩
def q11EdgeS005G006082F04AtanPositive : QI := ⟨((23219501572246832992741845401425685582211433917896142244689677615954255413929548034273106329379594269556047261803767692308551611362979194086400222257846576741640627111 : Rat) / (330448150634765625 * 2 ^ 494)), ((23219501572262204692544108778863295946999225270550709057890639517041577579311010759662962148693385296924495064546033737685229972532110501264499735043486056808697764953 : Rat) / (330448150634765625 * 2 ^ 494))⟩
def q11EdgeS005G006082F04AtanValue : QI := ⟨((94408599075 : Rat) / 68719476736), ((755268792601 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_6d4ffc96e563a901 : q11EdgeS005G006082F04AtanSeries.lo = N3.frac (-8508188930787249000100830675783555579225170309857691768346254963552705498083574034378945813737409015959088843535492868525810602149294145160445131200169) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G006082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2114c7ea652356e3 : q11EdgeS005G006082F04AtanSeries.hi = N3.frac (-8508188930626065046422813336847747712066219194855188408609490650025658361540079199075819464556434446080952925349074343864582280416369623391000205224279) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G006082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F04AtanSeries_exact : atser q11EdgeS005G006082F04AtanRatio = q11EdgeS005G006082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G006082F04AtanRatio q11EdgeS005G006082F04AtanDown q11EdgeS005G006082F04AtanUp q11EdgeS005G006082F04AtanH0 q11EdgeS005G006082F04AtanP6 q11EdgeS005G006082F04AtanSeries
    q11EdgeS005G006082F04AtanDown_exact q11EdgeS005G006082F04AtanUp_exact q11EdgeS005G006082F04AtanH0_exact q11EdgeS005G006082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F04AtanDown = N3.frac (-13206559613) (274877906944) := by simp only [q11EdgeS005G006082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082F04AtanUp = N3.frac (-52826238451) (1099511627776) := by simp only [q11EdgeS005G006082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082F04AtanH0 = N3.frac (8526440360207366450625514736497384480447513201309166154016466894968293507711335722471855897565804158449602769871991053) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a860627661099b1d
  have hBridge7 : q11EdgeS005G006082F04AtanP6 = N3.frac (28149867355580380194918825449274103792860257576833615271528671713831344855190249982716812179385421061568788844937639824881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7de0aa34987c92e2
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-13206559613 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-13206559613 : Int) * (8526440360207366450625514736497384480447513201309166154016466894968293507711335722471855897565804158449602769871991053 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-112604942903767778071922081506362694959611116010693972456340409432039777954470630414680988625948414208847976636484370220447142489 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanH0) = N3.frac (-112604942903767778071922081506362694959611116010693972456340409432039777954470630414680988625948414208847976636484370220447142489) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G006082F04AtanDown) = N3.frac (13206559613) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-13206559613) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (13206559613 : Int) * (28149867355580380194918825449274103792860257576833615271528671713831344855190249982716812179385421061568788844937639824881 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (371762901329514959257400027991779959317558395466988067865750584627420532458030888853121799744378012952713953180878353614813807131053 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G006082F04AtanDown) * q11EdgeS005G006082F04AtanP6) = N3.frac (371762901329514959257400027991779959317558395466988067865750584627420532458030888853121799744378012952713953180878353614813807131053) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (371762901329514959257400027991779959317558395466988067865750584627420532458030888853121799744378012952713953180878353614813807131053 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (28597146256116535327492309845521535332119876574383697528134660355955425573694683757932446134182924073285688706221411816524139010081 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G006082F04AtanDown) * q11EdgeS005G006082F04AtanP6) / (13 : Rat)) = N3.frac (28597146256116535327492309845521535332119876574383697528134660355955425573694683757932446134182924073285688706221411816524139010081) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-112604942903767778071922081506362694959611116010693972456340409432039777954470630414680988625948414208847976636484370220447142489 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (28597146256116535327492309845521535332119876574383697528134660355955425573694683757932446134182924073285688706221411816524139010081 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (-8508188930787249000100830675783555579225170309857691768346254963552705498083574034378945813737409015959088843535492868525810602149294145160445131200169 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanH0) - (((-q11EdgeS005G006082F04AtanDown) * q11EdgeS005G006082F04AtanP6) / (13 : Rat))) = N3.frac (-8508188930787249000100830675783555579225170309857691768346254963552705498083574034378945813737409015959088843535492868525810602149294145160445131200169) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-112604942903767778071922081506362694959611116010693972456340409432039777954470630414680988625948414208847976636484370220447142489 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (28597146256116535327492309845521535332119876574383697528134660355955425573694683757932446134182924073285688706221411816524139010081 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (-8508188930787248801922607120895965759703463080393451916755510303073681628110377767607846588033250573487237133647829040655987868034910256648161791338839 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanH0) + (((-q11EdgeS005G006082F04AtanDown) * q11EdgeS005G006082F04AtanP6) / (13 : Rat))) = N3.frac (-8508188930787248801922607120895965759703463080393451916755510303073681628110377767607846588033250573487237133647829040655987868034910256648161791338839) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-52826238451 : Int) * 274877906944 - (-13206559613 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G006082F04AtanUp - q11EdgeS005G006082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-8508188930787248801922607120895965759703463080393451916755510303073681628110377767607846588033250573487237133647829040655987868034910256648161791338839 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 494 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (-8508188930626065046422813336847747712066219194855188408609490650025658361540079199075819464556434446080952925349074343864582280416369623391000205224279 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanH0) + (((-q11EdgeS005G006082F04AtanDown) * q11EdgeS005G006082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G006082F04AtanUp - q11EdgeS005G006082F04AtanDown)) = N3.frac (-8508188930626065046422813336847747712066219194855188408609490650025658361540079199075819464556434446080952925349074343864582280416369623391000205224279) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G006082F04AtanSeries.lo = N3.frac (-8508188930787249000100830675783555579225170309857691768346254963552705498083574034378945813737409015959088843535492868525810602149294145160445131200169) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6d4ffc96e563a901
  have hBridge53 : q11EdgeS005G006082F04AtanSeries.hi = N3.frac (-8508188930626065046422813336847747712066219194855188408609490650025658361540079199075819464556434446080952925349074343864582280416369623391000205224279) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2114c7ea652356e3
  have hInt54 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-8508188930787249000100830675783555579225170309857691768346254963552705498083574034378945813737409015959088843535492868525810602149294145160445131200169 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (-8508188930787249000100830675783555579225170309857691768346254963552705498083574034378945813737409015959088843535492868525810602149294145160445131200169 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanH0) - (((-q11EdgeS005G006082F04AtanDown) * q11EdgeS005G006082F04AtanP6) / (13 : Rat))) = q11EdgeS005G006082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-8508188930626065046422813336847747712066219194855188408609490650025658361540079199075819464556434446080952925349074343864582280416369623391000205224279 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (-8508188930626065046422813336847747712066219194855188408609490650025658361540079199075819464556434446080952925349074343864582280416369623391000205224279 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G006082F04AtanDown * q11EdgeS005G006082F04AtanH0) + (((-q11EdgeS005G006082F04AtanDown) * q11EdgeS005G006082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G006082F04AtanUp - q11EdgeS005G006082F04AtanDown)) = q11EdgeS005G006082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d8e1872f5238cd27 : q11EdgeS005G006082F04AtanShifted.lo = N3.frac (3329063983342969484477474411274928636632075746071988056817212863915730237279058913084969791506177420188902694942263769240531796839420906277922527064805110565748663207) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G006082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dd7bfd153cb280ec : q11EdgeS005G006082F04AtanShifted.hi = N3.frac (3329063983358341184195231079909063117968794954966919547757089666844192050803279616091216914921449011043937523878943879616672655537179760734672608321313856971975367769) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G006082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F04AtanShifted_exact : atanS q11EdgeS005G006082F04AtanReduced = q11EdgeS005G006082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G006082F04AtanReduced q11EdgeS005G006082F04AtanRatio q11EdgeS005G006082F04AtanIndex q11EdgeS005G006082F04AtanSeries q11EdgeS005G006082F04AtanShifted
    q11EdgeS005G006082F04AtanIndex_exact q11EdgeS005G006082F04AtanRatio_exact q11EdgeS005G006082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082F04AtanSeries.lo = N3.frac (-8508188930787249000100830675783555579225170309857691768346254963552705498083574034378945813737409015959088843535492868525810602149294145160445131200169) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6d4ffc96e563a901
  have hBridge9 : q11EdgeS005G006082F04AtanSeries.hi = N3.frac (-8508188930626065046422813336847747712066219194855188408609490650025658361540079199075819464556434446080952925349074343864582280416369623391000205224279) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2114c7ea652356e3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (-8508188930787249000100830675783555579225170309857691768346254963552705498083574034378945813737409015959088843535492868525810602149294145160445131200169 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (3329063983342969484477474411274928636632075746071988056817212863915730237279058913084969791506177420188902694942263769240531796839420906277922527064805110565748663207 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G006082F04AtanSeries.lo) = N3.frac (3329063983342969484477474411274928636632075746071988056817212863915730237279058913084969791506177420188902694942263769240531796839420906277922527064805110565748663207) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (-8508188930626065046422813336847747712066219194855188408609490650025658361540079199075819464556434446080952925349074343864582280416369623391000205224279 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (3329063983358341184195231079909063117968794954966919547757089666844192050803279616091216914921449011043937523878943879616672655537179760734672608321313856971975367769 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G006082F04AtanSeries.hi) = N3.frac (3329063983358341184195231079909063117968794954966919547757089666844192050803279616091216914921449011043937523878943879616672655537179760734672608321313856971975367769) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G006082F04AtanShifted.lo = N3.frac (3329063983342969484477474411274928636632075746071988056817212863915730237279058913084969791506177420188902694942263769240531796839420906277922527064805110565748663207) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d8e1872f5238cd27
  have hBridge21 : q11EdgeS005G006082F04AtanShifted.hi = N3.frac (3329063983358341184195231079909063117968794954966919547757089666844192050803279616091216914921449011043937523878943879616672655537179760734672608321313856971975367769) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dd7bfd153cb280ec
  have hInt22 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (3329063983342969484477474411274928636632075746071988056817212863915730237279058913084969791506177420188902694942263769240531796839420906277922527064805110565748663207 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (3329063983342969484477474411274928636632075746071988056817212863915730237279058913084969791506177420188902694942263769240531796839420906277922527064805110565748663207 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G006082F04AtanSeries.lo) = q11EdgeS005G006082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (3329063983358341184195231079909063117968794954966919547757089666844192050803279616091216914921449011043937523878943879616672655537179760734672608321313856971975367769 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (3329063983358341184195231079909063117968794954966919547757089666844192050803279616091216914921449011043937523878943879616672655537179760734672608321313856971975367769 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G006082F04AtanSeries.hi) = q11EdgeS005G006082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G006082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6fc523a0710bae45 : q11EdgeS005G006082F04AtanPositive.lo = N3.frac (23219501572246832992741845401425685582211433917896142244689677615954255413929548034273106329379594269556047261803767692308551611362979194086400222257846576741640627111) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G006082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_640fa411193f6c66 : q11EdgeS005G006082F04AtanPositive.hi = N3.frac (23219501572262204692544108778863295946999225270550709057890639517041577579311010759662962148693385296924495064546033737685229972532110501264499735043486056808697764953) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G006082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F04AtanPositive_exact : atanP q11EdgeS005G006082F04AtanMagnitude = q11EdgeS005G006082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G006082F04AtanMagnitude q11EdgeS005G006082F04AtanReduced q11EdgeS005G006082F04AtanShifted q11EdgeS005G006082F04AtanPositive
    q11EdgeS005G006082F04AtanReduced_exact q11EdgeS005G006082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F04AtanMagnitude = N3.frac (53300358209071649290021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 10636505815850000000000 < (53300358209071649290021 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G006082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge14 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
  have hInt15 : 0 < (1 : Int) := by decide +kernel
  have hInt16 : 0 < (2 : Int) := by decide +kernel
  have hInt17 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge18 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge14] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have hBridge20 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt19
  have hBridge21 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge23 : q11EdgeS005G006082F04AtanShifted.lo = N3.frac (3329063983342969484477474411274928636632075746071988056817212863915730237279058913084969791506177420188902694942263769240531796839420906277922527064805110565748663207) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d8e1872f5238cd27
  have hBridge24 : q11EdgeS005G006082F04AtanShifted.hi = N3.frac (3329063983358341184195231079909063117968794954966919547757089666844192050803279616091216914921449011043937523878943879616672655537179760734672608321313856971975367769) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dd7bfd153cb280ec
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) - (3329063983358341184195231079909063117968794954966919547757089666844192050803279616091216914921449011043937523878943879616672655537179760734672608321313856971975367769 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (23219501572246832992741845401425685582211433917896142244689677615954255413929548034273106329379594269556047261803767692308551611362979194086400222257846576741640627111 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G006082F04AtanShifted.hi) = N3.frac (23219501572246832992741845401425685582211433917896142244689677615954255413929548034273106329379594269556047261803767692308551611362979194086400222257846576741640627111) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) - (3329063983342969484477474411274928636632075746071988056817212863915730237279058913084969791506177420188902694942263769240531796839420906277922527064805110565748663207 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (23219501572262204692544108778863295946999225270550709057890639517041577579311010759662962148693385296924495064546033737685229972532110501264499735043486056808697764953 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G006082F04AtanShifted.lo) = N3.frac (23219501572262204692544108778863295946999225270550709057890639517041577579311010759662962148693385296924495064546033737685229972532110501264499735043486056808697764953) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G006082F04AtanPositive.lo = N3.frac (23219501572246832992741845401425685582211433917896142244689677615954255413929548034273106329379594269556047261803767692308551611362979194086400222257846576741640627111) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6fc523a0710bae45
  have hBridge46 : q11EdgeS005G006082F04AtanPositive.hi = N3.frac (23219501572262204692544108778863295946999225270550709057890639517041577579311010759662962148693385296924495064546033737685229972532110501264499735043486056808697764953) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_640fa411193f6c66
  have hInt47 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (23219501572246832992741845401425685582211433917896142244689677615954255413929548034273106329379594269556047261803767692308551611362979194086400222257846576741640627111 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (23219501572246832992741845401425685582211433917896142244689677615954255413929548034273106329379594269556047261803767692308551611362979194086400222257846576741640627111 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G006082F04AtanShifted.hi) = q11EdgeS005G006082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (23219501572262204692544108778863295946999225270550709057890639517041577579311010759662962148693385296924495064546033737685229972532110501264499735043486056808697764953 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (23219501572262204692544108778863295946999225270550709057890639517041577579311010759662962148693385296924495064546033737685229972532110501264499735043486056808697764953 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G006082F04AtanShifted.lo) = q11EdgeS005G006082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G006082F04AtanValue_exact : atanI q11EdgeS005G006082F04AtanArgument = q11EdgeS005G006082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G006082F04AtanArgument q11EdgeS005G006082F04AtanMagnitude q11EdgeS005G006082F04AtanPositive q11EdgeS005G006082F04AtanValue
    q11EdgeS005G006082F04AtanMagnitude_exact q11EdgeS005G006082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F04AtanArgument = N3.frac (53300358209071649290021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 10636505815850000000000 ≤ (53300358209071649290021 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G006082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082F04AtanPositive.lo = N3.frac (23219501572246832992741845401425685582211433917896142244689677615954255413929548034273106329379594269556047261803767692308551611362979194086400222257846576741640627111) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6fc523a0710bae45
  have hBridge10 : q11EdgeS005G006082F04AtanPositive.hi = N3.frac (23219501572262204692544108778863295946999225270550709057890639517041577579311010759662962148693385296924495064546033737685229972532110501264499735043486056808697764953) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_640fa411193f6c66
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1510537585200 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) ≤ (23219501572246832992741845401425685582211433917896142244689677615954255413929548034273106329379594269556047261803767692308551611362979194086400222257846576741640627111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8098138586576353538337921417410355947068121077446002842408844869599246500496004627959602158795308661052872558266939973440615847726838870749984381670588115629046235136 rfl
  have hInt13 : (23219501572246832992741845401425685582211433917896142244689677615954255413929548034273106329379594269556047261803767692308551611362979194086400222257846576741640627111 : Int) * 1099511627776 < ((1510537585200 : Int)+1) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8803203174118823151876507334516708505148898554326067529039559607122492679207882674722992602321878339054627936007550570829270458099307861416102274329411884370953764863 rfl
  have hBridge14 : (rdn q11EdgeS005G006082F04AtanPositive.lo) = N3.frac (1510537585200) 1099511627776 := root129_rdn_cert (1510537585200 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1510537585202 : Int)-1) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) < (23219501572262204692544108778863295946999225270550709057890639517041577579311010759662962148693385296924495064546033737685229972532110501264499735043486056808697764953 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8098159497151800303621936736956914463930716868412477344441538768374664490061773416929519225063530956584868210958353386238323541175560579634886611290887378286074134527 rfl
  have hInt17 : (23219501572262204692544108778863295946999225270550709057890639517041577579311010759662962148693385296924495064546033737685229972532110501264499735043486056808697764953 : Int) * 1099511627776 ≤ (1510537585202 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8803182263543376386592492014970149988286302763359593027006865708347074689642113885753075536053656043522632283316137158031562764650586152531200044709112621713925865472 rfl
  have hBridge18 : (rup q11EdgeS005G006082F04AtanPositive.hi) = N3.frac (1510537585202) 1099511627776 := root129_rup_cert (1510537585202 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G006082F04AtanValue.lo = N3.frac (94408599075) (68719476736) := by simp only [q11EdgeS005G006082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G006082F04AtanValue.hi = N3.frac (755268792601) (549755813888) := by simp only [q11EdgeS005G006082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1510537585200 : Int) * 68719476736 = (94408599075 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G006082F04AtanPositive.lo) = q11EdgeS005G006082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1510537585202 : Int) * 549755813888 = (755268792601 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G006082F04AtanPositive.hi) = q11EdgeS005G006082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G006082F04 : EV := ⟨⟨((816349651917 : Rat) / 137438953472), ((6530797215345 : Rat) / 1099511627776)⟩, ⟨((3878786436383 : Rat) / 2199023255552), ((3878786436385 : Rat) / 2199023255552)⟩, ⟨((94408599075 : Rat) / 68719476736), ((755268792601 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G006082F04AtU_exact : edge q11EdgeS005G006082F04U q11EdgeS005G006082Y = q11EdgeS005G006082F04 := by
  refine q11Edge082_exact q11EdgeS005G006082F04U q11EdgeS005G006082Y q11EdgeS005G006082F04LogArgument q11EdgeS005G006082F04AtanArgument q11EdgeS005G006082F04LogValue q11EdgeS005G006082F04AtanValue q11EdgeS005G006082F04
    q11EdgeS005G006082F04LogArgument_exact q11EdgeS005G006082F04AtanArgument_exact q11EdgeS005G006082F04LogValue_exact q11EdgeS005G006082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F04U = N3.frac (53300358209071649290021) (9314763485464078645000) := by simp only [q11EdgeS005G006082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082Y = N3.frac (2127301163170000000) (1862952697092815729) := by simp only [q11EdgeS005G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := by decide +kernel
  have hInt13 : 0 < (2 : Int) := by decide +kernel
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (9314763485464078645000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 9314763485464078645000 ≤ (53300358209071649290021 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G006082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1862952697092815729 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1862952697092815729 ≤ (2127301163170000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G006082F04LogValue.lo = N3.frac (3878786436383) (1099511627776) := by simp only [q11EdgeS005G006082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G006082F04LogValue.hi = N3.frac (3878786436385) (1099511627776) := by simp only [q11EdgeS005G006082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3878786436383 : Int) * (2199023255552 : Int) = (3878786436383 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F04LogValue.lo) = N3.frac (3878786436383) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3878786436385 : Int) * (2199023255552 : Int) = (3878786436385 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F04LogValue.hi) = N3.frac (3878786436385) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G006082F04AtanValue.lo = N3.frac (94408599075) (68719476736) := by simp only [q11EdgeS005G006082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G006082F04AtanValue.hi = N3.frac (755268792601) (549755813888) := by simp only [q11EdgeS005G006082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3878786436383 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1679763180831 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F04LogValue.lo) - (1 : Rat)) = N3.frac (1679763180831) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (53300358209071649290021 : Int) * (1679763180831 : Int) * (20483381524502112851480060887040000 : Int) = (89531979244701896130988957786787451 : Int) * 9314763485464078645000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F04LogValue.lo) - (1 : Rat))) = N3.frac (89531979244701896130988957786787451) (20483381524502112851480060887040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1000165113501079729076174848 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2127301163170000000 : Int) * (94408599075 : Int) * (1000165113501079729076174848 : Int) = (1569027520511700672404296875 : Int) * 1862952697092815729 * 68719476736 := by decide +kernel
  have hBridge52 : (q11EdgeS005G006082Y * q11EdgeS005G006082F04AtanValue.lo) = N3.frac (1569027520511700672404296875) (1000165113501079729076174848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1000165113501079729076174848 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((89531979244701896130988957786787451 : Int) * 1000165113501079729076174848 + (1569027520511700672404296875 : Int) * 20483381524502112851480060887040000) * (20483381524502112851480060887040000 : Int) = (121665662864781525901828957786787451 : Int) * 20483381524502112851480060887040000 * 1000165113501079729076174848 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F04AtanValue.lo)) = N3.frac (121665662864781525901828957786787451) (20483381524502112851480060887040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3878786436385 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1679763180833 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F04LogValue.hi) - (1 : Rat)) = N3.frac (1679763180833) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (53300358209071649290021 : Int) * (1679763180833 : Int) * (20483381524502112851480060887040000 : Int) = (89531979244808496847407101085367493 : Int) * 9314763485464078645000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F04LogValue.hi) - (1 : Rat))) = N3.frac (89531979244808496847407101085367493) (20483381524502112851480060887040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (8001320908008637832609398784 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2127301163170000000 : Int) * (755268792601 : Int) * (8001320908008637832609398784 : Int) = (12552220164110224919571640625 : Int) * 1862952697092815729 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G006082Y * q11EdgeS005G006082F04AtanValue.hi) = N3.frac (12552220164110224919571640625) (8001320908008637832609398784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (8001320908008637832609398784 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((89531979244808496847407101085367493 : Int) * 8001320908008637832609398784 + (12552220164110224919571640625 : Int) * 20483381524502112851480060887040000) * (20483381524502112851480060887040000 : Int) = (121665662864930672641510501085367493 : Int) * 20483381524502112851480060887040000 * 8001320908008637832609398784 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F04AtanValue.hi)) = N3.frac (121665662864930672641510501085367493) (20483381524502112851480060887040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (20483381524502112851480060887040000 : Nat) := by decide +kernel
  have hInt79 : (6530797215336 : Int) * 20483381524502112851480060887040000 ≤ (121665662864781525901828957786787451 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (121665662864781525901828957786787451 : Int) * 1099511627776 < ((6530797215336 : Int)+1) * 20483381524502112851480060887040000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F04AtanValue.lo))) = N3.frac (6530797215336) 1099511627776 := root129_rdn_cert (6530797215336 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (20483381524502112851480060887040000 : Nat) := by decide +kernel
  have hInt83 : ((6530797215345 : Int)-1) * 20483381524502112851480060887040000 < (121665662864930672641510501085367493 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (121665662864930672641510501085367493 : Int) * 1099511627776 ≤ (6530797215345 : Int) * 20483381524502112851480060887040000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F04AtanValue.hi))) = N3.frac (6530797215345) 1099511627776 := root129_rup_cert (6530797215345 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G006082F04.g.lo = N3.frac (816349651917) (137438953472) := by simp only [q11EdgeS005G006082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (6530797215336 : Int) * 137438953472 = (816349651917 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F04AtanValue.lo))) = q11EdgeS005G006082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G006082F04.g.hi = N3.frac (6530797215345) (1099511627776) := by simp only [q11EdgeS005G006082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6530797215345 : Int) * 1099511627776 = (6530797215345 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F04AtanValue.hi))) = q11EdgeS005G006082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G006082F04.l.lo = N3.frac (3878786436383) (2199023255552) := by simp only [q11EdgeS005G006082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3878786436383 : Int) * 2199023255552 = (3878786436383 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F04LogValue.lo) = q11EdgeS005G006082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G006082F04.l.hi = N3.frac (3878786436385) (2199023255552) := by simp only [q11EdgeS005G006082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3878786436385 : Int) * 2199023255552 = (3878786436385 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F04LogValue.hi) = q11EdgeS005G006082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G006082F04.a.lo = N3.frac (94408599075) (68719476736) := by simp only [q11EdgeS005G006082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (94408599075 : Int) * 68719476736 = (94408599075 : Int) * 68719476736 := by decide +kernel
  have hBridge110 : q11EdgeS005G006082F04AtanValue.lo = q11EdgeS005G006082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G006082F04.a.hi = N3.frac (755268792601) (549755813888) := by simp only [q11EdgeS005G006082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (755268792601 : Int) * 549755813888 = (755268792601 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G006082F04AtanValue.hi = q11EdgeS005G006082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G006082F04_exact : edge (q11EdgeS005G006082X + frequencyEdge 4) q11EdgeS005G006082Y = q11EdgeS005G006082F04 := by
  rw [q11EdgeS005G006082F04U_exact]
  exact q11EdgeS005G006082F04AtU_exact

end Li2Lean.P0.Q11Data
end
