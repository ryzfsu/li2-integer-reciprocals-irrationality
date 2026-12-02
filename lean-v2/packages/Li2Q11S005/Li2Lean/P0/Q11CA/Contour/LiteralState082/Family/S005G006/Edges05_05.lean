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

def q11EdgeS005G006082P05U : Rat := ((1616752237351113286573 : Rat) / 4657381742732039322500)
def q11EdgeS005G006082P05LogArgument : Rat := ((30897701789632549079943545167610093622084329 : Rat) / 21691204697533727714610981159686259006250000)
def q11EdgeS005G006082P05AtanArgument : Rat := ((1616752237351113286573 : Rat) / 5318252907925000000000)
theorem q11EdgeS005G006082P05U_exact : q11EdgeS005G006082X - pinnedEdge 5 = q11EdgeS005G006082P05U := by
  have hBridge1 : q11EdgeS005G006082X = N3.frac (11383922524483295387521) (9314763485464078645000) := by simp only [q11EdgeS005G006082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4657381742732039322500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11383922524483295387521 : Int) * 32 - (28 : Int) * 9314763485464078645000) * (4657381742732039322500 : Int) = (1616752237351113286573 : Int) * 9314763485464078645000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082X - pinnedEdge 5) = N3.frac (1616752237351113286573) (4657381742732039322500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G006082P05U = N3.frac (1616752237351113286573) (4657381742732039322500) := by simp only [q11EdgeS005G006082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4657381742732039322500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4657381742732039322500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1616752237351113286573 : Int) * 4657381742732039322500 = (1616752237351113286573 : Int) * 4657381742732039322500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G006082X - pinnedEdge 5) = q11EdgeS005G006082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G006082P05LogArgument_exact : q11EdgeS005G006082P05U ^ 2 + q11EdgeS005G006082Y ^ 2 = q11EdgeS005G006082P05LogArgument := by
  have hBridge1 : q11EdgeS005G006082P05U = N3.frac (1616752237351113286573) (4657381742732039322500) := by simp only [q11EdgeS005G006082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4657381742732039322500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (4657381742732039322500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (21691204697533727714610981159686259006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1616752237351113286573 : Int) * (1616752237351113286573 : Int) * (21691204697533727714610981159686259006250000 : Int) = (2613887796979830552137920167610093622084329 : Int) * 4657381742732039322500 * 4657381742732039322500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P05U * q11EdgeS005G006082P05U) = N3.frac (2613887796979830552137920167610093622084329) (21691204697533727714610981159686259006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P05U ^ 2) = (q11EdgeS005G006082P05U * q11EdgeS005G006082P05U) := pow_two q11EdgeS005G006082P05U
  have hBridge8 : (q11EdgeS005G006082P05U ^ 2) = N3.frac (2613887796979830552137920167610093622084329) (21691204697533727714610981159686259006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082Y = N3.frac (2127301163170000000) (1862952697092815729) := by simp only [q11EdgeS005G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3470592751605396434337756985549801441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2127301163170000000 : Int) * (2127301163170000000 : Int) * (3470592751605396434337756985549801441 : Int) = (4525410238824434964448900000000000000 : Int) * 1862952697092815729 * 1862952697092815729 := by decide +kernel
  have hBridge14 : (q11EdgeS005G006082Y * q11EdgeS005G006082Y) = N3.frac (4525410238824434964448900000000000000) (3470592751605396434337756985549801441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G006082Y ^ 2) = (q11EdgeS005G006082Y * q11EdgeS005G006082Y) := pow_two q11EdgeS005G006082Y
  have hBridge16 : (q11EdgeS005G006082Y ^ 2) = N3.frac (4525410238824434964448900000000000000) (3470592751605396434337756985549801441) := hBridge15.trans hBridge14
  have hInt17 : (21691204697533727714610981159686259006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3470592751605396434337756985549801441 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (21691204697533727714610981159686259006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((2613887796979830552137920167610093622084329 : Int) * 3470592751605396434337756985549801441 + (4525410238824434964448900000000000000 : Int) * 21691204697533727714610981159686259006250000) * (21691204697533727714610981159686259006250000 : Int) = (30897701789632549079943545167610093622084329 : Int) * 21691204697533727714610981159686259006250000 * 3470592751605396434337756985549801441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G006082P05U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = N3.frac (30897701789632549079943545167610093622084329) (21691204697533727714610981159686259006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G006082P05LogArgument = N3.frac (30897701789632549079943545167610093622084329) (21691204697533727714610981159686259006250000) := by simp only [q11EdgeS005G006082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (21691204697533727714610981159686259006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (21691204697533727714610981159686259006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (30897701789632549079943545167610093622084329 : Int) * 21691204697533727714610981159686259006250000 = (30897701789632549079943545167610093622084329 : Int) * 21691204697533727714610981159686259006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G006082P05U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = q11EdgeS005G006082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G006082P05AtanArgument_exact : q11EdgeS005G006082P05U / q11EdgeS005G006082Y = q11EdgeS005G006082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G006082P05U = N3.frac (1616752237351113286573) (4657381742732039322500) := by simp only [q11EdgeS005G006082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082Y = N3.frac (2127301163170000000) (1862952697092815729) := by simp only [q11EdgeS005G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4657381742732039322500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5318252907925000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2127301163170000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1616752237351113286573 : Int) * 1862952697092815729 * (5318252907925000000000 : Int) = (1616752237351113286573 : Int) * 4657381742732039322500 * (2127301163170000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P05U / q11EdgeS005G006082Y) = N3.frac (1616752237351113286573) (5318252907925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G006082P05AtanArgument = N3.frac (1616752237351113286573) (5318252907925000000000) := by simp only [q11EdgeS005G006082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (5318252907925000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5318252907925000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1616752237351113286573 : Int) * 5318252907925000000000 = (1616752237351113286573 : Int) * 5318252907925000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082P05U / q11EdgeS005G006082Y) = q11EdgeS005G006082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G006082P05LogK : Int := 1
def q11EdgeS005G006082P05LogDown : Rat := ((391545592591 : Rat) / 549755813888)
def q11EdgeS005G006082P05LogUp : Rat := ((783091185183 : Rat) / 1099511627776)
def q11EdgeS005G006082P05LogY : Rat := ((-158210221297 : Rat) / 941301406479)
theorem q11EdgeS005G006082P05LogK_exact : logRed q11EdgeS005G006082P05LogArgument = q11EdgeS005G006082P05LogK := by
  have hBridge1 : q11EdgeS005G006082P05LogArgument = N3.frac (30897701789632549079943545167610093622084329) (21691204697533727714610981159686259006250000) := by simp only [q11EdgeS005G006082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (21691204697533727714610981159686259006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-7548932088693339363499222760763646423130231 : Int) * 30897701789632549079943545167610093622084329 + (10752959817540908419675567220266226520968933 : Int) * 21691204697533727714610981159686259006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G006082P05LogArgument.num = (30897701789632549079943545167610093622084329 : Int) ∧ q11EdgeS005G006082P05LogArgument.den = (21691204697533727714610981159686259006250000 : Nat) := N3.canonical hInt2 (-7548932088693339363499222760763646423130231) (10752959817540908419675567220266226520968933) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 30897701789632549079943545167610093622084329 := by decide +kernel
  have hInt6 : (30897701789632549079943545167610093622084329 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 30897701789632549079943545167610093622084329 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 143 ≤ 21691204697533727714610981159686259006250000 := by decide +kernel
  have hInt9 : (21691204697533727714610981159686259006250000 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 21691204697533727714610981159686259006250000 = 143 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (21691204697533727714610981159686259006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (43382409395067455429221962319372518012500000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (30897701789632549079943545167610093622084329 : Int) * 1 * (43382409395067455429221962319372518012500000 : Int) = (30897701789632549079943545167610093622084329 : Int) * 21691204697533727714610981159686259006250000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082P05LogArgument / pow2z (1 : Int)) = N3.frac (30897701789632549079943545167610093622084329) (43382409395067455429221962319372518012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (43382409395067455429221962319372518012500000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (30897701789632549079943545167610093622084329 : Int) * 3 ≤ (4 : Int) * 43382409395067455429221962319372518012500000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G006082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (43382409395067455429221962319372518012500000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 43382409395067455429221962319372518012500000 ≤ (30897701789632549079943545167610093622084329 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G006082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 143 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G006082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G006082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 30897701789632549079943545167610093622084329 : Int) - (Nat.log2 21691204697533727714610981159686259006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G006082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G006082P05LogDown_exact : rdn (q11EdgeS005G006082P05LogArgument / pow2z q11EdgeS005G006082P05LogK) = q11EdgeS005G006082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G006082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G006082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P05LogArgument = N3.frac (30897701789632549079943545167610093622084329) (21691204697533727714610981159686259006250000) := by simp only [q11EdgeS005G006082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (21691204697533727714610981159686259006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (43382409395067455429221962319372518012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30897701789632549079943545167610093622084329 : Int) * 1 * (43382409395067455429221962319372518012500000 : Int) = (30897701789632549079943545167610093622084329 : Int) * 21691204697533727714610981159686259006250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P05LogArgument / pow2z q11EdgeS005G006082P05LogK) = N3.frac (30897701789632549079943545167610093622084329) (43382409395067455429221962319372518012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (43382409395067455429221962319372518012500000 : Nat) := by decide +kernel
  have hInt17 : (783091185182 : Int) * 43382409395067455429221962319372518012500000 ≤ (30897701789632549079943545167610093622084329 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (30897701789632549079943545167610093622084329 : Int) * 1099511627776 < ((783091185182 : Int)+1) * 43382409395067455429221962319372518012500000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G006082P05LogArgument / pow2z q11EdgeS005G006082P05LogK)) = N3.frac (783091185182) 1099511627776 := root129_rdn_cert (783091185182 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082P05LogDown = N3.frac (391545592591) (549755813888) := by simp only [q11EdgeS005G006082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (783091185182 : Int) * 549755813888 = (391545592591 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G006082P05LogArgument / pow2z q11EdgeS005G006082P05LogK)) = q11EdgeS005G006082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082P05LogUp_exact : rup (q11EdgeS005G006082P05LogArgument / pow2z q11EdgeS005G006082P05LogK) = q11EdgeS005G006082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G006082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G006082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P05LogArgument = N3.frac (30897701789632549079943545167610093622084329) (21691204697533727714610981159686259006250000) := by simp only [q11EdgeS005G006082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (21691204697533727714610981159686259006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (43382409395067455429221962319372518012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30897701789632549079943545167610093622084329 : Int) * 1 * (43382409395067455429221962319372518012500000 : Int) = (30897701789632549079943545167610093622084329 : Int) * 21691204697533727714610981159686259006250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P05LogArgument / pow2z q11EdgeS005G006082P05LogK) = N3.frac (30897701789632549079943545167610093622084329) (43382409395067455429221962319372518012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (43382409395067455429221962319372518012500000 : Nat) := by decide +kernel
  have hInt17 : ((783091185183 : Int)-1) * 43382409395067455429221962319372518012500000 < (30897701789632549079943545167610093622084329 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (30897701789632549079943545167610093622084329 : Int) * 1099511627776 ≤ (783091185183 : Int) * 43382409395067455429221962319372518012500000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G006082P05LogArgument / pow2z q11EdgeS005G006082P05LogK)) = N3.frac (783091185183) 1099511627776 := root129_rup_cert (783091185183 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082P05LogUp = N3.frac (783091185183) (1099511627776) := by simp only [q11EdgeS005G006082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (783091185183 : Int) * 1099511627776 = (783091185183 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G006082P05LogArgument / pow2z q11EdgeS005G006082P05LogK)) = q11EdgeS005G006082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082P05LogY_exact : logCoordinate q11EdgeS005G006082P05LogDown = q11EdgeS005G006082P05LogY := by
  have hBridge1 : q11EdgeS005G006082P05LogDown = N3.frac (391545592591) (549755813888) := by simp only [q11EdgeS005G006082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((391545592591 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-158210221297 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082P05LogDown - (1 : Rat)) = N3.frac (-158210221297) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((391545592591 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (941301406479 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082P05LogDown + (1 : Rat)) = N3.frac (941301406479) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-158210221297 : Int) * 549755813888 * (941301406479 : Int) = (-158210221297 : Int) * 549755813888 * (941301406479 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G006082P05LogDown - (1 : Rat)) / (q11EdgeS005G006082P05LogDown + (1 : Rat))) = N3.frac (-158210221297) (941301406479) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G006082P05LogDown = ((q11EdgeS005G006082P05LogDown - (1 : Rat)) / (q11EdgeS005G006082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G006082P05LogDown = N3.frac (-158210221297) (941301406479) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G006082P05LogY = N3.frac (-158210221297) (941301406479) := by simp only [q11EdgeS005G006082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-158210221297 : Int) * 941301406479 = (-158210221297 : Int) * 941301406479 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G006082P05LogDown = q11EdgeS005G006082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G006082P05LogH0 : Rat := ((10108087665282566007033865881545177880608508549494211846083661034646712355537266852441169980683890792711535404369982389852 : Rat) / 10012176819211216259094507253365122535974733293195548065911434696761996236049144706427308527928003988472611084448375158685)
def q11EdgeS005G006082P05LogH1 : Rat := ((3831763058128027677798854924747075963110760357735257096708539116022055257876415583718349059868063 : Rat) / 11299808815878172838729999213704257490954389453252146422333310352147989180753933065632034879668285)
def q11EdgeS005G006082P05LogH2 : Rat := ((2603231532178505004524562276784275275632201863233538363515908038630921952 : Rat) / 12753038782774659810004299587681333256966028944756607024826774893004913885)
def q11EdgeS005G006082P05LogH3 : Rat := ((420477657477070995122855841326599067769137588315 : Rat) / 2878632742288832986587105061358726000996868131097)
def q11EdgeS005G006082P05LogH4 : Rat := ((369326147531051512081916 : Rat) / 3248843905410926471650617)
def q11EdgeS005G006082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082P05LogP1 : Rat := ((25030474122845712362209 : Rat) / 886048337839343583177441)
def q11EdgeS005G006082P05LogP2 : Rat := ((626524634814448833678570959910589126811359681 : Rat) / 785081656987863541796483198552379818453691308481)
def q11EdgeS005G006082P05LogP3 : Rat := ((15682208659048421431975611081517369773955727840773140733753650695329 : Rat) / 695620297242254171454779977509890904925419760623087655899642266891177121)
def q11EdgeS005G006082P05LogP4 : Rat := ((392533118029378471527713991282405593073930167343743670567291005527282640245162143952421761 : Rat) / 616353208138809427567090866202050408597512151995571623036362382844435773495669076307201902527361)
def q11EdgeS005G006082P05LogP5 : Rat := ((9825290053194299577812248738827379639922254353871292516135654704026863075010763857173666095586394353201565630049 : Rat) / 546118735593339068677882213819915774689530906901575349049714619823381612875407893077853192432436581189415150060820463201)
def q11EdgeS005G006082P05LogP6 : Rat := ((245931668425933288280620559793850670987351650028441499414546798308445073179925590714197903925195843717145699910313234842883885182418241 : Rat) / 483887597935402046452413023637409197528577872358793919670386904686480057445403313841550083017572866060703929508193513404178475881789032993848641)
theorem q11EdgeS005G006082P05LogH6_exact : hsum (q11EdgeS005G006082P05LogY ^ 2) 6 0 = q11EdgeS005G006082P05LogH6 := by
  have hBridge1 : q11EdgeS005G006082P05LogY = N3.frac (-158210221297) (941301406479) := by simp only [q11EdgeS005G006082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-158210221297 : Int) * (-158210221297 : Int) * (886048337839343583177441 : Int) = (25030474122845712362209 : Int) * 941301406479 * 941301406479 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogY) = N3.frac (25030474122845712362209) (886048337839343583177441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P05LogY ^ 2) = (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogY) := pow_two q11EdgeS005G006082P05LogY
  have hBridge8 : (q11EdgeS005G006082P05LogY ^ 2) = N3.frac (25030474122845712362209) (886048337839343583177441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G006082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G006082P05LogH5_exact : hsum (q11EdgeS005G006082P05LogY ^ 2) 5 1 = q11EdgeS005G006082P05LogH5 := by
  have hBridge1 : q11EdgeS005G006082P05LogY = N3.frac (-158210221297) (941301406479) := by simp only [q11EdgeS005G006082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-158210221297 : Int) * (-158210221297 : Int) * (886048337839343583177441 : Int) = (25030474122845712362209 : Int) * 941301406479 * 941301406479 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogY) = N3.frac (25030474122845712362209) (886048337839343583177441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P05LogY ^ 2) = (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogY) := pow_two q11EdgeS005G006082P05LogY
  have hBridge8 : (q11EdgeS005G006082P05LogY ^ 2) = N3.frac (25030474122845712362209) (886048337839343583177441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25030474122845712362209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 886048337839343583177441 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P05LogY ^ 2) * q11EdgeS005G006082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082P05LogY ^ 2) * q11EdgeS005G006082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082P05LogY ^ 2) * q11EdgeS005G006082P05LogH6)) = q11EdgeS005G006082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P05LogY ^ 2) 5 0 q11EdgeS005G006082P05LogH6 q11EdgeS005G006082P05LogH5 q11EdgeS005G006082P05LogH6_exact hBridge32
theorem q11EdgeS005G006082P05LogH4_exact : hsum (q11EdgeS005G006082P05LogY ^ 2) 4 2 = q11EdgeS005G006082P05LogH4 := by
  have hBridge1 : q11EdgeS005G006082P05LogY = N3.frac (-158210221297) (941301406479) := by simp only [q11EdgeS005G006082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-158210221297 : Int) * (-158210221297 : Int) * (886048337839343583177441 : Int) = (25030474122845712362209 : Int) * 941301406479 * 941301406479 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogY) = N3.frac (25030474122845712362209) (886048337839343583177441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P05LogY ^ 2) = (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogY) := pow_two q11EdgeS005G006082P05LogY
  have hBridge8 : (q11EdgeS005G006082P05LogY ^ 2) = N3.frac (25030474122845712362209) (886048337839343583177441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P05LogH4 = N3.frac (369326147531051512081916) (3248843905410926471650617) := by simp only [q11EdgeS005G006082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9746531716232779414951851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25030474122845712362209 : Int) * (1 : Int) * (9746531716232779414951851 : Int) = (25030474122845712362209 : Int) * 886048337839343583177441 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P05LogY ^ 2) * q11EdgeS005G006082P05LogH5) = N3.frac (25030474122845712362209) (9746531716232779414951851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9746531716232779414951851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3248843905410926471650617 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9746531716232779414951851 + (25030474122845712362209 : Int) * 9) * (3248843905410926471650617 : Int) = (369326147531051512081916 : Int) * 9 * 9746531716232779414951851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082P05LogY ^ 2) * q11EdgeS005G006082P05LogH5)) = N3.frac (369326147531051512081916) (3248843905410926471650617) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3248843905410926471650617 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3248843905410926471650617 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (369326147531051512081916 : Int) * 3248843905410926471650617 = (369326147531051512081916 : Int) * 3248843905410926471650617 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082P05LogY ^ 2) * q11EdgeS005G006082P05LogH5)) = q11EdgeS005G006082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P05LogY ^ 2) 4 1 q11EdgeS005G006082P05LogH5 q11EdgeS005G006082P05LogH4 q11EdgeS005G006082P05LogH5_exact hBridge32
theorem q11EdgeS005G006082P05LogH3_exact : hsum (q11EdgeS005G006082P05LogY ^ 2) 3 3 = q11EdgeS005G006082P05LogH3 := by
  have hBridge1 : q11EdgeS005G006082P05LogY = N3.frac (-158210221297) (941301406479) := by simp only [q11EdgeS005G006082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-158210221297 : Int) * (-158210221297 : Int) * (886048337839343583177441 : Int) = (25030474122845712362209 : Int) * 941301406479 * 941301406479 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogY) = N3.frac (25030474122845712362209) (886048337839343583177441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P05LogY ^ 2) = (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogY) := pow_two q11EdgeS005G006082P05LogY
  have hBridge8 : (q11EdgeS005G006082P05LogY ^ 2) = N3.frac (25030474122845712362209) (886048337839343583177441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P05LogH3 = N3.frac (420477657477070995122855841326599067769137588315) (2878632742288832986587105061358726000996868131097) := by simp only [q11EdgeS005G006082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P05LogH4 = N3.frac (369326147531051512081916) (3248843905410926471650617) := by simp only [q11EdgeS005G006082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3248843905410926471650617 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2878632742288832986587105061358726000996868131097 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25030474122845712362209 : Int) * (369326147531051512081916 : Int) * (2878632742288832986587105061358726000996868131097 : Int) = (9244408578666282753269403989638210483870712444 : Int) * 886048337839343583177441 * 3248843905410926471650617 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P05LogY ^ 2) * q11EdgeS005G006082P05LogH4) = N3.frac (9244408578666282753269403989638210483870712444) (2878632742288832986587105061358726000996868131097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2878632742288832986587105061358726000996868131097 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2878632742288832986587105061358726000996868131097 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2878632742288832986587105061358726000996868131097 + (9244408578666282753269403989638210483870712444 : Int) * 7) * (2878632742288832986587105061358726000996868131097 : Int) = (420477657477070995122855841326599067769137588315 : Int) * 7 * 2878632742288832986587105061358726000996868131097 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082P05LogY ^ 2) * q11EdgeS005G006082P05LogH4)) = N3.frac (420477657477070995122855841326599067769137588315) (2878632742288832986587105061358726000996868131097) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2878632742288832986587105061358726000996868131097 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2878632742288832986587105061358726000996868131097 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (420477657477070995122855841326599067769137588315 : Int) * 2878632742288832986587105061358726000996868131097 = (420477657477070995122855841326599067769137588315 : Int) * 2878632742288832986587105061358726000996868131097 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082P05LogY ^ 2) * q11EdgeS005G006082P05LogH4)) = q11EdgeS005G006082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P05LogY ^ 2) 3 2 q11EdgeS005G006082P05LogH4 q11EdgeS005G006082P05LogH3 q11EdgeS005G006082P05LogH4_exact hBridge32
theorem q11EdgeS005G006082P05LogH2_exact : hsum (q11EdgeS005G006082P05LogY ^ 2) 2 4 = q11EdgeS005G006082P05LogH2 := by
  have hBridge1 : q11EdgeS005G006082P05LogY = N3.frac (-158210221297) (941301406479) := by simp only [q11EdgeS005G006082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-158210221297 : Int) * (-158210221297 : Int) * (886048337839343583177441 : Int) = (25030474122845712362209 : Int) * 941301406479 * 941301406479 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogY) = N3.frac (25030474122845712362209) (886048337839343583177441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P05LogY ^ 2) = (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogY) := pow_two q11EdgeS005G006082P05LogY
  have hBridge8 : (q11EdgeS005G006082P05LogY ^ 2) = N3.frac (25030474122845712362209) (886048337839343583177441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P05LogH2 = N3.frac (2603231532178505004524562276784275275632201863233538363515908038630921952) (12753038782774659810004299587681333256966028944756607024826774893004913885) := by simp only [q11EdgeS005G006082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P05LogH3 = N3.frac (420477657477070995122855841326599067769137588315) (2878632742288832986587105061358726000996868131097) := by simp only [q11EdgeS005G006082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2878632742288832986587105061358726000996868131097 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2550607756554931962000859917536266651393205788951321404965354978600982777 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25030474122845712362209 : Int) * (420477657477070995122855841326599067769137588315 : Int) * (2550607756554931962000859917536266651393205788951321404965354978600982777 : Int) = (10524755124714608504740471849601724847799214856443391710110612005987835 : Int) * 886048337839343583177441 * 2878632742288832986587105061358726000996868131097 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P05LogY ^ 2) * q11EdgeS005G006082P05LogH3) = N3.frac (10524755124714608504740471849601724847799214856443391710110612005987835) (2550607756554931962000859917536266651393205788951321404965354978600982777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2550607756554931962000859917536266651393205788951321404965354978600982777 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12753038782774659810004299587681333256966028944756607024826774893004913885 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2550607756554931962000859917536266651393205788951321404965354978600982777 + (10524755124714608504740471849601724847799214856443391710110612005987835 : Int) * 5) * (12753038782774659810004299587681333256966028944756607024826774893004913885 : Int) = (2603231532178505004524562276784275275632201863233538363515908038630921952 : Int) * 5 * 2550607756554931962000859917536266651393205788951321404965354978600982777 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082P05LogY ^ 2) * q11EdgeS005G006082P05LogH3)) = N3.frac (2603231532178505004524562276784275275632201863233538363515908038630921952) (12753038782774659810004299587681333256966028944756607024826774893004913885) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12753038782774659810004299587681333256966028944756607024826774893004913885 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12753038782774659810004299587681333256966028944756607024826774893004913885 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2603231532178505004524562276784275275632201863233538363515908038630921952 : Int) * 12753038782774659810004299587681333256966028944756607024826774893004913885 = (2603231532178505004524562276784275275632201863233538363515908038630921952 : Int) * 12753038782774659810004299587681333256966028944756607024826774893004913885 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082P05LogY ^ 2) * q11EdgeS005G006082P05LogH3)) = q11EdgeS005G006082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P05LogY ^ 2) 2 3 q11EdgeS005G006082P05LogH3 q11EdgeS005G006082P05LogH2 q11EdgeS005G006082P05LogH3_exact hBridge32
theorem q11EdgeS005G006082P05LogH1_exact : hsum (q11EdgeS005G006082P05LogY ^ 2) 1 5 = q11EdgeS005G006082P05LogH1 := by
  have hBridge1 : q11EdgeS005G006082P05LogY = N3.frac (-158210221297) (941301406479) := by simp only [q11EdgeS005G006082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-158210221297 : Int) * (-158210221297 : Int) * (886048337839343583177441 : Int) = (25030474122845712362209 : Int) * 941301406479 * 941301406479 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogY) = N3.frac (25030474122845712362209) (886048337839343583177441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P05LogY ^ 2) = (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogY) := pow_two q11EdgeS005G006082P05LogY
  have hBridge8 : (q11EdgeS005G006082P05LogY ^ 2) = N3.frac (25030474122845712362209) (886048337839343583177441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P05LogH1 = N3.frac (3831763058128027677798854924747075963110760357735257096708539116022055257876415583718349059868063) (11299808815878172838729999213704257490954389453252146422333310352147989180753933065632034879668285) := by simp only [q11EdgeS005G006082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P05LogH2 = N3.frac (2603231532178505004524562276784275275632201863233538363515908038630921952) (12753038782774659810004299587681333256966028944756607024826774893004913885) := by simp only [q11EdgeS005G006082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12753038782774659810004299587681333256966028944756607024826774893004913885 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11299808815878172838729999213704257490954389453252146422333310352147989180753933065632034879668285 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25030474122845712362209 : Int) * (2603231532178505004524562276784275275632201863233538363515908038630921952 : Int) * (11299808815878172838729999213704257490954389453252146422333310352147989180753933065632034879668285 : Int) = (65160119501970064888855186845656799459297206651208289264102331972725530958437895174337433311968 : Int) * 886048337839343583177441 * 12753038782774659810004299587681333256966028944756607024826774893004913885 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P05LogY ^ 2) * q11EdgeS005G006082P05LogH2) = N3.frac (65160119501970064888855186845656799459297206651208289264102331972725530958437895174337433311968) (11299808815878172838729999213704257490954389453252146422333310352147989180753933065632034879668285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11299808815878172838729999213704257490954389453252146422333310352147989180753933065632034879668285 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11299808815878172838729999213704257490954389453252146422333310352147989180753933065632034879668285 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11299808815878172838729999213704257490954389453252146422333310352147989180753933065632034879668285 + (65160119501970064888855186845656799459297206651208289264102331972725530958437895174337433311968 : Int) * 3) * (11299808815878172838729999213704257490954389453252146422333310352147989180753933065632034879668285 : Int) = (3831763058128027677798854924747075963110760357735257096708539116022055257876415583718349059868063 : Int) * 3 * 11299808815878172838729999213704257490954389453252146422333310352147989180753933065632034879668285 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082P05LogY ^ 2) * q11EdgeS005G006082P05LogH2)) = N3.frac (3831763058128027677798854924747075963110760357735257096708539116022055257876415583718349059868063) (11299808815878172838729999213704257490954389453252146422333310352147989180753933065632034879668285) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11299808815878172838729999213704257490954389453252146422333310352147989180753933065632034879668285 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11299808815878172838729999213704257490954389453252146422333310352147989180753933065632034879668285 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3831763058128027677798854924747075963110760357735257096708539116022055257876415583718349059868063 : Int) * 11299808815878172838729999213704257490954389453252146422333310352147989180753933065632034879668285 = (3831763058128027677798854924747075963110760357735257096708539116022055257876415583718349059868063 : Int) * 11299808815878172838729999213704257490954389453252146422333310352147989180753933065632034879668285 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082P05LogY ^ 2) * q11EdgeS005G006082P05LogH2)) = q11EdgeS005G006082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P05LogY ^ 2) 1 4 q11EdgeS005G006082P05LogH2 q11EdgeS005G006082P05LogH1 q11EdgeS005G006082P05LogH2_exact hBridge32
theorem q11EdgeS005G006082P05LogH0_exact : hsum (q11EdgeS005G006082P05LogY ^ 2) 0 6 = q11EdgeS005G006082P05LogH0 := by
  have hBridge1 : q11EdgeS005G006082P05LogY = N3.frac (-158210221297) (941301406479) := by simp only [q11EdgeS005G006082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-158210221297 : Int) * (-158210221297 : Int) * (886048337839343583177441 : Int) = (25030474122845712362209 : Int) * 941301406479 * 941301406479 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogY) = N3.frac (25030474122845712362209) (886048337839343583177441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P05LogY ^ 2) = (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogY) := pow_two q11EdgeS005G006082P05LogY
  have hBridge8 : (q11EdgeS005G006082P05LogY ^ 2) = N3.frac (25030474122845712362209) (886048337839343583177441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P05LogH0 = N3.frac (10108087665282566007033865881545177880608508549494211846083661034646712355537266852441169980683890792711535404369982389852) (10012176819211216259094507253365122535974733293195548065911434696761996236049144706427308527928003988472611084448375158685) := by simp only [q11EdgeS005G006082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P05LogH1 = N3.frac (3831763058128027677798854924747075963110760357735257096708539116022055257876415583718349059868063) (11299808815878172838729999213704257490954389453252146422333310352147989180753933065632034879668285) := by simp only [q11EdgeS005G006082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11299808815878172838729999213704257490954389453252146422333310352147989180753933065632034879668285 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10012176819211216259094507253365122535974733293195548065911434696761996236049144706427308527928003988472611084448375158685 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25030474122845712362209 : Int) * (3831763058128027677798854924747075963110760357735257096708539116022055257876415583718349059868063 : Int) * (10012176819211216259094507253365122535974733293195548065911434696761996236049144706427308527928003988472611084448375158685 : Int) = (95910846071349747939358628180055344633775256298663780172226337884716119488122146013861452755886804238924319921607231167 : Int) * 886048337839343583177441 * 11299808815878172838729999213704257490954389453252146422333310352147989180753933065632034879668285 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P05LogY ^ 2) * q11EdgeS005G006082P05LogH1) = N3.frac (95910846071349747939358628180055344633775256298663780172226337884716119488122146013861452755886804238924319921607231167) (10012176819211216259094507253365122535974733293195548065911434696761996236049144706427308527928003988472611084448375158685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10012176819211216259094507253365122535974733293195548065911434696761996236049144706427308527928003988472611084448375158685 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10012176819211216259094507253365122535974733293195548065911434696761996236049144706427308527928003988472611084448375158685 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10012176819211216259094507253365122535974733293195548065911434696761996236049144706427308527928003988472611084448375158685 + (95910846071349747939358628180055344633775256298663780172226337884716119488122146013861452755886804238924319921607231167 : Int) * 1) * (10012176819211216259094507253365122535974733293195548065911434696761996236049144706427308527928003988472611084448375158685 : Int) = (10108087665282566007033865881545177880608508549494211846083661034646712355537266852441169980683890792711535404369982389852 : Int) * 1 * 10012176819211216259094507253365122535974733293195548065911434696761996236049144706427308527928003988472611084448375158685 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082P05LogY ^ 2) * q11EdgeS005G006082P05LogH1)) = N3.frac (10108087665282566007033865881545177880608508549494211846083661034646712355537266852441169980683890792711535404369982389852) (10012176819211216259094507253365122535974733293195548065911434696761996236049144706427308527928003988472611084448375158685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10012176819211216259094507253365122535974733293195548065911434696761996236049144706427308527928003988472611084448375158685 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10012176819211216259094507253365122535974733293195548065911434696761996236049144706427308527928003988472611084448375158685 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10108087665282566007033865881545177880608508549494211846083661034646712355537266852441169980683890792711535404369982389852 : Int) * 10012176819211216259094507253365122535974733293195548065911434696761996236049144706427308527928003988472611084448375158685 = (10108087665282566007033865881545177880608508549494211846083661034646712355537266852441169980683890792711535404369982389852 : Int) * 10012176819211216259094507253365122535974733293195548065911434696761996236049144706427308527928003988472611084448375158685 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082P05LogY ^ 2) * q11EdgeS005G006082P05LogH1)) = q11EdgeS005G006082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P05LogY ^ 2) 0 5 q11EdgeS005G006082P05LogH1 q11EdgeS005G006082P05LogH0 q11EdgeS005G006082P05LogH1_exact hBridge32
theorem q11EdgeS005G006082P05LogP0_exact : (q11EdgeS005G006082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G006082P05LogP0 := by
  have hBridge1 : q11EdgeS005G006082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G006082P05LogP1_exact : (q11EdgeS005G006082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G006082P05LogP1 := by
  have hBridge1 : q11EdgeS005G006082P05LogP1 = N3.frac (25030474122845712362209) (886048337839343583177441) := by simp only [q11EdgeS005G006082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P05LogY = N3.frac (-158210221297) (941301406479) := by simp only [q11EdgeS005G006082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-158210221297 : Int) * (-158210221297 : Int) * (886048337839343583177441 : Int) = (25030474122845712362209 : Int) * 941301406479 * 941301406479 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogY) = N3.frac (25030474122845712362209) (886048337839343583177441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P05LogY ^ 2) = (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogY) := pow_two q11EdgeS005G006082P05LogY
  have hBridge10 : (q11EdgeS005G006082P05LogY ^ 2) = N3.frac (25030474122845712362209) (886048337839343583177441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (25030474122845712362209 : Int) * (886048337839343583177441 : Int) = (25030474122845712362209 : Int) * 1 * 886048337839343583177441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P05LogP0 * (q11EdgeS005G006082P05LogY ^ 2)) = N3.frac (25030474122845712362209) (886048337839343583177441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25030474122845712362209 : Int) * 886048337839343583177441 = (25030474122845712362209 : Int) * 886048337839343583177441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P05LogP0 * (q11EdgeS005G006082P05LogY ^ 2)) = q11EdgeS005G006082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P05LogY ^ 2) 0 q11EdgeS005G006082P05LogP0 q11EdgeS005G006082P05LogP1 q11EdgeS005G006082P05LogP0_exact hBridge19
theorem q11EdgeS005G006082P05LogP2_exact : (q11EdgeS005G006082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G006082P05LogP2 := by
  have hBridge1 : q11EdgeS005G006082P05LogP2 = N3.frac (626524634814448833678570959910589126811359681) (785081656987863541796483198552379818453691308481) := by simp only [q11EdgeS005G006082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P05LogP1 = N3.frac (25030474122845712362209) (886048337839343583177441) := by simp only [q11EdgeS005G006082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P05LogY = N3.frac (-158210221297) (941301406479) := by simp only [q11EdgeS005G006082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-158210221297 : Int) * (-158210221297 : Int) * (886048337839343583177441 : Int) = (25030474122845712362209 : Int) * 941301406479 * 941301406479 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogY) = N3.frac (25030474122845712362209) (886048337839343583177441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P05LogY ^ 2) = (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogY) := pow_two q11EdgeS005G006082P05LogY
  have hBridge10 : (q11EdgeS005G006082P05LogY ^ 2) = N3.frac (25030474122845712362209) (886048337839343583177441) := hBridge9.trans hBridge8
  have hInt11 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (785081656987863541796483198552379818453691308481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (25030474122845712362209 : Int) * (25030474122845712362209 : Int) * (785081656987863541796483198552379818453691308481 : Int) = (626524634814448833678570959910589126811359681 : Int) * 886048337839343583177441 * 886048337839343583177441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P05LogP1 * (q11EdgeS005G006082P05LogY ^ 2)) = N3.frac (626524634814448833678570959910589126811359681) (785081656987863541796483198552379818453691308481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (785081656987863541796483198552379818453691308481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (785081656987863541796483198552379818453691308481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (626524634814448833678570959910589126811359681 : Int) * 785081656987863541796483198552379818453691308481 = (626524634814448833678570959910589126811359681 : Int) * 785081656987863541796483198552379818453691308481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P05LogP1 * (q11EdgeS005G006082P05LogY ^ 2)) = q11EdgeS005G006082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P05LogY ^ 2) 1 q11EdgeS005G006082P05LogP1 q11EdgeS005G006082P05LogP2 q11EdgeS005G006082P05LogP1_exact hBridge19
theorem q11EdgeS005G006082P05LogP3_exact : (q11EdgeS005G006082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G006082P05LogP3 := by
  have hBridge1 : q11EdgeS005G006082P05LogP3 = N3.frac (15682208659048421431975611081517369773955727840773140733753650695329) (695620297242254171454779977509890904925419760623087655899642266891177121) := by simp only [q11EdgeS005G006082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P05LogP2 = N3.frac (626524634814448833678570959910589126811359681) (785081656987863541796483198552379818453691308481) := by simp only [q11EdgeS005G006082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P05LogY = N3.frac (-158210221297) (941301406479) := by simp only [q11EdgeS005G006082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-158210221297 : Int) * (-158210221297 : Int) * (886048337839343583177441 : Int) = (25030474122845712362209 : Int) * 941301406479 * 941301406479 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogY) = N3.frac (25030474122845712362209) (886048337839343583177441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P05LogY ^ 2) = (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogY) := pow_two q11EdgeS005G006082P05LogY
  have hBridge10 : (q11EdgeS005G006082P05LogY ^ 2) = N3.frac (25030474122845712362209) (886048337839343583177441) := hBridge9.trans hBridge8
  have hInt11 : (785081656987863541796483198552379818453691308481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (695620297242254171454779977509890904925419760623087655899642266891177121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (626524634814448833678570959910589126811359681 : Int) * (25030474122845712362209 : Int) * (695620297242254171454779977509890904925419760623087655899642266891177121 : Int) = (15682208659048421431975611081517369773955727840773140733753650695329 : Int) * 785081656987863541796483198552379818453691308481 * 886048337839343583177441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P05LogP2 * (q11EdgeS005G006082P05LogY ^ 2)) = N3.frac (15682208659048421431975611081517369773955727840773140733753650695329) (695620297242254171454779977509890904925419760623087655899642266891177121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (695620297242254171454779977509890904925419760623087655899642266891177121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (695620297242254171454779977509890904925419760623087655899642266891177121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15682208659048421431975611081517369773955727840773140733753650695329 : Int) * 695620297242254171454779977509890904925419760623087655899642266891177121 = (15682208659048421431975611081517369773955727840773140733753650695329 : Int) * 695620297242254171454779977509890904925419760623087655899642266891177121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P05LogP2 * (q11EdgeS005G006082P05LogY ^ 2)) = q11EdgeS005G006082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P05LogY ^ 2) 2 q11EdgeS005G006082P05LogP2 q11EdgeS005G006082P05LogP3 q11EdgeS005G006082P05LogP2_exact hBridge19
theorem q11EdgeS005G006082P05LogP4_exact : (q11EdgeS005G006082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G006082P05LogP4 := by
  have hBridge1 : q11EdgeS005G006082P05LogP4 = N3.frac (392533118029378471527713991282405593073930167343743670567291005527282640245162143952421761) (616353208138809427567090866202050408597512151995571623036362382844435773495669076307201902527361) := by simp only [q11EdgeS005G006082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P05LogP3 = N3.frac (15682208659048421431975611081517369773955727840773140733753650695329) (695620297242254171454779977509890904925419760623087655899642266891177121) := by simp only [q11EdgeS005G006082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P05LogY = N3.frac (-158210221297) (941301406479) := by simp only [q11EdgeS005G006082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-158210221297 : Int) * (-158210221297 : Int) * (886048337839343583177441 : Int) = (25030474122845712362209 : Int) * 941301406479 * 941301406479 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogY) = N3.frac (25030474122845712362209) (886048337839343583177441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P05LogY ^ 2) = (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogY) := pow_two q11EdgeS005G006082P05LogY
  have hBridge10 : (q11EdgeS005G006082P05LogY ^ 2) = N3.frac (25030474122845712362209) (886048337839343583177441) := hBridge9.trans hBridge8
  have hInt11 : (695620297242254171454779977509890904925419760623087655899642266891177121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (616353208138809427567090866202050408597512151995571623036362382844435773495669076307201902527361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15682208659048421431975611081517369773955727840773140733753650695329 : Int) * (25030474122845712362209 : Int) * (616353208138809427567090866202050408597512151995571623036362382844435773495669076307201902527361 : Int) = (392533118029378471527713991282405593073930167343743670567291005527282640245162143952421761 : Int) * 695620297242254171454779977509890904925419760623087655899642266891177121 * 886048337839343583177441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P05LogP3 * (q11EdgeS005G006082P05LogY ^ 2)) = N3.frac (392533118029378471527713991282405593073930167343743670567291005527282640245162143952421761) (616353208138809427567090866202050408597512151995571623036362382844435773495669076307201902527361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (616353208138809427567090866202050408597512151995571623036362382844435773495669076307201902527361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (616353208138809427567090866202050408597512151995571623036362382844435773495669076307201902527361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (392533118029378471527713991282405593073930167343743670567291005527282640245162143952421761 : Int) * 616353208138809427567090866202050408597512151995571623036362382844435773495669076307201902527361 = (392533118029378471527713991282405593073930167343743670567291005527282640245162143952421761 : Int) * 616353208138809427567090866202050408597512151995571623036362382844435773495669076307201902527361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P05LogP3 * (q11EdgeS005G006082P05LogY ^ 2)) = q11EdgeS005G006082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P05LogY ^ 2) 3 q11EdgeS005G006082P05LogP3 q11EdgeS005G006082P05LogP4 q11EdgeS005G006082P05LogP3_exact hBridge19
theorem q11EdgeS005G006082P05LogP5_exact : (q11EdgeS005G006082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G006082P05LogP5 := by
  have hBridge1 : q11EdgeS005G006082P05LogP5 = N3.frac (9825290053194299577812248738827379639922254353871292516135654704026863075010763857173666095586394353201565630049) (546118735593339068677882213819915774689530906901575349049714619823381612875407893077853192432436581189415150060820463201) := by simp only [q11EdgeS005G006082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P05LogP4 = N3.frac (392533118029378471527713991282405593073930167343743670567291005527282640245162143952421761) (616353208138809427567090866202050408597512151995571623036362382844435773495669076307201902527361) := by simp only [q11EdgeS005G006082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P05LogY = N3.frac (-158210221297) (941301406479) := by simp only [q11EdgeS005G006082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-158210221297 : Int) * (-158210221297 : Int) * (886048337839343583177441 : Int) = (25030474122845712362209 : Int) * 941301406479 * 941301406479 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogY) = N3.frac (25030474122845712362209) (886048337839343583177441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P05LogY ^ 2) = (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogY) := pow_two q11EdgeS005G006082P05LogY
  have hBridge10 : (q11EdgeS005G006082P05LogY ^ 2) = N3.frac (25030474122845712362209) (886048337839343583177441) := hBridge9.trans hBridge8
  have hInt11 : (616353208138809427567090866202050408597512151995571623036362382844435773495669076307201902527361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (546118735593339068677882213819915774689530906901575349049714619823381612875407893077853192432436581189415150060820463201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (392533118029378471527713991282405593073930167343743670567291005527282640245162143952421761 : Int) * (25030474122845712362209 : Int) * (546118735593339068677882213819915774689530906901575349049714619823381612875407893077853192432436581189415150060820463201 : Int) = (9825290053194299577812248738827379639922254353871292516135654704026863075010763857173666095586394353201565630049 : Int) * 616353208138809427567090866202050408597512151995571623036362382844435773495669076307201902527361 * 886048337839343583177441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P05LogP4 * (q11EdgeS005G006082P05LogY ^ 2)) = N3.frac (9825290053194299577812248738827379639922254353871292516135654704026863075010763857173666095586394353201565630049) (546118735593339068677882213819915774689530906901575349049714619823381612875407893077853192432436581189415150060820463201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (546118735593339068677882213819915774689530906901575349049714619823381612875407893077853192432436581189415150060820463201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (546118735593339068677882213819915774689530906901575349049714619823381612875407893077853192432436581189415150060820463201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9825290053194299577812248738827379639922254353871292516135654704026863075010763857173666095586394353201565630049 : Int) * 546118735593339068677882213819915774689530906901575349049714619823381612875407893077853192432436581189415150060820463201 = (9825290053194299577812248738827379639922254353871292516135654704026863075010763857173666095586394353201565630049 : Int) * 546118735593339068677882213819915774689530906901575349049714619823381612875407893077853192432436581189415150060820463201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P05LogP4 * (q11EdgeS005G006082P05LogY ^ 2)) = q11EdgeS005G006082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P05LogY ^ 2) 4 q11EdgeS005G006082P05LogP4 q11EdgeS005G006082P05LogP5 q11EdgeS005G006082P05LogP4_exact hBridge19
theorem q11EdgeS005G006082P05LogP6_exact : (q11EdgeS005G006082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G006082P05LogP6 := by
  have hBridge1 : q11EdgeS005G006082P05LogP6 = N3.frac (245931668425933288280620559793850670987351650028441499414546798308445073179925590714197903925195843717145699910313234842883885182418241) (483887597935402046452413023637409197528577872358793919670386904686480057445403313841550083017572866060703929508193513404178475881789032993848641) := by simp only [q11EdgeS005G006082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P05LogP5 = N3.frac (9825290053194299577812248738827379639922254353871292516135654704026863075010763857173666095586394353201565630049) (546118735593339068677882213819915774689530906901575349049714619823381612875407893077853192432436581189415150060820463201) := by simp only [q11EdgeS005G006082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P05LogY = N3.frac (-158210221297) (941301406479) := by simp only [q11EdgeS005G006082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-158210221297 : Int) * (-158210221297 : Int) * (886048337839343583177441 : Int) = (25030474122845712362209 : Int) * 941301406479 * 941301406479 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogY) = N3.frac (25030474122845712362209) (886048337839343583177441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P05LogY ^ 2) = (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogY) := pow_two q11EdgeS005G006082P05LogY
  have hBridge10 : (q11EdgeS005G006082P05LogY ^ 2) = N3.frac (25030474122845712362209) (886048337839343583177441) := hBridge9.trans hBridge8
  have hInt11 : (546118735593339068677882213819915774689530906901575349049714619823381612875407893077853192432436581189415150060820463201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (483887597935402046452413023637409197528577872358793919670386904686480057445403313841550083017572866060703929508193513404178475881789032993848641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9825290053194299577812248738827379639922254353871292516135654704026863075010763857173666095586394353201565630049 : Int) * (25030474122845712362209 : Int) * (483887597935402046452413023637409197528577872358793919670386904686480057445403313841550083017572866060703929508193513404178475881789032993848641 : Int) = (245931668425933288280620559793850670987351650028441499414546798308445073179925590714197903925195843717145699910313234842883885182418241 : Int) * 546118735593339068677882213819915774689530906901575349049714619823381612875407893077853192432436581189415150060820463201 * 886048337839343583177441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P05LogP5 * (q11EdgeS005G006082P05LogY ^ 2)) = N3.frac (245931668425933288280620559793850670987351650028441499414546798308445073179925590714197903925195843717145699910313234842883885182418241) (483887597935402046452413023637409197528577872358793919670386904686480057445403313841550083017572866060703929508193513404178475881789032993848641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (483887597935402046452413023637409197528577872358793919670386904686480057445403313841550083017572866060703929508193513404178475881789032993848641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (483887597935402046452413023637409197528577872358793919670386904686480057445403313841550083017572866060703929508193513404178475881789032993848641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (245931668425933288280620559793850670987351650028441499414546798308445073179925590714197903925195843717145699910313234842883885182418241 : Int) * 483887597935402046452413023637409197528577872358793919670386904686480057445403313841550083017572866060703929508193513404178475881789032993848641 = (245931668425933288280620559793850670987351650028441499414546798308445073179925590714197903925195843717145699910313234842883885182418241 : Int) * 483887597935402046452413023637409197528577872358793919670386904686480057445403313841550083017572866060703929508193513404178475881789032993848641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P05LogP5 * (q11EdgeS005G006082P05LogY ^ 2)) = q11EdgeS005G006082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P05LogY ^ 2) 5 q11EdgeS005G006082P05LogP5 q11EdgeS005G006082P05LogP6 q11EdgeS005G006082P05LogP5_exact hBridge19
def q11EdgeS005G006082P05LogPositive : QI := ⟨((194489830253 : Rat) / 549755813888), ((388979660895 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G006082P05LogPositive_exact : logPos q11EdgeS005G006082P05LogArgument q11EdgeS005G006082P05LogK = q11EdgeS005G006082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G006082P05LogArgument q11EdgeS005G006082P05LogK q11EdgeS005G006082P05LogDown q11EdgeS005G006082P05LogUp q11EdgeS005G006082P05LogY q11EdgeS005G006082P05LogH0 q11EdgeS005G006082P05LogP6 q11EdgeS005G006082P05LogPositive
    q11EdgeS005G006082P05LogDown_exact q11EdgeS005G006082P05LogUp_exact q11EdgeS005G006082P05LogY_exact q11EdgeS005G006082P05LogH0_exact q11EdgeS005G006082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P05LogDown = N3.frac (391545592591) (549755813888) := by simp only [q11EdgeS005G006082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082P05LogUp = N3.frac (783091185183) (1099511627776) := by simp only [q11EdgeS005G006082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082P05LogY = N3.frac (-158210221297) (941301406479) := by simp only [q11EdgeS005G006082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G006082P05LogH0 = N3.frac (10108087665282566007033865881545177880608508549494211846083661034646712355537266852441169980683890792711535404369982389852) (10012176819211216259094507253365122535974733293195548065911434696761996236049144706427308527928003988472611084448375158685) := by simp only [q11EdgeS005G006082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082P05LogP6 = N3.frac (245931668425933288280620559793850670987351650028441499414546798308445073179925590714197903925195843717145699910313234842883885182418241) (483887597935402046452413023637409197528577872358793919670386904686480057445403313841550083017572866060703929508193513404178475881789032993848641) := by simp only [q11EdgeS005G006082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (391545592591 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G006082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (941301406479 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-158210221297 : Int) * 1 < (0 : Int) * 941301406479 := by decide +kernel
  have hBridge16 : q11EdgeS005G006082P05LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G006082P05LogY) = N3.frac (158210221297) (941301406479) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-158210221297) (941301406479))
  have hInt18 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (10012176819211216259094507253365122535974733293195548065911434696761996236049144706427308527928003988472611084448375158685 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9424476121839958372057892552576057048837195724091876874823681675110827924108763994325023068513101206000390516760820980736435312120115 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-158210221297 : Int) * (10108087665282566007033865881545177880608508549494211846083661034646712355537266852441169980683890792711535404369982389852 : Int) * (9424476121839958372057892552576057048837195724091876874823681675110827924108763994325023068513101206000390516760820980736435312120115 : Int) = (-1599202786413830832008837579692680580794301582636595733589494915067392345983055132055260147317591577717872771010025294762477847078044 : Int) * 941301406479 * 10012176819211216259094507253365122535974733293195548065911434696761996236049144706427308527928003988472611084448375158685 := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogH0) = N3.frac (-1599202786413830832008837579692680580794301582636595733589494915067392345983055132055260147317591577717872771010025294762477847078044) (9424476121839958372057892552576057048837195724091876874823681675110827924108763994325023068513101206000390516760820980736435312120115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (9424476121839958372057892552576057048837195724091876874823681675110827924108763994325023068513101206000390516760820980736435312120115 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9424476121839958372057892552576057048837195724091876874823681675110827924108763994325023068513101206000390516760820980736435312120115 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-1599202786413830832008837579692680580794301582636595733589494915067392345983055132055260147317591577717872771010025294762477847078044 : Int) * (9424476121839958372057892552576057048837195724091876874823681675110827924108763994325023068513101206000390516760820980736435312120115 : Int) = (-3198405572827661664017675159385361161588603165273191467178989830134784691966110264110520294635183155435745542020050589524955694156088 : Int) * 1 * 9424476121839958372057892552576057048837195724091876874823681675110827924108763994325023068513101206000390516760820980736435312120115 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogH0)) = N3.frac (-3198405572827661664017675159385361161588603165273191467178989830134784691966110264110520294635183155435745542020050589524955694156088) (9424476121839958372057892552576057048837195724091876874823681675110827924108763994325023068513101206000390516760820980736435312120115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (483887597935402046452413023637409197528577872358793919670386904686480057445403313841550083017572866060703929508193513404178475881789032993848641 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (455484076514338802911991271493310350153301082048010053909848537467486994609142855072458541693960551295807693038864624921857738543066596499867061928542745039 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (158210221297 : Int) * (245931668425933288280620559793850670987351650028441499414546798308445073179925590714197903925195843717145699910313234842883885182418241 : Int) * (455484076514338802911991271493310350153301082048010053909848537467486994609142855072458541693960551295807693038864624921857738543066596499867061928542745039 : Int) = (38908903685607333192635875401473135356680842038957825966393944901341920291765387204886698659858779368554248256002609937080590500385529122219478577 : Int) * 941301406479 * 483887597935402046452413023637409197528577872358793919670386904686480057445403313841550083017572866060703929508193513404178475881789032993848641 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G006082P05LogY) * q11EdgeS005G006082P05LogP6) = N3.frac (38908903685607333192635875401473135356680842038957825966393944901341920291765387204886698659858779368554248256002609937080590500385529122219478577) (455484076514338802911991271493310350153301082048010053909848537467486994609142855072458541693960551295807693038864624921857738543066596499867061928542745039) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (941301406479 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-158210221297 : Int) * (-158210221297 : Int) * (886048337839343583177441 : Int) = (25030474122845712362209 : Int) * 941301406479 * 941301406479 := by decide +kernel
  have hBridge37 : (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogY) = N3.frac (25030474122845712362209) (886048337839343583177441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G006082P05LogY ^ 2) = (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogY) := pow_two q11EdgeS005G006082P05LogY
  have hBridge39 : (q11EdgeS005G006082P05LogY ^ 2) = N3.frac (25030474122845712362209) (886048337839343583177441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 886048337839343583177441 - (25030474122845712362209 : Int) * 1) * (886048337839343583177441 : Int) = (861017863716497870815232 : Int) * 1 * 886048337839343583177441 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G006082P05LogY ^ 2)) = N3.frac (861017863716497870815232) (886048337839343583177441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (455484076514338802911991271493310350153301082048010053909848537467486994609142855072458541693960551295807693038864624921857738543066596499867061928542745039 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (886048337839343583177441 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (442616852567661036019940221643489032327363453482673434302312024037407937903712038266698746020206908698468580397671889623092050504817670485935538946837577728 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (861017863716497870815232 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (38908903685607333192635875401473135356680842038957825966393944901341920291765387204886698659858779368554248256002609937080590500385529122219478577 : Int) * 886048337839343583177441 * (442616852567661036019940221643489032327363453482673434302312024037407937903712038266698746020206908698468580397671889623092050504817670485935538946837577728 : Int) = (38908903685607333192635875401473135356680842038957825966393944901341920291765387204886698659858779368554248256002609937080590500385529122219478577 : Int) * 455484076514338802911991271493310350153301082048010053909848537467486994609142855072458541693960551295807693038864624921857738543066596499867061928542745039 * (861017863716497870815232 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G006082P05LogY) * q11EdgeS005G006082P05LogP6) / ((1 : Rat) - (q11EdgeS005G006082P05LogY ^ 2))) = N3.frac (38908903685607333192635875401473135356680842038957825966393944901341920291765387204886698659858779368554248256002609937080590500385529122219478577) (442616852567661036019940221643489032327363453482673434302312024037407937903712038266698746020206908698468580397671889623092050504817670485935538946837577728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (442616852567661036019940221643489032327363453482673434302312024037407937903712038266698746020206908698468580397671889623092050504817670485935538946837577728 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (221308426283830518009970110821744516163681726741336717151156012018703968951856019133349373010103454349234290198835944811546025252408835242967769473418788864 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (38908903685607333192635875401473135356680842038957825966393944901341920291765387204886698659858779368554248256002609937080590500385529122219478577 : Int) * (221308426283830518009970110821744516163681726741336717151156012018703968951856019133349373010103454349234290198835944811546025252408835242967769473418788864 : Int) = (38908903685607333192635875401473135356680842038957825966393944901341920291765387204886698659858779368554248256002609937080590500385529122219478577 : Int) * 1 * 442616852567661036019940221643489032327363453482673434302312024037407937903712038266698746020206908698468580397671889623092050504817670485935538946837577728 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G006082P05LogY) * q11EdgeS005G006082P05LogP6) / ((1 : Rat) - (q11EdgeS005G006082P05LogY ^ 2)))) = N3.frac (38908903685607333192635875401473135356680842038957825966393944901341920291765387204886698659858779368554248256002609937080590500385529122219478577) (221308426283830518009970110821744516163681726741336717151156012018703968951856019133349373010103454349234290198835944811546025252408835242967769473418788864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G006082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G006082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G006082P05LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G006082P05LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((783091185183 : Int) * 549755813888 - (391545592591 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G006082P05LogUp - q11EdgeS005G006082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (783091185182 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (391545592591 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (783091185182 : Int) = (1 : Int) * 1099511627776 * (391545592591 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G006082P05LogUp - q11EdgeS005G006082P05LogDown) / q11EdgeS005G006082P05LogDown) = N3.frac (1) (783091185182) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9424476121839958372057892552576057048837195724091876874823681675110827924108763994325023068513101206000390516760820980736435312120115 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (221308426283830518009970110821744516163681726741336717151156012018703968951856019133349373010103454349234290198835944811546025252408835242967769473418788864 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (12171963445610678490548356095195948389002494970773519443313580661028718292352081052334215515555689989207885960935976964635031388882485938363227321038033387520 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-3198405572827661664017675159385361161588603165273191467178989830134784691966110264110520294635183155435745542020050589524955694156088 : Int) * 221308426283830518009970110821744516163681726741336717151156012018703968951856019133349373010103454349234290198835944811546025252408835242967769473418788864 - (38908903685607333192635875401473135356680842038957825966393944901341920291765387204886698659858779368554248256002609937080590500385529122219478577 : Int) * 9424476121839958372057892552576057048837195724091876874823681675110827924108763994325023068513101206000390516760820980736435312120115) * (12171963445610678490548356095195948389002494970773519443313580661028718292352081052334215515555689989207885960935976964635031388882485938363227321038033387520 : Int) = (-4130826502562512046969575362483365489930316323887795106549662806165618268058211830941452331758003931746399814021735002034478033565814618181345871708295220359 : Int) * 9424476121839958372057892552576057048837195724091876874823681675110827924108763994325023068513101206000390516760820980736435312120115 * 221308426283830518009970110821744516163681726741336717151156012018703968951856019133349373010103454349234290198835944811546025252408835242967769473418788864 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082P05LogY) * q11EdgeS005G006082P05LogP6) / ((1 : Rat) - (q11EdgeS005G006082P05LogY ^ 2))))) = N3.frac (-4130826502562512046969575362483365489930316323887795106549662806165618268058211830941452331758003931746399814021735002034478033565814618181345871708295220359) (12171963445610678490548356095195948389002494970773519443313580661028718292352081052334215515555689989207885960935976964635031388882485938363227321038033387520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G006082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (12171963445610678490548356095195948389002494970773519443313580661028718292352081052334215515555689989207885960935976964635031388882485938363227321038033387520 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1160808891831462716154895410079569662952661034657813972789152208426353291735847573502942611270493506356037708371732422317031039131401628338167888740352000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-4130826502562512046969575362483365489930316323887795106549662806165618268058211830941452331758003931746399814021735002034478033565814618181345871708295220359 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 12171963445610678490548356095195948389002494970773519443313580661028718292352081052334215515555689989207885960935976964635031388882485938363227321038033387520) * (1160808891831462716154895410079569662952661034657813972789152208426353291735847573502942611270493506356037708371732422317031039131401628338167888740352000000000000000000000 : Int) = (410665096439480492058330453533832878785848551368028358521755237698103163747593095335908456794244193475825288893181484859466524051600549593934040467941399360626677742010409 : Int) * 12171963445610678490548356095195948389002494970773519443313580661028718292352081052334215515555689989207885960935976964635031388882485938363227321038033387520 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082P05LogY) * q11EdgeS005G006082P05LogP6) / ((1 : Rat) - (q11EdgeS005G006082P05LogY ^ 2))))) + ((q11EdgeS005G006082P05LogK : Rat) * L2.lo)) = N3.frac (410665096439480492058330453533832878785848551368028358521755237698103163747593095335908456794244193475825288893181484859466524051600549593934040467941399360626677742010409) (1160808891831462716154895410079569662952661034657813972789152208426353291735847573502942611270493506356037708371732422317031039131401628338167888740352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9424476121839958372057892552576057048837195724091876874823681675110827924108763994325023068513101206000390516760820980736435312120115 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (221308426283830518009970110821744516163681726741336717151156012018703968951856019133349373010103454349234290198835944811546025252408835242967769473418788864 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (12171963445610678490548356095195948389002494970773519443313580661028718292352081052334215515555689989207885960935976964635031388882485938363227321038033387520 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-3198405572827661664017675159385361161588603165273191467178989830134784691966110264110520294635183155435745542020050589524955694156088 : Int) * 221308426283830518009970110821744516163681726741336717151156012018703968951856019133349373010103454349234290198835944811546025252408835242967769473418788864 + (38908903685607333192635875401473135356680842038957825966393944901341920291765387204886698659858779368554248256002609937080590500385529122219478577 : Int) * 9424476121839958372057892552576057048837195724091876874823681675110827924108763994325023068513101206000390516760820980736435312120115) * (12171963445610678490548356095195948389002494970773519443313580661028718292352081052334215515555689989207885960935976964635031388882485938363227321038033387520 : Int) = (-4130826498282532641552768711293419195768271434652902482264301949862284328910600598847259739220467079161934083480767693874190940486949663138937668264152576889 : Int) * 9424476121839958372057892552576057048837195724091876874823681675110827924108763994325023068513101206000390516760820980736435312120115 * 221308426283830518009970110821744516163681726741336717151156012018703968951856019133349373010103454349234290198835944811546025252408835242967769473418788864 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082P05LogY) * q11EdgeS005G006082P05LogP6) / ((1 : Rat) - (q11EdgeS005G006082P05LogY ^ 2))))) = N3.frac (-4130826498282532641552768711293419195768271434652902482264301949862284328910600598847259739220467079161934083480767693874190940486949663138937668264152576889) (12171963445610678490548356095195948389002494970773519443313580661028718292352081052334215515555689989207885960935976964635031388882485938363227321038033387520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (12171963445610678490548356095195948389002494970773519443313580661028718292352081052334215515555689989207885960935976964635031388882485938363227321038033387520 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (783091185182 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (12171963445610678490548356095195948389002494970773519443313580661028718292352081052334215515555689989207885960935976964635031388882485938363227321038033387520 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-4130826498282532641552768711293419195768271434652902482264301949862284328910600598847259739220467079161934083480767693874190940486949663138937668264152576889 : Int) * 783091185182 + (1 : Int) * 12171963445610678490548356095195948389002494970773519443313580661028718292352081052334215515555689989207885960935976964635031388882485938363227321038033387520) * (12171963445610678490548356095195948389002494970773519443313580661028718292352081052334215515555689989207885960935976964635031388882485938363227321038033387520 : Int) = (-4130826498266989159930278266792687017055184922431186246566384900079259791863209045653199946080265490551229698062280716760827894355862187045046296866229105529 : Int) * 12171963445610678490548356095195948389002494970773519443313580661028718292352081052334215515555689989207885960935976964635031388882485938363227321038033387520 * 783091185182 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082P05LogY) * q11EdgeS005G006082P05LogP6) / ((1 : Rat) - (q11EdgeS005G006082P05LogY ^ 2))))) + ((q11EdgeS005G006082P05LogUp - q11EdgeS005G006082P05LogDown) / q11EdgeS005G006082P05LogDown)) = N3.frac (-4130826498266989159930278266792687017055184922431186246566384900079259791863209045653199946080265490551229698062280716760827894355862187045046296866229105529) (12171963445610678490548356095195948389002494970773519443313580661028718292352081052334215515555689989207885960935976964635031388882485938363227321038033387520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G006082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (12171963445610678490548356095195948389002494970773519443313580661028718292352081052334215515555689989207885960935976964635031388882485938363227321038033387520 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1160808891831462716154895410079569662952661034657813972789152208426353291735847573502942611270493506356037708371732422317031039131401628338167888740352000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-4130826498266989159930278266792687017055184922431186246566384900079259791863209045653199946080265490551229698062280716760827894355862187045046296866229105529 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 12171963445610678490548356095195948389002494970773519443313580661028718292352081052334215515555689989207885960935976964635031388882485938363227321038033387520) * (1160808891831462716154895410079569662952661034657813972789152208426353291735847573502942611270493506356037708371732422317031039131401628338167888740352000000000000000000000 : Int) = (410665096849133477349951571996995220033948809008085427191291866522063658326747717027543693912973834650857363962133089250837109032649935437300149002844792225651552173719511 : Int) * 12171963445610678490548356095195948389002494970773519443313580661028718292352081052334215515555689989207885960935976964635031388882485938363227321038033387520 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082P05LogY) * q11EdgeS005G006082P05LogP6) / ((1 : Rat) - (q11EdgeS005G006082P05LogY ^ 2))))) + ((q11EdgeS005G006082P05LogUp - q11EdgeS005G006082P05LogDown) / q11EdgeS005G006082P05LogDown)) + ((q11EdgeS005G006082P05LogK : Rat) * L2.hi)) = N3.frac (410665096849133477349951571996995220033948809008085427191291866522063658326747717027543693912973834650857363962133089250837109032649935437300149002844792225651552173719511) (1160808891831462716154895410079569662952661034657813972789152208426353291735847573502942611270493506356037708371732422317031039131401628338167888740352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1160808891831462716154895410079569662952661034657813972789152208426353291735847573502942611270493506356037708371732422317031039131401628338167888740352000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (388979660506 : Int) * 1160808891831462716154895410079569662952661034657813972789152208426353291735847573502942611270493506356037708371732422317031039131401628338167888740352000000000000000000000 ≤ (410665096439480492058330453533832878785848551368028358521755237698103163747593095335908456794244193475825288893181484859466524051600549593934040467941399360626677742010409 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (410665096439480492058330453533832878785848551368028358521755237698103163747593095335908456794244193475825288893181484859466524051600549593934040467941399360626677742010409 : Int) * 1099511627776 < ((388979660506 : Int)+1) * 1160808891831462716154895410079569662952661034657813972789152208426353291735847573502942611270493506356037708371732422317031039131401628338167888740352000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082P05LogY) * q11EdgeS005G006082P05LogP6) / ((1 : Rat) - (q11EdgeS005G006082P05LogY ^ 2))))) + ((q11EdgeS005G006082P05LogK : Rat) * L2.lo))) = N3.frac (388979660506) 1099511627776 := root129_rdn_cert (388979660506 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1160808891831462716154895410079569662952661034657813972789152208426353291735847573502942611270493506356037708371732422317031039131401628338167888740352000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((388979660895 : Int)-1) * 1160808891831462716154895410079569662952661034657813972789152208426353291735847573502942611270493506356037708371732422317031039131401628338167888740352000000000000000000000 < (410665096849133477349951571996995220033948809008085427191291866522063658326747717027543693912973834650857363962133089250837109032649935437300149002844792225651552173719511 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (410665096849133477349951571996995220033948809008085427191291866522063658326747717027543693912973834650857363962133089250837109032649935437300149002844792225651552173719511 : Int) * 1099511627776 ≤ (388979660895 : Int) * 1160808891831462716154895410079569662952661034657813972789152208426353291735847573502942611270493506356037708371732422317031039131401628338167888740352000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082P05LogY) * q11EdgeS005G006082P05LogP6) / ((1 : Rat) - (q11EdgeS005G006082P05LogY ^ 2))))) + ((q11EdgeS005G006082P05LogUp - q11EdgeS005G006082P05LogDown) / q11EdgeS005G006082P05LogDown)) + ((q11EdgeS005G006082P05LogK : Rat) * L2.hi))) = N3.frac (388979660895) 1099511627776 := root129_rup_cert (388979660895 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G006082P05LogPositive.lo = N3.frac (194489830253) (549755813888) := by simp only [q11EdgeS005G006082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G006082P05LogPositive.hi = N3.frac (388979660895) (1099511627776) := by simp only [q11EdgeS005G006082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (388979660506 : Int) * 549755813888 = (194489830253 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082P05LogY) * q11EdgeS005G006082P05LogP6) / ((1 : Rat) - (q11EdgeS005G006082P05LogY ^ 2))))) + ((q11EdgeS005G006082P05LogK : Rat) * L2.lo))) = q11EdgeS005G006082P05LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (388979660895 : Int) * 1099511627776 = (388979660895 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G006082P05LogY * q11EdgeS005G006082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082P05LogY) * q11EdgeS005G006082P05LogP6) / ((1 : Rat) - (q11EdgeS005G006082P05LogY ^ 2))))) + ((q11EdgeS005G006082P05LogUp - q11EdgeS005G006082P05LogDown) / q11EdgeS005G006082P05LogDown)) + ((q11EdgeS005G006082P05LogK : Rat) * L2.hi))) = q11EdgeS005G006082P05LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G006082P05LogValue : QI := ⟨((194489830253 : Rat) / 549755813888), ((388979660895 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G006082P05LogValue_exact : logI q11EdgeS005G006082P05LogArgument = q11EdgeS005G006082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G006082P05LogArgument q11EdgeS005G006082P05LogK q11EdgeS005G006082P05LogPositive q11EdgeS005G006082P05LogValue q11EdgeS005G006082P05LogK_exact q11EdgeS005G006082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P05LogArgument = N3.frac (30897701789632549079943545167610093622084329) (21691204697533727714610981159686259006250000) := by simp only [q11EdgeS005G006082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (21691204697533727714610981159686259006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 21691204697533727714610981159686259006250000 < (30897701789632549079943545167610093622084329 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G006082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082P05LogPositive.lo = N3.frac (194489830253) (549755813888) := by simp only [q11EdgeS005G006082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G006082P05LogPositive.hi = N3.frac (388979660895) (1099511627776) := by simp only [q11EdgeS005G006082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G006082P05LogValue.lo = N3.frac (194489830253) (549755813888) := by simp only [q11EdgeS005G006082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G006082P05LogValue.hi = N3.frac (388979660895) (1099511627776) := by simp only [q11EdgeS005G006082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (194489830253 : Int) * 549755813888 = (194489830253 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G006082P05LogPositive.lo = q11EdgeS005G006082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (388979660895 : Int) * 1099511627776 = (388979660895 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G006082P05LogPositive.hi = q11EdgeS005G006082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G006082P05AtanMagnitude : Rat := ((1616752237351113286573 : Rat) / 5318252907925000000000)
def q11EdgeS005G006082P05AtanReduced : Rat := ((1616752237351113286573 : Rat) / 5318252907925000000000)
def q11EdgeS005G006082P05AtanRatio : Rat := ((1148756041479453146292 : Rat) / 22889763869051113286573)
def q11EdgeS005G006082P05AtanDown : Rat := ((1724393369 : Rat) / 34359738368)
def q11EdgeS005G006082P05AtanUp : Rat := ((55180587809 : Rat) / 1099511627776)
def q11EdgeS005G006082P05AtanIndex : Nat := 1
theorem q11EdgeS005G006082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G006082P05AtanArgument = q11EdgeS005G006082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G006082P05AtanArgument = N3.frac (1616752237351113286573) (5318252907925000000000) := by simp only [q11EdgeS005G006082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (5318252907925000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 5318252907925000000000 ≤ (1616752237351113286573 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G006082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G006082P05AtanMagnitude = N3.frac (1616752237351113286573) (5318252907925000000000) := by simp only [q11EdgeS005G006082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (5318252907925000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (5318252907925000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1616752237351113286573 : Int) * 5318252907925000000000 = (1616752237351113286573 : Int) * 5318252907925000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082P05AtanArgument = q11EdgeS005G006082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G006082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G006082P05AtanMagnitude = q11EdgeS005G006082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G006082P05AtanMagnitude = N3.frac (1616752237351113286573) (5318252907925000000000) := by simp only [q11EdgeS005G006082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (5318252907925000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (1616752237351113286573 : Int) * 1 ≤ (1 : Int) * 5318252907925000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G006082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G006082P05AtanReduced = N3.frac (1616752237351113286573) (5318252907925000000000) := by simp only [q11EdgeS005G006082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (5318252907925000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (5318252907925000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1616752237351113286573 : Int) * 5318252907925000000000 = (1616752237351113286573 : Int) * 5318252907925000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082P05AtanMagnitude = q11EdgeS005G006082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G006082P05AtanIndex_exact : atIdx q11EdgeS005G006082P05AtanReduced = q11EdgeS005G006082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G006082P05AtanReduced = N3.frac (1616752237351113286573) (5318252907925000000000) := by simp only [q11EdgeS005G006082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (5318252907925000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 5318252907925000000000 ≤ (1616752237351113286573 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5318252907925000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (1616752237351113286573 : Int) * 8 < (3 : Int) * 5318252907925000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G006082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G006082P05AtanIndex]
theorem q11EdgeS005G006082P05AtanRatio_exact : (q11EdgeS005G006082P05AtanReduced - (q11EdgeS005G006082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G006082P05AtanReduced * ((q11EdgeS005G006082P05AtanIndex : Rat) / 4)) = q11EdgeS005G006082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G006082P05AtanReduced = N3.frac (1616752237351113286573) (5318252907925000000000) := by simp only [q11EdgeS005G006082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G006082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G006082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G006082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G006082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5318252907925000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5318252907925000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1616752237351113286573 : Int) * 4 - (1 : Int) * 5318252907925000000000) * (5318252907925000000000 : Int) = (287189010369863286573 : Int) * 5318252907925000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G006082P05AtanReduced - ((q11EdgeS005G006082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (287189010369863286573) (5318252907925000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5318252907925000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21273011631700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1616752237351113286573 : Int) * (1 : Int) * (21273011631700000000000 : Int) = (1616752237351113286573 : Int) * 5318252907925000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082P05AtanReduced * ((q11EdgeS005G006082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1616752237351113286573) (21273011631700000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (21273011631700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (21273011631700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 21273011631700000000000 + (1616752237351113286573 : Int) * 1) * (21273011631700000000000 : Int) = (22889763869051113286573 : Int) * 1 * 21273011631700000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G006082P05AtanReduced * ((q11EdgeS005G006082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (22889763869051113286573) (21273011631700000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5318252907925000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (21273011631700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22889763869051113286573 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (22889763869051113286573 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (287189010369863286573 : Int) * 21273011631700000000000 * (22889763869051113286573 : Int) = (1148756041479453146292 : Int) * 5318252907925000000000 * (22889763869051113286573 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G006082P05AtanReduced - ((q11EdgeS005G006082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082P05AtanReduced * ((q11EdgeS005G006082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1148756041479453146292) (22889763869051113286573) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G006082P05AtanRatio = N3.frac (1148756041479453146292) (22889763869051113286573) := by simp only [q11EdgeS005G006082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (22889763869051113286573 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (22889763869051113286573 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1148756041479453146292 : Int) * 22889763869051113286573 = (1148756041479453146292 : Int) * 22889763869051113286573 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G006082P05AtanReduced - ((q11EdgeS005G006082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082P05AtanReduced * ((q11EdgeS005G006082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G006082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G006082P05AtanDown_exact : rdn q11EdgeS005G006082P05AtanRatio = q11EdgeS005G006082P05AtanDown := by
  have hBridge1 : q11EdgeS005G006082P05AtanRatio = N3.frac (1148756041479453146292) (22889763869051113286573) := by simp only [q11EdgeS005G006082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (22889763869051113286573 : Nat) := by decide +kernel
  have hInt3 : (55180587808 : Int) * 22889763869051113286573 ≤ (1148756041479453146292 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1148756041479453146292 : Int) * 1099511627776 < ((55180587808 : Int)+1) * 22889763869051113286573 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G006082P05AtanRatio) = N3.frac (55180587808) 1099511627776 := root129_rdn_cert (55180587808 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082P05AtanDown = N3.frac (1724393369) (34359738368) := by simp only [q11EdgeS005G006082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (55180587808 : Int) * 34359738368 = (1724393369 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G006082P05AtanRatio) = q11EdgeS005G006082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G006082P05AtanUp_exact : rup q11EdgeS005G006082P05AtanRatio = q11EdgeS005G006082P05AtanUp := by
  have hBridge1 : q11EdgeS005G006082P05AtanRatio = N3.frac (1148756041479453146292) (22889763869051113286573) := by simp only [q11EdgeS005G006082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (22889763869051113286573 : Nat) := by decide +kernel
  have hInt3 : ((55180587809 : Int)-1) * 22889763869051113286573 < (1148756041479453146292 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1148756041479453146292 : Int) * 1099511627776 ≤ (55180587809 : Int) * 22889763869051113286573 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G006082P05AtanRatio) = N3.frac (55180587809) 1099511627776 := root129_rup_cert (55180587809 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082P05AtanUp = N3.frac (55180587809) (1099511627776) := by simp only [q11EdgeS005G006082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (55180587809 : Int) * 1099511627776 = (55180587809 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G006082P05AtanRatio) = q11EdgeS005G006082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G006082P05AtanH0 : Rat := ((7940310808645227291181918029222746046689790165010610652678853894542227788692702804546369386268809249907019957 : Rat) / (3465 * 2 ^ 350))
def q11EdgeS005G006082P05AtanH1 : Rat := ((2240397836720949094067696306792752985388459269264424177950316197403193810965163658278523 : Rat) / (3465 * 2 ^ 280))
def q11EdgeS005G006082P05AtanH2 : Rat := ((1138287141625094322193168768137916897762541032525021543853621290837 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS005G006082P05AtanH3 : Rat := ((137716107334522496280459939279879017757799519 : Rat) / (693 * 2 ^ 140))
def q11EdgeS005G006082P05AtanH4 : Rat := ((12959746035472063806215 : Rat) / (99 * 2 ^ 70))
def q11EdgeS005G006082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082P05AtanP1 : Rat := ((2973532491051170161 : Rat) / (1 * 2 ^ 70))
def q11EdgeS005G006082P05AtanP2 : Rat := ((8841895475336977353609020487376765921 : Rat) / (1 * 2 ^ 140))
def q11EdgeS005G006082P05AtanP3 : Rat := ((26291663478392832549705783190336996333986406790836883281 : Rat) / (1 * 2 ^ 210))
def q11EdgeS005G006082P05AtanP4 : Rat := ((78179115596784512701219700069883181266937105891563007724526799613226978241 : Rat) / (1 * 2 ^ 280))
def q11EdgeS005G006082P05AtanP5 : Rat := ((232468140348684041574604028084300567020627662058691481927909743897084933142387090537135466801 : Rat) / (1 * 2 ^ 350))
def q11EdgeS005G006082P05AtanP6 : Rat := ((691251568461055498884292636513647404673881601931723878246175777773050740874133346470701135948332129606017324961 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS005G006082P05AtanH6_exact : hsum (-q11EdgeS005G006082P05AtanDown ^ 2) 6 0 = q11EdgeS005G006082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G006082P05AtanDown = N3.frac (1724393369) (34359738368) := by simp only [q11EdgeS005G006082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1724393369 : Int) * (1724393369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2973532491051170161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanDown) = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P05AtanDown ^ 2) = (q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanDown) := pow_two q11EdgeS005G006082P05AtanDown
  have hBridge8 : (q11EdgeS005G006082P05AtanDown ^ 2) = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P05AtanDown ^ 2)) = N3.frac (-2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G006082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G006082P05AtanH5_exact : hsum (-q11EdgeS005G006082P05AtanDown ^ 2) 5 1 = q11EdgeS005G006082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G006082P05AtanDown = N3.frac (1724393369) (34359738368) := by simp only [q11EdgeS005G006082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1724393369 : Int) * (1724393369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2973532491051170161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanDown) = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P05AtanDown ^ 2) = (q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanDown) := pow_two q11EdgeS005G006082P05AtanDown
  have hBridge8 : (q11EdgeS005G006082P05AtanDown ^ 2) = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P05AtanDown ^ 2)) = N3.frac (-2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2973532491051170161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P05AtanDown ^ 2)) * q11EdgeS005G006082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082P05AtanDown ^ 2)) * q11EdgeS005G006082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082P05AtanDown ^ 2)) * q11EdgeS005G006082P05AtanH6)) = q11EdgeS005G006082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P05AtanDown ^ 2) 5 0 q11EdgeS005G006082P05AtanH6 q11EdgeS005G006082P05AtanH5 q11EdgeS005G006082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bfdf70c33bdcff8c : q11EdgeS005G006082P05AtanH4 = N3.frac (12959746035472063806215) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS005G006082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P05AtanH4_exact : hsum (-q11EdgeS005G006082P05AtanDown ^ 2) 4 2 = q11EdgeS005G006082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G006082P05AtanDown = N3.frac (1724393369) (34359738368) := by simp only [q11EdgeS005G006082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1724393369 : Int) * (1724393369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2973532491051170161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanDown) = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P05AtanDown ^ 2) = (q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanDown) := pow_two q11EdgeS005G006082P05AtanDown
  have hBridge8 : (q11EdgeS005G006082P05AtanDown ^ 2) = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P05AtanDown ^ 2)) = N3.frac (-2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P05AtanH4 = N3.frac (12959746035472063806215) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_bfdf70c33bdcff8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2973532491051170161 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-2973532491051170161 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P05AtanDown ^ 2)) * q11EdgeS005G006082P05AtanH5) = N3.frac (-2973532491051170161) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-2973532491051170161 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12959746035472063806215 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082P05AtanDown ^ 2)) * q11EdgeS005G006082P05AtanH5)) = N3.frac (12959746035472063806215) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12959746035472063806215 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12959746035472063806215 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082P05AtanDown ^ 2)) * q11EdgeS005G006082P05AtanH5)) = q11EdgeS005G006082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P05AtanDown ^ 2) 4 1 q11EdgeS005G006082P05AtanH5 q11EdgeS005G006082P05AtanH4 q11EdgeS005G006082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7bc713cd38782c1f : q11EdgeS005G006082P05AtanH3 = N3.frac (137716107334522496280459939279879017757799519) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS005G006082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P05AtanH3_exact : hsum (-q11EdgeS005G006082P05AtanDown ^ 2) 3 3 = q11EdgeS005G006082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G006082P05AtanDown = N3.frac (1724393369) (34359738368) := by simp only [q11EdgeS005G006082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1724393369 : Int) * (1724393369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2973532491051170161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanDown) = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P05AtanDown ^ 2) = (q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanDown) := pow_two q11EdgeS005G006082P05AtanDown
  have hBridge8 : (q11EdgeS005G006082P05AtanDown ^ 2) = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P05AtanDown ^ 2)) = N3.frac (-2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P05AtanH3 = N3.frac (137716107334522496280459939279879017757799519) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_7bc713cd38782c1f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P05AtanH4 = N3.frac (12959746035472063806215) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_bfdf70c33bdcff8c
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2973532491051170161 : Int) * (12959746035472063806215 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-38536225912247772541759647447531294350615 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P05AtanDown ^ 2)) * q11EdgeS005G006082P05AtanH4) = N3.frac (-38536225912247772541759647447531294350615) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-38536225912247772541759647447531294350615 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137716107334522496280459939279879017757799519 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082P05AtanDown ^ 2)) * q11EdgeS005G006082P05AtanH4)) = N3.frac (137716107334522496280459939279879017757799519) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137716107334522496280459939279879017757799519 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137716107334522496280459939279879017757799519 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082P05AtanDown ^ 2)) * q11EdgeS005G006082P05AtanH4)) = q11EdgeS005G006082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P05AtanDown ^ 2) 3 2 q11EdgeS005G006082P05AtanH4 q11EdgeS005G006082P05AtanH3 q11EdgeS005G006082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_afeed34118e1633b : q11EdgeS005G006082P05AtanH2 = N3.frac (1138287141625094322193168768137916897762541032525021543853621290837) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS005G006082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P05AtanH2_exact : hsum (-q11EdgeS005G006082P05AtanDown ^ 2) 2 4 = q11EdgeS005G006082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G006082P05AtanDown = N3.frac (1724393369) (34359738368) := by simp only [q11EdgeS005G006082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1724393369 : Int) * (1724393369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2973532491051170161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanDown) = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P05AtanDown ^ 2) = (q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanDown) := pow_two q11EdgeS005G006082P05AtanDown
  have hBridge8 : (q11EdgeS005G006082P05AtanDown ^ 2) = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P05AtanDown ^ 2)) = N3.frac (-2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P05AtanH2 = N3.frac (1138287141625094322193168768137916897762541032525021543853621290837) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_afeed34118e1633b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P05AtanH3 = N3.frac (137716107334522496280459939279879017757799519) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_7bc713cd38782c1f
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2973532491051170161 : Int) * (137716107334522496280459939279879017757799519 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-409503319700293004044975074865400438098984471809860289392952559 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P05AtanDown ^ 2)) * q11EdgeS005G006082P05AtanH3) = N3.frac (-409503319700293004044975074865400438098984471809860289392952559) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-409503319700293004044975074865400438098984471809860289392952559 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1138287141625094322193168768137916897762541032525021543853621290837 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082P05AtanDown ^ 2)) * q11EdgeS005G006082P05AtanH3)) = N3.frac (1138287141625094322193168768137916897762541032525021543853621290837) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1138287141625094322193168768137916897762541032525021543853621290837 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1138287141625094322193168768137916897762541032525021543853621290837 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082P05AtanDown ^ 2)) * q11EdgeS005G006082P05AtanH3)) = q11EdgeS005G006082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P05AtanDown ^ 2) 2 3 q11EdgeS005G006082P05AtanH3 q11EdgeS005G006082P05AtanH2 q11EdgeS005G006082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1fd3129b4b06ac4a : q11EdgeS005G006082P05AtanH1 = N3.frac (2240397836720949094067696306792752985388459269264424177950316197403193810965163658278523) (((3465 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS005G006082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P05AtanH1_exact : hsum (-q11EdgeS005G006082P05AtanDown ^ 2) 1 5 = q11EdgeS005G006082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G006082P05AtanDown = N3.frac (1724393369) (34359738368) := by simp only [q11EdgeS005G006082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1724393369 : Int) * (1724393369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2973532491051170161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanDown) = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P05AtanDown ^ 2) = (q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanDown) := pow_two q11EdgeS005G006082P05AtanDown
  have hBridge8 : (q11EdgeS005G006082P05AtanDown ^ 2) = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P05AtanDown ^ 2)) = N3.frac (-2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P05AtanH1 = N3.frac (2240397836720949094067696306792752985388459269264424177950316197403193810965163658278523) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_1fd3129b4b06ac4a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P05AtanH2 = N3.frac (1138287141625094322193168768137916897762541032525021543853621290837) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_afeed34118e1633b
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2973532491051170161 : Int) * (1138287141625094322193168768137916897762541032525021543853621290837 : Int) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (-3384733799767982844282195588411351783520629840796969095527135845240638446852157114757 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P05AtanDown ^ 2)) * q11EdgeS005G006082P05AtanH2) = N3.frac (-3384733799767982844282195588411351783520629840796969095527135845240638446852157114757) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) + (-3384733799767982844282195588411351783520629840796969095527135845240638446852157114757 : Int) * 3) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (2240397836720949094067696306792752985388459269264424177950316197403193810965163658278523 : Int) * 3 * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082P05AtanDown ^ 2)) * q11EdgeS005G006082P05AtanH2)) = N3.frac (2240397836720949094067696306792752985388459269264424177950316197403193810965163658278523) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2240397836720949094067696306792752985388459269264424177950316197403193810965163658278523 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) = (2240397836720949094067696306792752985388459269264424177950316197403193810965163658278523 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082P05AtanDown ^ 2)) * q11EdgeS005G006082P05AtanH2)) = q11EdgeS005G006082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P05AtanDown ^ 2) 1 4 q11EdgeS005G006082P05AtanH2 q11EdgeS005G006082P05AtanH1 q11EdgeS005G006082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5c45786f1dfe37a2 : q11EdgeS005G006082P05AtanH0 = N3.frac (7940310808645227291181918029222746046689790165010610652678853894542227788692702804546369386268809249907019957) (((3465 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS005G006082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P05AtanH0_exact : hsum (-q11EdgeS005G006082P05AtanDown ^ 2) 0 6 = q11EdgeS005G006082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G006082P05AtanDown = N3.frac (1724393369) (34359738368) := by simp only [q11EdgeS005G006082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1724393369 : Int) * (1724393369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2973532491051170161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanDown) = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P05AtanDown ^ 2) = (q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanDown) := pow_two q11EdgeS005G006082P05AtanDown
  have hBridge8 : (q11EdgeS005G006082P05AtanDown ^ 2) = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P05AtanDown ^ 2)) = N3.frac (-2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P05AtanH0 = N3.frac (7940310808645227291181918029222746046689790165010610652678853894542227788692702804546369386268809249907019957) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_5c45786f1dfe37a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P05AtanH1 = N3.frac (2240397836720949094067696306792752985388459269264424177950316197403193810965163658278523) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_1fd3129b4b06ac4a
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2973532491051170161 : Int) * (2240397836720949094067696306792752985388459269264424177950316197403193810965163658278523 : Int) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (-6661895760370496549576372998985203170307522457483441071891433933459976953897055416244900257776254004752203 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P05AtanDown ^ 2)) * q11EdgeS005G006082P05AtanH1) = N3.frac (-6661895760370496549576372998985203170307522457483441071891433933459976953897055416244900257776254004752203) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) + (-6661895760370496549576372998985203170307522457483441071891433933459976953897055416244900257776254004752203 : Int) * 1) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (7940310808645227291181918029222746046689790165010610652678853894542227788692702804546369386268809249907019957 : Int) * 1 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082P05AtanDown ^ 2)) * q11EdgeS005G006082P05AtanH1)) = N3.frac (7940310808645227291181918029222746046689790165010610652678853894542227788692702804546369386268809249907019957) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7940310808645227291181918029222746046689790165010610652678853894542227788692702804546369386268809249907019957 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) = (7940310808645227291181918029222746046689790165010610652678853894542227788692702804546369386268809249907019957 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082P05AtanDown ^ 2)) * q11EdgeS005G006082P05AtanH1)) = q11EdgeS005G006082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P05AtanDown ^ 2) 0 5 q11EdgeS005G006082P05AtanH1 q11EdgeS005G006082P05AtanH0 q11EdgeS005G006082P05AtanH1_exact hBridge33
theorem q11EdgeS005G006082P05AtanP0_exact : (q11EdgeS005G006082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G006082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G006082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_707375d7ab2b3fc1 : q11EdgeS005G006082P05AtanP1 = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS005G006082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P05AtanP1_exact : (q11EdgeS005G006082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G006082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G006082P05AtanP1 = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_707375d7ab2b3fc1
  have hBridge2 : q11EdgeS005G006082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P05AtanDown = N3.frac (1724393369) (34359738368) := by simp only [q11EdgeS005G006082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1724393369 : Int) * (1724393369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2973532491051170161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanDown) = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P05AtanDown ^ 2) = (q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanDown) := pow_two q11EdgeS005G006082P05AtanDown
  have hBridge10 : (q11EdgeS005G006082P05AtanDown ^ 2) = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2973532491051170161 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2973532491051170161 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P05AtanP0 * (q11EdgeS005G006082P05AtanDown ^ 2)) = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2973532491051170161 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (2973532491051170161 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P05AtanP0 * (q11EdgeS005G006082P05AtanDown ^ 2)) = q11EdgeS005G006082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P05AtanDown ^ 2) 0 q11EdgeS005G006082P05AtanP0 q11EdgeS005G006082P05AtanP1 q11EdgeS005G006082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6851a37bc593cfa3 : q11EdgeS005G006082P05AtanP2 = N3.frac (8841895475336977353609020487376765921) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS005G006082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P05AtanP2_exact : (q11EdgeS005G006082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G006082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G006082P05AtanP2 = N3.frac (8841895475336977353609020487376765921) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_6851a37bc593cfa3
  have hBridge2 : q11EdgeS005G006082P05AtanP1 = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_707375d7ab2b3fc1
  have hBridge3 : q11EdgeS005G006082P05AtanDown = N3.frac (1724393369) (34359738368) := by simp only [q11EdgeS005G006082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1724393369 : Int) * (1724393369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2973532491051170161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanDown) = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P05AtanDown ^ 2) = (q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanDown) := pow_two q11EdgeS005G006082P05AtanDown
  have hBridge10 : (q11EdgeS005G006082P05AtanDown ^ 2) = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2973532491051170161 : Int) * (2973532491051170161 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (8841895475336977353609020487376765921 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P05AtanP1 * (q11EdgeS005G006082P05AtanDown ^ 2)) = N3.frac (8841895475336977353609020487376765921) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8841895475336977353609020487376765921 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (8841895475336977353609020487376765921 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P05AtanP1 * (q11EdgeS005G006082P05AtanDown ^ 2)) = q11EdgeS005G006082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P05AtanDown ^ 2) 1 q11EdgeS005G006082P05AtanP1 q11EdgeS005G006082P05AtanP2 q11EdgeS005G006082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0c51504ede3eb364 : q11EdgeS005G006082P05AtanP3 = N3.frac (26291663478392832549705783190336996333986406790836883281) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS005G006082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P05AtanP3_exact : (q11EdgeS005G006082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G006082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G006082P05AtanP3 = N3.frac (26291663478392832549705783190336996333986406790836883281) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_0c51504ede3eb364
  have hBridge2 : q11EdgeS005G006082P05AtanP2 = N3.frac (8841895475336977353609020487376765921) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_6851a37bc593cfa3
  have hBridge3 : q11EdgeS005G006082P05AtanDown = N3.frac (1724393369) (34359738368) := by simp only [q11EdgeS005G006082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1724393369 : Int) * (1724393369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2973532491051170161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanDown) = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P05AtanDown ^ 2) = (q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanDown) := pow_two q11EdgeS005G006082P05AtanDown
  have hBridge10 : (q11EdgeS005G006082P05AtanDown ^ 2) = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8841895475336977353609020487376765921 : Int) * (2973532491051170161 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (26291663478392832549705783190336996333986406790836883281 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P05AtanP2 * (q11EdgeS005G006082P05AtanDown ^ 2)) = N3.frac (26291663478392832549705783190336996333986406790836883281) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26291663478392832549705783190336996333986406790836883281 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (26291663478392832549705783190336996333986406790836883281 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P05AtanP2 * (q11EdgeS005G006082P05AtanDown ^ 2)) = q11EdgeS005G006082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P05AtanDown ^ 2) 2 q11EdgeS005G006082P05AtanP2 q11EdgeS005G006082P05AtanP3 q11EdgeS005G006082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_71b2eed0f316d051 : q11EdgeS005G006082P05AtanP4 = N3.frac (78179115596784512701219700069883181266937105891563007724526799613226978241) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS005G006082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P05AtanP4_exact : (q11EdgeS005G006082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G006082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G006082P05AtanP4 = N3.frac (78179115596784512701219700069883181266937105891563007724526799613226978241) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_71b2eed0f316d051
  have hBridge2 : q11EdgeS005G006082P05AtanP3 = N3.frac (26291663478392832549705783190336996333986406790836883281) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_0c51504ede3eb364
  have hBridge3 : q11EdgeS005G006082P05AtanDown = N3.frac (1724393369) (34359738368) := by simp only [q11EdgeS005G006082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1724393369 : Int) * (1724393369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2973532491051170161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanDown) = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P05AtanDown ^ 2) = (q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanDown) := pow_two q11EdgeS005G006082P05AtanDown
  have hBridge10 : (q11EdgeS005G006082P05AtanDown ^ 2) = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26291663478392832549705783190336996333986406790836883281 : Int) * (2973532491051170161 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (78179115596784512701219700069883181266937105891563007724526799613226978241 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P05AtanP3 * (q11EdgeS005G006082P05AtanDown ^ 2)) = N3.frac (78179115596784512701219700069883181266937105891563007724526799613226978241) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78179115596784512701219700069883181266937105891563007724526799613226978241 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (78179115596784512701219700069883181266937105891563007724526799613226978241 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P05AtanP3 * (q11EdgeS005G006082P05AtanDown ^ 2)) = q11EdgeS005G006082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P05AtanDown ^ 2) 3 q11EdgeS005G006082P05AtanP3 q11EdgeS005G006082P05AtanP4 q11EdgeS005G006082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_56ab189f02cc3b00 : q11EdgeS005G006082P05AtanP5 = N3.frac (232468140348684041574604028084300567020627662058691481927909743897084933142387090537135466801) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS005G006082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P05AtanP5_exact : (q11EdgeS005G006082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G006082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G006082P05AtanP5 = N3.frac (232468140348684041574604028084300567020627662058691481927909743897084933142387090537135466801) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_56ab189f02cc3b00
  have hBridge2 : q11EdgeS005G006082P05AtanP4 = N3.frac (78179115596784512701219700069883181266937105891563007724526799613226978241) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_71b2eed0f316d051
  have hBridge3 : q11EdgeS005G006082P05AtanDown = N3.frac (1724393369) (34359738368) := by simp only [q11EdgeS005G006082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1724393369 : Int) * (1724393369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2973532491051170161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanDown) = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P05AtanDown ^ 2) = (q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanDown) := pow_two q11EdgeS005G006082P05AtanDown
  have hBridge10 : (q11EdgeS005G006082P05AtanDown ^ 2) = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78179115596784512701219700069883181266937105891563007724526799613226978241 : Int) * (2973532491051170161 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (232468140348684041574604028084300567020627662058691481927909743897084933142387090537135466801 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P05AtanP4 * (q11EdgeS005G006082P05AtanDown ^ 2)) = N3.frac (232468140348684041574604028084300567020627662058691481927909743897084933142387090537135466801) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (232468140348684041574604028084300567020627662058691481927909743897084933142387090537135466801 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (232468140348684041574604028084300567020627662058691481927909743897084933142387090537135466801 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P05AtanP4 * (q11EdgeS005G006082P05AtanDown ^ 2)) = q11EdgeS005G006082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P05AtanDown ^ 2) 4 q11EdgeS005G006082P05AtanP4 q11EdgeS005G006082P05AtanP5 q11EdgeS005G006082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_14a32f8765bc2254 : q11EdgeS005G006082P05AtanP6 = N3.frac (691251568461055498884292636513647404673881601931723878246175777773050740874133346470701135948332129606017324961) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS005G006082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P05AtanP6_exact : (q11EdgeS005G006082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G006082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G006082P05AtanP6 = N3.frac (691251568461055498884292636513647404673881601931723878246175777773050740874133346470701135948332129606017324961) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_14a32f8765bc2254
  have hBridge2 : q11EdgeS005G006082P05AtanP5 = N3.frac (232468140348684041574604028084300567020627662058691481927909743897084933142387090537135466801) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_56ab189f02cc3b00
  have hBridge3 : q11EdgeS005G006082P05AtanDown = N3.frac (1724393369) (34359738368) := by simp only [q11EdgeS005G006082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1724393369 : Int) * (1724393369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2973532491051170161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanDown) = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P05AtanDown ^ 2) = (q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanDown) := pow_two q11EdgeS005G006082P05AtanDown
  have hBridge10 : (q11EdgeS005G006082P05AtanDown ^ 2) = N3.frac (2973532491051170161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (232468140348684041574604028084300567020627662058691481927909743897084933142387090537135466801 : Int) * (2973532491051170161 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (691251568461055498884292636513647404673881601931723878246175777773050740874133346470701135948332129606017324961 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P05AtanP5 * (q11EdgeS005G006082P05AtanDown ^ 2)) = N3.frac (691251568461055498884292636513647404673881601931723878246175777773050740874133346470701135948332129606017324961) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (691251568461055498884292636513647404673881601931723878246175777773050740874133346470701135948332129606017324961 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (691251568461055498884292636513647404673881601931723878246175777773050740874133346470701135948332129606017324961 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P05AtanP5 * (q11EdgeS005G006082P05AtanDown ^ 2)) = q11EdgeS005G006082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P05AtanDown ^ 2) 5 q11EdgeS005G006082P05AtanP5 q11EdgeS005G006082P05AtanP6 q11EdgeS005G006082P05AtanP5_exact hBridge19
def q11EdgeS005G006082P05AtanSeries : QI := ⟨((210143951965435731570114177305703369430091024211040117587667375360766415463855877532101572681400842290831014816402714735940964707074941494911 : Rat) / (45045 * 2 ^ 455)), ((210143951969247229893214314355695269164767620333090918154763729548453439561312440812825598521483032724502087474960716995281826982186712979841 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS005G006082P05AtanShifted : QI := ⟨((117949967995473196063945728596745892832453580588077007371555800427746289605984247472821614581548653826052846049248841671242729064383302628667986111457200207 : Rat) / (4295825958251953125 * 2 ^ 455)), ((117949967995836688870521665136966265652848471811906990378518200540974138236503520576762535545193406409982433535867339623787523767701408520953725335831246769 : Rat) / (4295825958251953125 * 2 ^ 455))⟩
def q11EdgeS005G006082P05AtanPositive : QI := ⟨((117949967995473196063945728596745892832453580588077007371555800427746289605984247472821614581548653826052846049248841671242729064383302628667986111457200207 : Rat) / (4295825958251953125 * 2 ^ 455)), ((117949967995836688870521665136966265652848471811906990378518200540974138236503520576762535545193406409982433535867339623787523767701408520953725335831246769 : Rat) / (4295825958251953125 * 2 ^ 455))⟩
def q11EdgeS005G006082P05AtanValue : QI := ⟨((324491218943 : Rat) / 1099511627776), ((324491218945 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5a045abebfacb3c1 : q11EdgeS005G006082P05AtanSeries.lo = N3.frac (210143951965435731570114177305703369430091024211040117587667375360766415463855877532101572681400842290831014816402714735940964707074941494911) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G006082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f4165a8cca8b05cb : q11EdgeS005G006082P05AtanSeries.hi = N3.frac (210143951969247229893214314355695269164767620333090918154763729548453439561312440812825598521483032724502087474960716995281826982186712979841) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G006082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P05AtanSeries_exact : atser q11EdgeS005G006082P05AtanRatio = q11EdgeS005G006082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G006082P05AtanRatio q11EdgeS005G006082P05AtanDown q11EdgeS005G006082P05AtanUp q11EdgeS005G006082P05AtanH0 q11EdgeS005G006082P05AtanP6 q11EdgeS005G006082P05AtanSeries
    q11EdgeS005G006082P05AtanDown_exact q11EdgeS005G006082P05AtanUp_exact q11EdgeS005G006082P05AtanH0_exact q11EdgeS005G006082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P05AtanDown = N3.frac (1724393369) (34359738368) := by simp only [q11EdgeS005G006082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082P05AtanUp = N3.frac (55180587809) (1099511627776) := by simp only [q11EdgeS005G006082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082P05AtanH0 = N3.frac (7940310808645227291181918029222746046689790165010610652678853894542227788692702804546369386268809249907019957) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_5c45786f1dfe37a2
  have hBridge7 : q11EdgeS005G006082P05AtanP6 = N3.frac (691251568461055498884292636513647404673881601931723878246175777773050740874133346470701135948332129606017324961) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_14a32f8765bc2254
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (34359738368 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 34359738368 ≤ (1724393369 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G006082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1724393369 : Int) * (7940310808645227291181918029222746046689790165010610652678853894542227788692702804546369386268809249907019957 : Int) * (((3465 * 2 ^ 385 : Nat) : Int) : Int) = (13692219306226857814411931622293251506882838560545712824120177742268442889309229894847462422706534322065529080401465133 : Int) * 34359738368 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanH0) = N3.frac (13692219306226857814411931622293251506882838560545712824120177742268442889309229894847462422706534322065529080401465133) (((3465 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1724393369 : Int) * (691251568461055498884292636513647404673881601931723878246175777773050740874133346470701135948332129606017324961 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (1191989620965093637017061120659660862623701041862162246386668860800266284463892806275856591610071450902264857661866583609 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanP6) = N3.frac (1191989620965093637017061120659660862623701041862162246386668860800266284463892806275856591610071450902264857661866583609) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1191989620965093637017061120659660862623701041862162246386668860800266284463892806275856591610071450902264857661866583609 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (1191989620965093637017061120659660862623701041862162246386668860800266284463892806275856591610071450902264857661866583609 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanP6) / (13 : Rat)) = N3.frac (1191989620965093637017061120659660862623701041862162246386668860800266284463892806275856591610071450902264857661866583609) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((13692219306226857814411931622293251506882838560545712824120177742268442889309229894847462422706534322065529080401465133 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (1191989620965093637017061120659660862623701041862162246386668860800266284463892806275856591610071450902264857661866583609 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (210143951965435731570114177305703369430091024211040117587667375360766415463855877532101572681400842290831014816402714735940964707074941494911 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanH0) - ((q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanP6) / (13 : Rat))) = N3.frac (210143951965435731570114177305703369430091024211040117587667375360766415463855877532101572681400842290831014816402714735940964707074941494911) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((13692219306226857814411931622293251506882838560545712824120177742268442889309229894847462422706534322065529080401465133 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (1191989620965093637017061120659660862623701041862162246386668860800266284463892806275856591610071450902264857661866583609 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (210143951965435739830602250593802273958324590382489895569915595465550782923471082877946924016177989782517194674197869488636428303810365905281 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanH0) + ((q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanP6) / (13 : Rat))) = N3.frac (210143951965435739830602250593802273958324590382489895569915595465550782923471082877946924016177989782517194674197869488636428303810365905281) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((55180587809 : Int) * 34359738368 - (1724393369 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := by decide +kernel
  have hBridge43 : (q11EdgeS005G006082P05AtanUp - q11EdgeS005G006082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((210143951965435739830602250593802273958324590382489895569915595465550782923471082877946924016177989782517194674197869488636428303810365905281 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 455 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (210143951969247229893214314355695269164767620333090918154763729548453439561312440812825598521483032724502087474960716995281826982186712979841 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanH0) + ((q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G006082P05AtanUp - q11EdgeS005G006082P05AtanDown)) = N3.frac (210143951969247229893214314355695269164767620333090918154763729548453439561312440812825598521483032724502087474960716995281826982186712979841) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G006082P05AtanSeries.lo = N3.frac (210143951965435731570114177305703369430091024211040117587667375360766415463855877532101572681400842290831014816402714735940964707074941494911) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5a045abebfacb3c1
  have hBridge52 : q11EdgeS005G006082P05AtanSeries.hi = N3.frac (210143951969247229893214314355695269164767620333090918154763729548453439561312440812825598521483032724502087474960716995281826982186712979841) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f4165a8cca8b05cb
  have hInt53 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (210143951965435731570114177305703369430091024211040117587667375360766415463855877532101572681400842290831014816402714735940964707074941494911 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (210143951965435731570114177305703369430091024211040117587667375360766415463855877532101572681400842290831014816402714735940964707074941494911 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanH0) - ((q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanP6) / (13 : Rat))) = q11EdgeS005G006082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (210143951969247229893214314355695269164767620333090918154763729548453439561312440812825598521483032724502087474960716995281826982186712979841 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (210143951969247229893214314355695269164767620333090918154763729548453439561312440812825598521483032724502087474960716995281826982186712979841 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanH0) + ((q11EdgeS005G006082P05AtanDown * q11EdgeS005G006082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G006082P05AtanUp - q11EdgeS005G006082P05AtanDown)) = q11EdgeS005G006082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b5720c4fcf1856cc : q11EdgeS005G006082P05AtanShifted.lo = N3.frac (117949967995473196063945728596745892832453580588077007371555800427746289605984247472821614581548653826052846049248841671242729064383302628667986111457200207) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G006082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b78241ed917126a : q11EdgeS005G006082P05AtanShifted.hi = N3.frac (117949967995836688870521665136966265652848471811906990378518200540974138236503520576762535545193406409982433535867339623787523767701408520953725335831246769) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G006082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P05AtanShifted_exact : atanS q11EdgeS005G006082P05AtanReduced = q11EdgeS005G006082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G006082P05AtanReduced q11EdgeS005G006082P05AtanRatio q11EdgeS005G006082P05AtanIndex q11EdgeS005G006082P05AtanSeries q11EdgeS005G006082P05AtanShifted
    q11EdgeS005G006082P05AtanIndex_exact q11EdgeS005G006082P05AtanRatio_exact q11EdgeS005G006082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082P05AtanSeries.lo = N3.frac (210143951965435731570114177305703369430091024211040117587667375360766415463855877532101572681400842290831014816402714735940964707074941494911) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5a045abebfacb3c1
  have hBridge9 : q11EdgeS005G006082P05AtanSeries.hi = N3.frac (210143951969247229893214314355695269164767620333090918154763729548453439561312440812825598521483032724502087474960716995281826982186712979841) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f4165a8cca8b05cb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (210143951965435731570114177305703369430091024211040117587667375360766415463855877532101572681400842290831014816402714735940964707074941494911 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (117949967995473196063945728596745892832453580588077007371555800427746289605984247472821614581548653826052846049248841671242729064383302628667986111457200207 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G006082P05AtanSeries.lo) = N3.frac (117949967995473196063945728596745892832453580588077007371555800427746289605984247472821614581548653826052846049248841671242729064383302628667986111457200207) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (210143951969247229893214314355695269164767620333090918154763729548453439561312440812825598521483032724502087474960716995281826982186712979841 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (117949967995836688870521665136966265652848471811906990378518200540974138236503520576762535545193406409982433535867339623787523767701408520953725335831246769 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G006082P05AtanSeries.hi) = N3.frac (117949967995836688870521665136966265652848471811906990378518200540974138236503520576762535545193406409982433535867339623787523767701408520953725335831246769) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G006082P05AtanShifted.lo = N3.frac (117949967995473196063945728596745892832453580588077007371555800427746289605984247472821614581548653826052846049248841671242729064383302628667986111457200207) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b5720c4fcf1856cc
  have hBridge21 : q11EdgeS005G006082P05AtanShifted.hi = N3.frac (117949967995836688870521665136966265652848471811906990378518200540974138236503520576762535545193406409982433535867339623787523767701408520953725335831246769) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_7b78241ed917126a
  have hInt22 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (117949967995473196063945728596745892832453580588077007371555800427746289605984247472821614581548653826052846049248841671242729064383302628667986111457200207 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (117949967995473196063945728596745892832453580588077007371555800427746289605984247472821614581548653826052846049248841671242729064383302628667986111457200207 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G006082P05AtanSeries.lo) = q11EdgeS005G006082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (117949967995836688870521665136966265652848471811906990378518200540974138236503520576762535545193406409982433535867339623787523767701408520953725335831246769 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (117949967995836688870521665136966265652848471811906990378518200540974138236503520576762535545193406409982433535867339623787523767701408520953725335831246769 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G006082P05AtanSeries.hi) = q11EdgeS005G006082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G006082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b49a5ecb5dec1824 : q11EdgeS005G006082P05AtanPositive.lo = N3.frac (117949967995473196063945728596745892832453580588077007371555800427746289605984247472821614581548653826052846049248841671242729064383302628667986111457200207) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G006082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6ba6b0725688eba5 : q11EdgeS005G006082P05AtanPositive.hi = N3.frac (117949967995836688870521665136966265652848471811906990378518200540974138236503520576762535545193406409982433535867339623787523767701408520953725335831246769) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G006082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P05AtanPositive_exact : atanP q11EdgeS005G006082P05AtanMagnitude = q11EdgeS005G006082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G006082P05AtanMagnitude q11EdgeS005G006082P05AtanReduced q11EdgeS005G006082P05AtanShifted q11EdgeS005G006082P05AtanPositive
    q11EdgeS005G006082P05AtanReduced_exact q11EdgeS005G006082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P05AtanMagnitude = N3.frac (1616752237351113286573) (5318252907925000000000) := by simp only [q11EdgeS005G006082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (5318252907925000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (1616752237351113286573 : Int) * 1 ≤ (1 : Int) * 5318252907925000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G006082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082P05AtanShifted.lo = N3.frac (117949967995473196063945728596745892832453580588077007371555800427746289605984247472821614581548653826052846049248841671242729064383302628667986111457200207) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b5720c4fcf1856cc
  have hBridge10 : q11EdgeS005G006082P05AtanShifted.hi = N3.frac (117949967995836688870521665136966265652848471811906990378518200540974138236503520576762535545193406409982433535867339623787523767701408520953725335831246769) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_7b78241ed917126a
  have hBridge11 : q11EdgeS005G006082P05AtanPositive.lo = N3.frac (117949967995473196063945728596745892832453580588077007371555800427746289605984247472821614581548653826052846049248841671242729064383302628667986111457200207) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b49a5ecb5dec1824
  have hBridge12 : q11EdgeS005G006082P05AtanPositive.hi = N3.frac (117949967995836688870521665136966265652848471811906990378518200540974138236503520576762535545193406409982433535867339623787523767701408520953725335831246769) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_6ba6b0725688eba5
  have hInt13 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (117949967995473196063945728596745892832453580588077007371555800427746289605984247472821614581548653826052846049248841671242729064383302628667986111457200207 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (117949967995473196063945728596745892832453580588077007371555800427746289605984247472821614581548653826052846049248841671242729064383302628667986111457200207 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G006082P05AtanShifted.lo = q11EdgeS005G006082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (117949967995836688870521665136966265652848471811906990378518200540974138236503520576762535545193406409982433535867339623787523767701408520953725335831246769 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (117949967995836688870521665136966265652848471811906990378518200540974138236503520576762535545193406409982433535867339623787523767701408520953725335831246769 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G006082P05AtanShifted.hi = q11EdgeS005G006082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G006082P05AtanValue_exact : atanI q11EdgeS005G006082P05AtanArgument = q11EdgeS005G006082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G006082P05AtanArgument q11EdgeS005G006082P05AtanMagnitude q11EdgeS005G006082P05AtanPositive q11EdgeS005G006082P05AtanValue
    q11EdgeS005G006082P05AtanMagnitude_exact q11EdgeS005G006082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P05AtanArgument = N3.frac (1616752237351113286573) (5318252907925000000000) := by simp only [q11EdgeS005G006082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (5318252907925000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 5318252907925000000000 ≤ (1616752237351113286573 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G006082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082P05AtanPositive.lo = N3.frac (117949967995473196063945728596745892832453580588077007371555800427746289605984247472821614581548653826052846049248841671242729064383302628667986111457200207) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b49a5ecb5dec1824
  have hBridge10 : q11EdgeS005G006082P05AtanPositive.hi = N3.frac (117949967995836688870521665136966265652848471811906990378518200540974138236503520576762535545193406409982433535867339623787523767701408520953725335831246769) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_6ba6b0725688eba5
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (324491218943 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) ≤ (117949967995473196063945728596745892832453580588077007371555800427746289605984247472821614581548653826052846049248841671242729064383302628667986111457200207 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 219473219523280677755630100943529644401957505983156780228945867094001213824624914594048563724970967997121721438891450359229079250704484068066762954094149632 rfl
  have hInt13 : (117949967995473196063945728596745892832453580588077007371555800427746289605984247472821614581548653826052846049248841671242729064383302628667986111457200207 : Int) * 1099511627776 < ((324491218943 : Int)+1) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 180190480866070059363440833215591012946184279809814924182427741574112759967709185213425507068504127348148637273929106098486571754678171931933237045905850367 rfl
  have hBridge14 : (rdn q11EdgeS005G006082P05AtanPositive.lo) = N3.frac (324491218943) 1099511627776 := root129_rdn_cert (324491218943 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((324491218945 : Int)-1) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) < (117949967995836688870521665136966265652848471811906990378518200540974138236503520576762535545193406409982433535867339623787523767701408520953725335831246769 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 219474086577104642925938980294383927681577097249832765540530815742665602686668864060178924288698668631956664440721319702547026205551883971026393026730655743 rfl
  have hInt17 : (117949967995836688870521665136966265652848471811906990378518200540974138236503520576762535545193406409982433535867339623787523767701408520953725335831246769 : Int) * 1099511627776 ≤ (324491218945 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 180189613812246094193131953864736729666564688543138938870842792925448371105665235747295146504776426713313694272099236755168624799830772028973606973269344256 rfl
  have hBridge18 : (rup q11EdgeS005G006082P05AtanPositive.hi) = N3.frac (324491218945) 1099511627776 := root129_rup_cert (324491218945 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G006082P05AtanValue.lo = N3.frac (324491218943) (1099511627776) := by simp only [q11EdgeS005G006082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G006082P05AtanValue.hi = N3.frac (324491218945) (1099511627776) := by simp only [q11EdgeS005G006082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (324491218943 : Int) * 1099511627776 = (324491218943 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G006082P05AtanPositive.lo) = q11EdgeS005G006082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (324491218945 : Int) * 1099511627776 = (324491218945 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G006082P05AtanPositive.hi) = q11EdgeS005G006082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G006082P05 : EV := ⟨⟨((56368656735 : Rat) / 1099511627776), ((28184328403 : Rat) / 549755813888)⟩, ⟨((194489830253 : Rat) / 1099511627776), ((388979660895 : Rat) / 2199023255552)⟩, ⟨((324491218943 : Rat) / 1099511627776), ((324491218945 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G006082P05AtU_exact : edge q11EdgeS005G006082P05U q11EdgeS005G006082Y = q11EdgeS005G006082P05 := by
  refine q11Edge082_exact q11EdgeS005G006082P05U q11EdgeS005G006082Y q11EdgeS005G006082P05LogArgument q11EdgeS005G006082P05AtanArgument q11EdgeS005G006082P05LogValue q11EdgeS005G006082P05AtanValue q11EdgeS005G006082P05
    q11EdgeS005G006082P05LogArgument_exact q11EdgeS005G006082P05AtanArgument_exact q11EdgeS005G006082P05LogValue_exact q11EdgeS005G006082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P05U = N3.frac (1616752237351113286573) (4657381742732039322500) := by simp only [q11EdgeS005G006082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (4657381742732039322500 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 4657381742732039322500 ≤ (1616752237351113286573 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G006082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1862952697092815729 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1862952697092815729 ≤ (2127301163170000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G006082P05LogValue.lo = N3.frac (194489830253) (549755813888) := by simp only [q11EdgeS005G006082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G006082P05LogValue.hi = N3.frac (388979660895) (1099511627776) := by simp only [q11EdgeS005G006082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (194489830253 : Int) * (1099511627776 : Int) = (194489830253 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P05LogValue.lo) = N3.frac (194489830253) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (388979660895 : Int) * (2199023255552 : Int) = (388979660895 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P05LogValue.hi) = N3.frac (388979660895) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G006082P05AtanValue.lo = N3.frac (324491218943) (1099511627776) := by simp only [q11EdgeS005G006082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G006082P05AtanValue.hi = N3.frac (324491218945) (1099511627776) := by simp only [q11EdgeS005G006082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((194489830253 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-905021797523 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P05LogValue.lo) - (1 : Rat)) = N3.frac (-905021797523) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4657381742732039322500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5120845381125528212870015221760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1616752237351113286573 : Int) * (-905021797523 : Int) * (5120845381125528212870015221760000 : Int) = (-1463196015996836486699504680558679 : Int) * 4657381742732039322500 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1463196015996836486699504680558679) (5120845381125528212870015221760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2127301163170000000 : Int) * (324491218943 : Int) * (16002641816017275665218797568 : Int) = (5392894902311679983822734375 : Int) * 1862952697092815729 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G006082Y * q11EdgeS005G006082P05AtanValue.lo) = N3.frac (5392894902311679983822734375) (16002641816017275665218797568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5120845381125528212870015221760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (5120845381125528212870015221760000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-1463196015996836486699504680558679 : Int) * 16002641816017275665218797568 + (5392894902311679983822734375 : Int) * 5120845381125528212870015221760000) * (5120845381125528212870015221760000 : Int) = (262530352742901108123770319441321 : Int) * 5120845381125528212870015221760000 * 16002641816017275665218797568 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P05AtanValue.lo)) = N3.frac (262530352742901108123770319441321) (5120845381125528212870015221760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((388979660895 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1810043594657 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1810043594657) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4657381742732039322500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (10241690762251056425740030443520000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1616752237351113286573 : Int) * (-1810043594657 : Int) * (10241690762251056425740030443520000 : Int) = (-2926392031364756353069426292640461 : Int) * 4657381742732039322500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P05LogValue.hi) - (1 : Rat))) = N3.frac (-2926392031364756353069426292640461) (10241690762251056425740030443520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2127301163170000000 : Int) * (324491218945 : Int) * (16002641816017275665218797568 : Int) = (5392894902344919064497265625 : Int) * 1862952697092815729 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G006082Y * q11EdgeS005G006082P05AtanValue.hi) = N3.frac (5392894902344919064497265625) (16002641816017275665218797568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10241690762251056425740030443520000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (10241690762251056425740030443520000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-2926392031364756353069426292640461 : Int) * 16002641816017275665218797568 + (5392894902344919064497265625 : Int) * 10241690762251056425740030443520000) * (10241690762251056425740030443520000 : Int) = (525060706135991848208823707359539 : Int) * 10241690762251056425740030443520000 * 16002641816017275665218797568 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P05AtanValue.hi)) = N3.frac (525060706135991848208823707359539) (10241690762251056425740030443520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5120845381125528212870015221760000 : Nat) := by decide +kernel
  have hInt79 : (56368656735 : Int) * 5120845381125528212870015221760000 ≤ (262530352742901108123770319441321 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (262530352742901108123770319441321 : Int) * 1099511627776 < ((56368656735 : Int)+1) * 5120845381125528212870015221760000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P05AtanValue.lo))) = N3.frac (56368656735) 1099511627776 := root129_rdn_cert (56368656735 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10241690762251056425740030443520000 : Nat) := by decide +kernel
  have hInt83 : ((56368656806 : Int)-1) * 10241690762251056425740030443520000 < (525060706135991848208823707359539 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (525060706135991848208823707359539 : Int) * 1099511627776 ≤ (56368656806 : Int) * 10241690762251056425740030443520000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P05AtanValue.hi))) = N3.frac (56368656806) 1099511627776 := root129_rup_cert (56368656806 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G006082P05.g.lo = N3.frac (56368656735) (1099511627776) := by simp only [q11EdgeS005G006082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (56368656735 : Int) * 1099511627776 = (56368656735 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P05AtanValue.lo))) = q11EdgeS005G006082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G006082P05.g.hi = N3.frac (28184328403) (549755813888) := by simp only [q11EdgeS005G006082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (56368656806 : Int) * 549755813888 = (28184328403 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P05AtanValue.hi))) = q11EdgeS005G006082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G006082P05.l.lo = N3.frac (194489830253) (1099511627776) := by simp only [q11EdgeS005G006082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (194489830253 : Int) * 1099511627776 = (194489830253 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P05LogValue.lo) = q11EdgeS005G006082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G006082P05.l.hi = N3.frac (388979660895) (2199023255552) := by simp only [q11EdgeS005G006082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (388979660895 : Int) * 2199023255552 = (388979660895 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P05LogValue.hi) = q11EdgeS005G006082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G006082P05.a.lo = N3.frac (324491218943) (1099511627776) := by simp only [q11EdgeS005G006082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (324491218943 : Int) * 1099511627776 = (324491218943 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G006082P05AtanValue.lo = q11EdgeS005G006082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G006082P05.a.hi = N3.frac (324491218945) (1099511627776) := by simp only [q11EdgeS005G006082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (324491218945 : Int) * 1099511627776 = (324491218945 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G006082P05AtanValue.hi = q11EdgeS005G006082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G006082P05_exact : edge (q11EdgeS005G006082X - pinnedEdge 5) q11EdgeS005G006082Y = q11EdgeS005G006082P05 := by
  rw [q11EdgeS005G006082P05U_exact]
  exact q11EdgeS005G006082P05AtU_exact

end Li2Lean.P0.Q11Data
end
