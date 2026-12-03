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

def q11EdgeS005G006082E2U : Rat := ((-7245604446444861902479 : Rat) / 9314763485464078645000)
def q11EdgeS005G006082E2LogArgument : Rat := ((165634039764952427784336123755545235306345441 : Rat) / 86764818790134910858443924638745036025000000)
def q11EdgeS005G006082E2AtanArgument : Rat := ((-7245604446444861902479 : Rat) / 10636505815850000000000)
theorem q11EdgeS005G006082E2U_exact : q11EdgeS005G006082X - 2 = q11EdgeS005G006082E2U := by
  have hBridge1 : q11EdgeS005G006082X = N3.frac (11383922524483295387521) (9314763485464078645000) := by simp only [q11EdgeS005G006082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11383922524483295387521 : Int) * 1 - (2 : Int) * 9314763485464078645000) * (9314763485464078645000 : Int) = (-7245604446444861902479 : Int) * 9314763485464078645000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082X - (2 : Rat)) = N3.frac (-7245604446444861902479) (9314763485464078645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G006082E2U = N3.frac (-7245604446444861902479) (9314763485464078645000) := by simp only [q11EdgeS005G006082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-7245604446444861902479 : Int) * 9314763485464078645000 = (-7245604446444861902479 : Int) * 9314763485464078645000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G006082X - (2 : Rat)) = q11EdgeS005G006082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G006082E2LogArgument_exact : q11EdgeS005G006082E2U ^ 2 + q11EdgeS005G006082Y ^ 2 = q11EdgeS005G006082E2LogArgument := by
  have hBridge1 : q11EdgeS005G006082E2U = N3.frac (-7245604446444861902479) (9314763485464078645000) := by simp only [q11EdgeS005G006082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-7245604446444861902479 : Int) * (-7245604446444861902479 : Int) * (86764818790134910858443924638745036025000000 : Int) = (52498783794341553673113623755545235306345441 : Int) * 9314763485464078645000 * 9314763485464078645000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082E2U * q11EdgeS005G006082E2U) = N3.frac (52498783794341553673113623755545235306345441) (86764818790134910858443924638745036025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E2U ^ 2) = (q11EdgeS005G006082E2U * q11EdgeS005G006082E2U) := pow_two q11EdgeS005G006082E2U
  have hBridge8 : (q11EdgeS005G006082E2U ^ 2) = N3.frac (52498783794341553673113623755545235306345441) (86764818790134910858443924638745036025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((52498783794341553673113623755545235306345441 : Int) * 3470592751605396434337756985549801441 + (4525410238824434964448900000000000000 : Int) * 86764818790134910858443924638745036025000000) * (86764818790134910858443924638745036025000000 : Int) = (165634039764952427784336123755545235306345441 : Int) * 86764818790134910858443924638745036025000000 * 3470592751605396434337756985549801441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G006082E2U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = N3.frac (165634039764952427784336123755545235306345441) (86764818790134910858443924638745036025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G006082E2LogArgument = N3.frac (165634039764952427784336123755545235306345441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (165634039764952427784336123755545235306345441 : Int) * 86764818790134910858443924638745036025000000 = (165634039764952427784336123755545235306345441 : Int) * 86764818790134910858443924638745036025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G006082E2U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = q11EdgeS005G006082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G006082E2AtanArgument_exact : q11EdgeS005G006082E2U / q11EdgeS005G006082Y = q11EdgeS005G006082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G006082E2U = N3.frac (-7245604446444861902479) (9314763485464078645000) := by simp only [q11EdgeS005G006082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082Y = N3.frac (2127301163170000000) (1862952697092815729) := by simp only [q11EdgeS005G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2127301163170000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-7245604446444861902479 : Int) * 1862952697092815729 * (10636505815850000000000 : Int) = (-7245604446444861902479 : Int) * 9314763485464078645000 * (2127301163170000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082E2U / q11EdgeS005G006082Y) = N3.frac (-7245604446444861902479) (10636505815850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G006082E2AtanArgument = N3.frac (-7245604446444861902479) (10636505815850000000000) := by simp only [q11EdgeS005G006082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-7245604446444861902479 : Int) * 10636505815850000000000 = (-7245604446444861902479 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082E2U / q11EdgeS005G006082Y) = q11EdgeS005G006082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G006082E2LogK : Int := 1
def q11EdgeS005G006082E2LogDown : Rat := ((1049483853113 : Rat) / 1099511627776)
def q11EdgeS005G006082E2LogUp : Rat := ((524741926557 : Rat) / 549755813888)
def q11EdgeS005G006082E2LogY : Rat := ((-50027774663 : Rat) / 2148995480889)
theorem q11EdgeS005G006082E2LogK_exact : logRed q11EdgeS005G006082E2LogArgument = q11EdgeS005G006082E2LogK := by
  have hBridge1 : q11EdgeS005G006082E2LogArgument = N3.frac (165634039764952427784336123755545235306345441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (86764818790134910858443924638745036025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (41649852355793110903749145181981290810824161 : Int) * 165634039764952427784336123755545235306345441 + (-79509568480631721949197360483196303719361527 : Int) * 86764818790134910858443924638745036025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G006082E2LogArgument.num = (165634039764952427784336123755545235306345441 : Int) ∧ q11EdgeS005G006082E2LogArgument.den = (86764818790134910858443924638745036025000000 : Nat) := N3.canonical hInt2 (41649852355793110903749145181981290810824161) (-79509568480631721949197360483196303719361527) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 165634039764952427784336123755545235306345441 := by decide +kernel
  have hInt6 : (165634039764952427784336123755545235306345441 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 165634039764952427784336123755545235306345441 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 86764818790134910858443924638745036025000000 := by decide +kernel
  have hInt9 : (86764818790134910858443924638745036025000000 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 86764818790134910858443924638745036025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (173529637580269821716887849277490072050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (165634039764952427784336123755545235306345441 : Int) * 1 * (173529637580269821716887849277490072050000000 : Int) = (165634039764952427784336123755545235306345441 : Int) * 86764818790134910858443924638745036025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082E2LogArgument / pow2z (1 : Int)) = N3.frac (165634039764952427784336123755545235306345441) (173529637580269821716887849277490072050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (173529637580269821716887849277490072050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (165634039764952427784336123755545235306345441 : Int) * 3 ≤ (4 : Int) * 173529637580269821716887849277490072050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G006082E2LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (173529637580269821716887849277490072050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 173529637580269821716887849277490072050000000 ≤ (165634039764952427784336123755545235306345441 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G006082E2LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 145 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G006082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G006082E2LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 165634039764952427784336123755545235306345441 : Int) - (Nat.log2 86764818790134910858443924638745036025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G006082E2LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G006082E2LogDown_exact : rdn (q11EdgeS005G006082E2LogArgument / pow2z q11EdgeS005G006082E2LogK) = q11EdgeS005G006082E2LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082E2LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G006082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G006082E2LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082E2LogArgument = N3.frac (165634039764952427784336123755545235306345441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (173529637580269821716887849277490072050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (165634039764952427784336123755545235306345441 : Int) * 1 * (173529637580269821716887849277490072050000000 : Int) = (165634039764952427784336123755545235306345441 : Int) * 86764818790134910858443924638745036025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082E2LogArgument / pow2z q11EdgeS005G006082E2LogK) = N3.frac (165634039764952427784336123755545235306345441) (173529637580269821716887849277490072050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (173529637580269821716887849277490072050000000 : Nat) := by decide +kernel
  have hInt17 : (1049483853113 : Int) * 173529637580269821716887849277490072050000000 ≤ (165634039764952427784336123755545235306345441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (165634039764952427784336123755545235306345441 : Int) * 1099511627776 < ((1049483853113 : Int)+1) * 173529637580269821716887849277490072050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G006082E2LogArgument / pow2z q11EdgeS005G006082E2LogK)) = N3.frac (1049483853113) 1099511627776 := root129_rdn_cert (1049483853113 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082E2LogDown = N3.frac (1049483853113) (1099511627776) := by simp only [q11EdgeS005G006082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1049483853113 : Int) * 1099511627776 = (1049483853113 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G006082E2LogArgument / pow2z q11EdgeS005G006082E2LogK)) = q11EdgeS005G006082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082E2LogUp_exact : rup (q11EdgeS005G006082E2LogArgument / pow2z q11EdgeS005G006082E2LogK) = q11EdgeS005G006082E2LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082E2LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G006082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G006082E2LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082E2LogArgument = N3.frac (165634039764952427784336123755545235306345441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (173529637580269821716887849277490072050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (165634039764952427784336123755545235306345441 : Int) * 1 * (173529637580269821716887849277490072050000000 : Int) = (165634039764952427784336123755545235306345441 : Int) * 86764818790134910858443924638745036025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082E2LogArgument / pow2z q11EdgeS005G006082E2LogK) = N3.frac (165634039764952427784336123755545235306345441) (173529637580269821716887849277490072050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (173529637580269821716887849277490072050000000 : Nat) := by decide +kernel
  have hInt17 : ((1049483853114 : Int)-1) * 173529637580269821716887849277490072050000000 < (165634039764952427784336123755545235306345441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (165634039764952427784336123755545235306345441 : Int) * 1099511627776 ≤ (1049483853114 : Int) * 173529637580269821716887849277490072050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G006082E2LogArgument / pow2z q11EdgeS005G006082E2LogK)) = N3.frac (1049483853114) 1099511627776 := root129_rup_cert (1049483853114 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082E2LogUp = N3.frac (524741926557) (549755813888) := by simp only [q11EdgeS005G006082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1049483853114 : Int) * 549755813888 = (524741926557 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G006082E2LogArgument / pow2z q11EdgeS005G006082E2LogK)) = q11EdgeS005G006082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082E2LogY_exact : logCoordinate q11EdgeS005G006082E2LogDown = q11EdgeS005G006082E2LogY := by
  have hBridge1 : q11EdgeS005G006082E2LogDown = N3.frac (1049483853113) (1099511627776) := by simp only [q11EdgeS005G006082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1049483853113 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-50027774663 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082E2LogDown - (1 : Rat)) = N3.frac (-50027774663) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1049483853113 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2148995480889 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082E2LogDown + (1 : Rat)) = N3.frac (2148995480889) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-50027774663 : Int) * 1099511627776 * (2148995480889 : Int) = (-50027774663 : Int) * 1099511627776 * (2148995480889 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G006082E2LogDown - (1 : Rat)) / (q11EdgeS005G006082E2LogDown + (1 : Rat))) = N3.frac (-50027774663) (2148995480889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G006082E2LogDown = ((q11EdgeS005G006082E2LogDown - (1 : Rat)) / (q11EdgeS005G006082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G006082E2LogDown = N3.frac (-50027774663) (2148995480889) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G006082E2LogY = N3.frac (-50027774663) (2148995480889) := by simp only [q11EdgeS005G006082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-50027774663 : Int) * 2148995480889 = (-50027774663 : Int) * 2148995480889 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G006082E2LogDown = q11EdgeS005G006082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G006082E2LogH0 : Rat := ((269632953725322793848435941250868735582875375658439717750165063440845613897517559573303522339135374973845186661437025107663044 : Rat) / 269584238372024785262610619236792042438924092546427403218816731162718881012791465396188704168128722482661323046874819911468795)
def q11EdgeS005G006082E2LogH1 : Rat := ((19464510504197107522939241984843352624379664417014281956098804718333534966373758493557809744986669721 : Rat) / 58374542855041850113430475599444303465719537049331082996198675602109751364146071496649124464367852395)
def q11EdgeS005G006082E2LogH2 : Rat := ((2529010529605233900986072397024222485855879918927826868655506166874546171424 : Rat) / 12640157577879852177813738495560654795579453167231104613433011719380765323995)
def q11EdgeS005G006082E2LogH3 : Rat := ((78234181079557275556928171208409805286975717280925 : Rat) / 547408427644187349927265338089903411982084884584719)
def q11EdgeS005G006082E2LogH4 : Rat := ((1882315642586458338866876 : Rat) / 16933332448564929335511177)
def q11EdgeS005G006082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082E2LogP1 : Rat := ((2502778237731904763569 : Rat) / 4618181576881344364230321)
def q11EdgeS005G006082E2LogP2 : Rat := ((6263898907264418797169931878640993789617761 : Rat) / 21327601077046260386776571613892340726574735763041)
def q11EdgeS005G006082E2LogP3 : Rat := ((15677149868454046018752104592944062750660061340088741691588149009 : Rat) / 98494734373089757229717442822550556848671063640761854130646844566603366161)
def q11EdgeS005G006082E2LogP4 : Rat := ((39236429520428379878235899276064348863234242140223310348230073096098854449554486653121 : Rat) / 454866567701624806078679030645020546486126262722060386983366303393062997642696661012850320501567681)
def q11EdgeS005G006082E2LogP5 : Rat := ((98200081930029825747858384090635870214934326177314595369952156919119265223991403423291127118912691620948849 : Rat) / 2100656402898894430617745084962015915108499422439694051055714788280926345554219210879392500011392642722036283482141453855601)
def q11EdgeS005G006082E2LogP6 : Rat := ((245773027997968712390097121875135050681445381597374449608046988563958401706766188032378763817427585313826350276583187694787682081 : Rat) / 9701212699225508932127159801664151492147135620290350919710489562007730013427555637853447996388666679218721855029995049136664486461466312976239877921)
theorem q11EdgeS005G006082E2LogH6_exact : hsum (q11EdgeS005G006082E2LogY ^ 2) 6 0 = q11EdgeS005G006082E2LogH6 := by
  have hBridge1 : q11EdgeS005G006082E2LogY = N3.frac (-50027774663) (2148995480889) := by simp only [q11EdgeS005G006082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-50027774663 : Int) * (-50027774663 : Int) * (4618181576881344364230321 : Int) = (2502778237731904763569 : Int) * 2148995480889 * 2148995480889 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogY) = N3.frac (2502778237731904763569) (4618181576881344364230321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E2LogY ^ 2) = (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogY) := pow_two q11EdgeS005G006082E2LogY
  have hBridge8 : (q11EdgeS005G006082E2LogY ^ 2) = N3.frac (2502778237731904763569) (4618181576881344364230321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G006082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G006082E2LogH5_exact : hsum (q11EdgeS005G006082E2LogY ^ 2) 5 1 = q11EdgeS005G006082E2LogH5 := by
  have hBridge1 : q11EdgeS005G006082E2LogY = N3.frac (-50027774663) (2148995480889) := by simp only [q11EdgeS005G006082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-50027774663 : Int) * (-50027774663 : Int) * (4618181576881344364230321 : Int) = (2502778237731904763569 : Int) * 2148995480889 * 2148995480889 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogY) = N3.frac (2502778237731904763569) (4618181576881344364230321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E2LogY ^ 2) = (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogY) := pow_two q11EdgeS005G006082E2LogY
  have hBridge8 : (q11EdgeS005G006082E2LogY ^ 2) = N3.frac (2502778237731904763569) (4618181576881344364230321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2502778237731904763569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4618181576881344364230321 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082E2LogY ^ 2) * q11EdgeS005G006082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082E2LogY ^ 2) * q11EdgeS005G006082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082E2LogY ^ 2) * q11EdgeS005G006082E2LogH6)) = q11EdgeS005G006082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082E2LogY ^ 2) 5 0 q11EdgeS005G006082E2LogH6 q11EdgeS005G006082E2LogH5 q11EdgeS005G006082E2LogH6_exact hBridge32
theorem q11EdgeS005G006082E2LogH4_exact : hsum (q11EdgeS005G006082E2LogY ^ 2) 4 2 = q11EdgeS005G006082E2LogH4 := by
  have hBridge1 : q11EdgeS005G006082E2LogY = N3.frac (-50027774663) (2148995480889) := by simp only [q11EdgeS005G006082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-50027774663 : Int) * (-50027774663 : Int) * (4618181576881344364230321 : Int) = (2502778237731904763569 : Int) * 2148995480889 * 2148995480889 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogY) = N3.frac (2502778237731904763569) (4618181576881344364230321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E2LogY ^ 2) = (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogY) := pow_two q11EdgeS005G006082E2LogY
  have hBridge8 : (q11EdgeS005G006082E2LogY ^ 2) = N3.frac (2502778237731904763569) (4618181576881344364230321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082E2LogH4 = N3.frac (1882315642586458338866876) (16933332448564929335511177) := by simp only [q11EdgeS005G006082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (50799997345694788006533531 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2502778237731904763569 : Int) * (1 : Int) * (50799997345694788006533531 : Int) = (2502778237731904763569 : Int) * 4618181576881344364230321 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082E2LogY ^ 2) * q11EdgeS005G006082E2LogH5) = N3.frac (2502778237731904763569) (50799997345694788006533531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (50799997345694788006533531 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (16933332448564929335511177 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 50799997345694788006533531 + (2502778237731904763569 : Int) * 9) * (16933332448564929335511177 : Int) = (1882315642586458338866876 : Int) * 9 * 50799997345694788006533531 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082E2LogY ^ 2) * q11EdgeS005G006082E2LogH5)) = N3.frac (1882315642586458338866876) (16933332448564929335511177) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16933332448564929335511177 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16933332448564929335511177 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1882315642586458338866876 : Int) * 16933332448564929335511177 = (1882315642586458338866876 : Int) * 16933332448564929335511177 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082E2LogY ^ 2) * q11EdgeS005G006082E2LogH5)) = q11EdgeS005G006082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082E2LogY ^ 2) 4 1 q11EdgeS005G006082E2LogH5 q11EdgeS005G006082E2LogH4 q11EdgeS005G006082E2LogH5_exact hBridge32
theorem q11EdgeS005G006082E2LogH3_exact : hsum (q11EdgeS005G006082E2LogY ^ 2) 3 3 = q11EdgeS005G006082E2LogH3 := by
  have hBridge1 : q11EdgeS005G006082E2LogY = N3.frac (-50027774663) (2148995480889) := by simp only [q11EdgeS005G006082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-50027774663 : Int) * (-50027774663 : Int) * (4618181576881344364230321 : Int) = (2502778237731904763569 : Int) * 2148995480889 * 2148995480889 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogY) = N3.frac (2502778237731904763569) (4618181576881344364230321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E2LogY ^ 2) = (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogY) := pow_two q11EdgeS005G006082E2LogY
  have hBridge8 : (q11EdgeS005G006082E2LogY ^ 2) = N3.frac (2502778237731904763569) (4618181576881344364230321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082E2LogH3 = N3.frac (78234181079557275556928171208409805286975717280925) (547408427644187349927265338089903411982084884584719) := by simp only [q11EdgeS005G006082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082E2LogH4 = N3.frac (1882315642586458338866876) (16933332448564929335511177) := by simp only [q11EdgeS005G006082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16933332448564929335511177 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (78201203949169621418180762584271915997440697797817 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2502778237731904763569 : Int) * (1882315642586458338866876 : Int) * (78201203949169621418180762584271915997440697797817 : Int) = (4711018626807734106772660591127041362145640444 : Int) * 4618181576881344364230321 * 16933332448564929335511177 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082E2LogY ^ 2) * q11EdgeS005G006082E2LogH4) = N3.frac (4711018626807734106772660591127041362145640444) (78201203949169621418180762584271915997440697797817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (78201203949169621418180762584271915997440697797817 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (547408427644187349927265338089903411982084884584719 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 78201203949169621418180762584271915997440697797817 + (4711018626807734106772660591127041362145640444 : Int) * 7) * (547408427644187349927265338089903411982084884584719 : Int) = (78234181079557275556928171208409805286975717280925 : Int) * 7 * 78201203949169621418180762584271915997440697797817 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082E2LogY ^ 2) * q11EdgeS005G006082E2LogH4)) = N3.frac (78234181079557275556928171208409805286975717280925) (547408427644187349927265338089903411982084884584719) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (547408427644187349927265338089903411982084884584719 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (547408427644187349927265338089903411982084884584719 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (78234181079557275556928171208409805286975717280925 : Int) * 547408427644187349927265338089903411982084884584719 = (78234181079557275556928171208409805286975717280925 : Int) * 547408427644187349927265338089903411982084884584719 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082E2LogY ^ 2) * q11EdgeS005G006082E2LogH4)) = q11EdgeS005G006082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082E2LogY ^ 2) 3 2 q11EdgeS005G006082E2LogH4 q11EdgeS005G006082E2LogH3 q11EdgeS005G006082E2LogH4_exact hBridge32
theorem q11EdgeS005G006082E2LogH2_exact : hsum (q11EdgeS005G006082E2LogY ^ 2) 2 4 = q11EdgeS005G006082E2LogH2 := by
  have hBridge1 : q11EdgeS005G006082E2LogY = N3.frac (-50027774663) (2148995480889) := by simp only [q11EdgeS005G006082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-50027774663 : Int) * (-50027774663 : Int) * (4618181576881344364230321 : Int) = (2502778237731904763569 : Int) * 2148995480889 * 2148995480889 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogY) = N3.frac (2502778237731904763569) (4618181576881344364230321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E2LogY ^ 2) = (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogY) := pow_two q11EdgeS005G006082E2LogY
  have hBridge8 : (q11EdgeS005G006082E2LogY ^ 2) = N3.frac (2502778237731904763569) (4618181576881344364230321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082E2LogH2 = N3.frac (2529010529605233900986072397024222485855879918927826868655506166874546171424) (12640157577879852177813738495560654795579453167231104613433011719380765323995) := by simp only [q11EdgeS005G006082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082E2LogH3 = N3.frac (78234181079557275556928171208409805286975717280925) (547408427644187349927265338089903411982084884584719) := by simp only [q11EdgeS005G006082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (547408427644187349927265338089903411982084884584719 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2528031515575970435562747699112130959115890633446220922686602343876153064799 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2502778237731904763569 : Int) * (78234181079557275556928171208409805286975717280925 : Int) * (2528031515575970435562747699112130959115890633446220922686602343876153064799 : Int) = (195802805852693084664939582418305347997857096321189193780764599678621325 : Int) * 4618181576881344364230321 * 547408427644187349927265338089903411982084884584719 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082E2LogY ^ 2) * q11EdgeS005G006082E2LogH3) = N3.frac (195802805852693084664939582418305347997857096321189193780764599678621325) (2528031515575970435562747699112130959115890633446220922686602343876153064799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2528031515575970435562747699112130959115890633446220922686602343876153064799 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12640157577879852177813738495560654795579453167231104613433011719380765323995 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2528031515575970435562747699112130959115890633446220922686602343876153064799 + (195802805852693084664939582418305347997857096321189193780764599678621325 : Int) * 5) * (12640157577879852177813738495560654795579453167231104613433011719380765323995 : Int) = (2529010529605233900986072397024222485855879918927826868655506166874546171424 : Int) * 5 * 2528031515575970435562747699112130959115890633446220922686602343876153064799 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082E2LogY ^ 2) * q11EdgeS005G006082E2LogH3)) = N3.frac (2529010529605233900986072397024222485855879918927826868655506166874546171424) (12640157577879852177813738495560654795579453167231104613433011719380765323995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12640157577879852177813738495560654795579453167231104613433011719380765323995 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12640157577879852177813738495560654795579453167231104613433011719380765323995 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2529010529605233900986072397024222485855879918927826868655506166874546171424 : Int) * 12640157577879852177813738495560654795579453167231104613433011719380765323995 = (2529010529605233900986072397024222485855879918927826868655506166874546171424 : Int) * 12640157577879852177813738495560654795579453167231104613433011719380765323995 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082E2LogY ^ 2) * q11EdgeS005G006082E2LogH3)) = q11EdgeS005G006082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082E2LogY ^ 2) 2 3 q11EdgeS005G006082E2LogH3 q11EdgeS005G006082E2LogH2 q11EdgeS005G006082E2LogH3_exact hBridge32
theorem q11EdgeS005G006082E2LogH1_exact : hsum (q11EdgeS005G006082E2LogY ^ 2) 1 5 = q11EdgeS005G006082E2LogH1 := by
  have hBridge1 : q11EdgeS005G006082E2LogY = N3.frac (-50027774663) (2148995480889) := by simp only [q11EdgeS005G006082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-50027774663 : Int) * (-50027774663 : Int) * (4618181576881344364230321 : Int) = (2502778237731904763569 : Int) * 2148995480889 * 2148995480889 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogY) = N3.frac (2502778237731904763569) (4618181576881344364230321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E2LogY ^ 2) = (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogY) := pow_two q11EdgeS005G006082E2LogY
  have hBridge8 : (q11EdgeS005G006082E2LogY ^ 2) = N3.frac (2502778237731904763569) (4618181576881344364230321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082E2LogH1 = N3.frac (19464510504197107522939241984843352624379664417014281956098804718333534966373758493557809744986669721) (58374542855041850113430475599444303465719537049331082996198675602109751364146071496649124464367852395) := by simp only [q11EdgeS005G006082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082E2LogH2 = N3.frac (2529010529605233900986072397024222485855879918927826868655506166874546171424) (12640157577879852177813738495560654795579453167231104613433011719380765323995) := by simp only [q11EdgeS005G006082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12640157577879852177813738495560654795579453167231104613433011719380765323995 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (58374542855041850113430475599444303465719537049331082996198675602109751364146071496649124464367852395 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2502778237731904763569 : Int) * (2529010529605233900986072397024222485855879918927826868655506166874546171424 : Int) * (58374542855041850113430475599444303465719537049331082996198675602109751364146071496649124464367852395 : Int) = (6329552516490818462416785028584802473152067237254290699246184296951178325067994674768256864052256 : Int) * 4618181576881344364230321 * 12640157577879852177813738495560654795579453167231104613433011719380765323995 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082E2LogY ^ 2) * q11EdgeS005G006082E2LogH2) = N3.frac (6329552516490818462416785028584802473152067237254290699246184296951178325067994674768256864052256) (58374542855041850113430475599444303465719537049331082996198675602109751364146071496649124464367852395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (58374542855041850113430475599444303465719537049331082996198675602109751364146071496649124464367852395 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (58374542855041850113430475599444303465719537049331082996198675602109751364146071496649124464367852395 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 58374542855041850113430475599444303465719537049331082996198675602109751364146071496649124464367852395 + (6329552516490818462416785028584802473152067237254290699246184296951178325067994674768256864052256 : Int) * 3) * (58374542855041850113430475599444303465719537049331082996198675602109751364146071496649124464367852395 : Int) = (19464510504197107522939241984843352624379664417014281956098804718333534966373758493557809744986669721 : Int) * 3 * 58374542855041850113430475599444303465719537049331082996198675602109751364146071496649124464367852395 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082E2LogY ^ 2) * q11EdgeS005G006082E2LogH2)) = N3.frac (19464510504197107522939241984843352624379664417014281956098804718333534966373758493557809744986669721) (58374542855041850113430475599444303465719537049331082996198675602109751364146071496649124464367852395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58374542855041850113430475599444303465719537049331082996198675602109751364146071496649124464367852395 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (58374542855041850113430475599444303465719537049331082996198675602109751364146071496649124464367852395 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19464510504197107522939241984843352624379664417014281956098804718333534966373758493557809744986669721 : Int) * 58374542855041850113430475599444303465719537049331082996198675602109751364146071496649124464367852395 = (19464510504197107522939241984843352624379664417014281956098804718333534966373758493557809744986669721 : Int) * 58374542855041850113430475599444303465719537049331082996198675602109751364146071496649124464367852395 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082E2LogY ^ 2) * q11EdgeS005G006082E2LogH2)) = q11EdgeS005G006082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082E2LogY ^ 2) 1 4 q11EdgeS005G006082E2LogH2 q11EdgeS005G006082E2LogH1 q11EdgeS005G006082E2LogH2_exact hBridge32
theorem q11EdgeS005G006082E2LogH0_exact : hsum (q11EdgeS005G006082E2LogY ^ 2) 0 6 = q11EdgeS005G006082E2LogH0 := by
  have hBridge1 : q11EdgeS005G006082E2LogY = N3.frac (-50027774663) (2148995480889) := by simp only [q11EdgeS005G006082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-50027774663 : Int) * (-50027774663 : Int) * (4618181576881344364230321 : Int) = (2502778237731904763569 : Int) * 2148995480889 * 2148995480889 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogY) = N3.frac (2502778237731904763569) (4618181576881344364230321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E2LogY ^ 2) = (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogY) := pow_two q11EdgeS005G006082E2LogY
  have hBridge8 : (q11EdgeS005G006082E2LogY ^ 2) = N3.frac (2502778237731904763569) (4618181576881344364230321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082E2LogH0 = N3.frac (269632953725322793848435941250868735582875375658439717750165063440845613897517559573303522339135374973845186661437025107663044) (269584238372024785262610619236792042438924092546427403218816731162718881012791465396188704168128722482661323046874819911468795) := by simp only [q11EdgeS005G006082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082E2LogH1 = N3.frac (19464510504197107522939241984843352624379664417014281956098804718333534966373758493557809744986669721) (58374542855041850113430475599444303465719537049331082996198675602109751364146071496649124464367852395) := by simp only [q11EdgeS005G006082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (58374542855041850113430475599444303465719537049331082996198675602109751364146071496649124464367852395 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (269584238372024785262610619236792042438924092546427403218816731162718881012791465396188704168128722482661323046874819911468795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2502778237731904763569 : Int) * (19464510504197107522939241984843352624379664417014281956098804718333534966373758493557809744986669721 : Int) * (269584238372024785262610619236792042438924092546427403218816731162718881012791465396188704168128722482661323046874819911468795 : Int) = (48715353298008585825322014076693143951283112012314531348332278126732884726094177114818171006652491183863614562205196194249 : Int) * 4618181576881344364230321 * 58374542855041850113430475599444303465719537049331082996198675602109751364146071496649124464367852395 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082E2LogY ^ 2) * q11EdgeS005G006082E2LogH1) = N3.frac (48715353298008585825322014076693143951283112012314531348332278126732884726094177114818171006652491183863614562205196194249) (269584238372024785262610619236792042438924092546427403218816731162718881012791465396188704168128722482661323046874819911468795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (269584238372024785262610619236792042438924092546427403218816731162718881012791465396188704168128722482661323046874819911468795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (269584238372024785262610619236792042438924092546427403218816731162718881012791465396188704168128722482661323046874819911468795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 269584238372024785262610619236792042438924092546427403218816731162718881012791465396188704168128722482661323046874819911468795 + (48715353298008585825322014076693143951283112012314531348332278126732884726094177114818171006652491183863614562205196194249 : Int) * 1) * (269584238372024785262610619236792042438924092546427403218816731162718881012791465396188704168128722482661323046874819911468795 : Int) = (269632953725322793848435941250868735582875375658439717750165063440845613897517559573303522339135374973845186661437025107663044 : Int) * 1 * 269584238372024785262610619236792042438924092546427403218816731162718881012791465396188704168128722482661323046874819911468795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082E2LogY ^ 2) * q11EdgeS005G006082E2LogH1)) = N3.frac (269632953725322793848435941250868735582875375658439717750165063440845613897517559573303522339135374973845186661437025107663044) (269584238372024785262610619236792042438924092546427403218816731162718881012791465396188704168128722482661323046874819911468795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (269584238372024785262610619236792042438924092546427403218816731162718881012791465396188704168128722482661323046874819911468795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (269584238372024785262610619236792042438924092546427403218816731162718881012791465396188704168128722482661323046874819911468795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (269632953725322793848435941250868735582875375658439717750165063440845613897517559573303522339135374973845186661437025107663044 : Int) * 269584238372024785262610619236792042438924092546427403218816731162718881012791465396188704168128722482661323046874819911468795 = (269632953725322793848435941250868735582875375658439717750165063440845613897517559573303522339135374973845186661437025107663044 : Int) * 269584238372024785262610619236792042438924092546427403218816731162718881012791465396188704168128722482661323046874819911468795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082E2LogY ^ 2) * q11EdgeS005G006082E2LogH1)) = q11EdgeS005G006082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082E2LogY ^ 2) 0 5 q11EdgeS005G006082E2LogH1 q11EdgeS005G006082E2LogH0 q11EdgeS005G006082E2LogH1_exact hBridge32
theorem q11EdgeS005G006082E2LogP0_exact : (q11EdgeS005G006082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G006082E2LogP0 := by
  have hBridge1 : q11EdgeS005G006082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G006082E2LogP1_exact : (q11EdgeS005G006082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G006082E2LogP1 := by
  have hBridge1 : q11EdgeS005G006082E2LogP1 = N3.frac (2502778237731904763569) (4618181576881344364230321) := by simp only [q11EdgeS005G006082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082E2LogY = N3.frac (-50027774663) (2148995480889) := by simp only [q11EdgeS005G006082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-50027774663 : Int) * (-50027774663 : Int) * (4618181576881344364230321 : Int) = (2502778237731904763569 : Int) * 2148995480889 * 2148995480889 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogY) = N3.frac (2502778237731904763569) (4618181576881344364230321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082E2LogY ^ 2) = (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogY) := pow_two q11EdgeS005G006082E2LogY
  have hBridge10 : (q11EdgeS005G006082E2LogY ^ 2) = N3.frac (2502778237731904763569) (4618181576881344364230321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (2502778237731904763569 : Int) * (4618181576881344364230321 : Int) = (2502778237731904763569 : Int) * 1 * 4618181576881344364230321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082E2LogP0 * (q11EdgeS005G006082E2LogY ^ 2)) = N3.frac (2502778237731904763569) (4618181576881344364230321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2502778237731904763569 : Int) * 4618181576881344364230321 = (2502778237731904763569 : Int) * 4618181576881344364230321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082E2LogP0 * (q11EdgeS005G006082E2LogY ^ 2)) = q11EdgeS005G006082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082E2LogY ^ 2) 0 q11EdgeS005G006082E2LogP0 q11EdgeS005G006082E2LogP1 q11EdgeS005G006082E2LogP0_exact hBridge19
theorem q11EdgeS005G006082E2LogP2_exact : (q11EdgeS005G006082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G006082E2LogP2 := by
  have hBridge1 : q11EdgeS005G006082E2LogP2 = N3.frac (6263898907264418797169931878640993789617761) (21327601077046260386776571613892340726574735763041) := by simp only [q11EdgeS005G006082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082E2LogP1 = N3.frac (2502778237731904763569) (4618181576881344364230321) := by simp only [q11EdgeS005G006082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082E2LogY = N3.frac (-50027774663) (2148995480889) := by simp only [q11EdgeS005G006082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-50027774663 : Int) * (-50027774663 : Int) * (4618181576881344364230321 : Int) = (2502778237731904763569 : Int) * 2148995480889 * 2148995480889 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogY) = N3.frac (2502778237731904763569) (4618181576881344364230321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082E2LogY ^ 2) = (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogY) := pow_two q11EdgeS005G006082E2LogY
  have hBridge10 : (q11EdgeS005G006082E2LogY ^ 2) = N3.frac (2502778237731904763569) (4618181576881344364230321) := hBridge9.trans hBridge8
  have hInt11 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (21327601077046260386776571613892340726574735763041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2502778237731904763569 : Int) * (2502778237731904763569 : Int) * (21327601077046260386776571613892340726574735763041 : Int) = (6263898907264418797169931878640993789617761 : Int) * 4618181576881344364230321 * 4618181576881344364230321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082E2LogP1 * (q11EdgeS005G006082E2LogY ^ 2)) = N3.frac (6263898907264418797169931878640993789617761) (21327601077046260386776571613892340726574735763041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21327601077046260386776571613892340726574735763041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (21327601077046260386776571613892340726574735763041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6263898907264418797169931878640993789617761 : Int) * 21327601077046260386776571613892340726574735763041 = (6263898907264418797169931878640993789617761 : Int) * 21327601077046260386776571613892340726574735763041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082E2LogP1 * (q11EdgeS005G006082E2LogY ^ 2)) = q11EdgeS005G006082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082E2LogY ^ 2) 1 q11EdgeS005G006082E2LogP1 q11EdgeS005G006082E2LogP2 q11EdgeS005G006082E2LogP1_exact hBridge19
theorem q11EdgeS005G006082E2LogP3_exact : (q11EdgeS005G006082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G006082E2LogP3 := by
  have hBridge1 : q11EdgeS005G006082E2LogP3 = N3.frac (15677149868454046018752104592944062750660061340088741691588149009) (98494734373089757229717442822550556848671063640761854130646844566603366161) := by simp only [q11EdgeS005G006082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082E2LogP2 = N3.frac (6263898907264418797169931878640993789617761) (21327601077046260386776571613892340726574735763041) := by simp only [q11EdgeS005G006082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082E2LogY = N3.frac (-50027774663) (2148995480889) := by simp only [q11EdgeS005G006082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-50027774663 : Int) * (-50027774663 : Int) * (4618181576881344364230321 : Int) = (2502778237731904763569 : Int) * 2148995480889 * 2148995480889 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogY) = N3.frac (2502778237731904763569) (4618181576881344364230321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082E2LogY ^ 2) = (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogY) := pow_two q11EdgeS005G006082E2LogY
  have hBridge10 : (q11EdgeS005G006082E2LogY ^ 2) = N3.frac (2502778237731904763569) (4618181576881344364230321) := hBridge9.trans hBridge8
  have hInt11 : (21327601077046260386776571613892340726574735763041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (98494734373089757229717442822550556848671063640761854130646844566603366161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6263898907264418797169931878640993789617761 : Int) * (2502778237731904763569 : Int) * (98494734373089757229717442822550556848671063640761854130646844566603366161 : Int) = (15677149868454046018752104592944062750660061340088741691588149009 : Int) * 21327601077046260386776571613892340726574735763041 * 4618181576881344364230321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082E2LogP2 * (q11EdgeS005G006082E2LogY ^ 2)) = N3.frac (15677149868454046018752104592944062750660061340088741691588149009) (98494734373089757229717442822550556848671063640761854130646844566603366161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98494734373089757229717442822550556848671063640761854130646844566603366161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (98494734373089757229717442822550556848671063640761854130646844566603366161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15677149868454046018752104592944062750660061340088741691588149009 : Int) * 98494734373089757229717442822550556848671063640761854130646844566603366161 = (15677149868454046018752104592944062750660061340088741691588149009 : Int) * 98494734373089757229717442822550556848671063640761854130646844566603366161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082E2LogP2 * (q11EdgeS005G006082E2LogY ^ 2)) = q11EdgeS005G006082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082E2LogY ^ 2) 2 q11EdgeS005G006082E2LogP2 q11EdgeS005G006082E2LogP3 q11EdgeS005G006082E2LogP2_exact hBridge19
theorem q11EdgeS005G006082E2LogP4_exact : (q11EdgeS005G006082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G006082E2LogP4 := by
  have hBridge1 : q11EdgeS005G006082E2LogP4 = N3.frac (39236429520428379878235899276064348863234242140223310348230073096098854449554486653121) (454866567701624806078679030645020546486126262722060386983366303393062997642696661012850320501567681) := by simp only [q11EdgeS005G006082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082E2LogP3 = N3.frac (15677149868454046018752104592944062750660061340088741691588149009) (98494734373089757229717442822550556848671063640761854130646844566603366161) := by simp only [q11EdgeS005G006082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082E2LogY = N3.frac (-50027774663) (2148995480889) := by simp only [q11EdgeS005G006082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-50027774663 : Int) * (-50027774663 : Int) * (4618181576881344364230321 : Int) = (2502778237731904763569 : Int) * 2148995480889 * 2148995480889 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogY) = N3.frac (2502778237731904763569) (4618181576881344364230321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082E2LogY ^ 2) = (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogY) := pow_two q11EdgeS005G006082E2LogY
  have hBridge10 : (q11EdgeS005G006082E2LogY ^ 2) = N3.frac (2502778237731904763569) (4618181576881344364230321) := hBridge9.trans hBridge8
  have hInt11 : (98494734373089757229717442822550556848671063640761854130646844566603366161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (454866567701624806078679030645020546486126262722060386983366303393062997642696661012850320501567681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15677149868454046018752104592944062750660061340088741691588149009 : Int) * (2502778237731904763569 : Int) * (454866567701624806078679030645020546486126262722060386983366303393062997642696661012850320501567681 : Int) = (39236429520428379878235899276064348863234242140223310348230073096098854449554486653121 : Int) * 98494734373089757229717442822550556848671063640761854130646844566603366161 * 4618181576881344364230321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082E2LogP3 * (q11EdgeS005G006082E2LogY ^ 2)) = N3.frac (39236429520428379878235899276064348863234242140223310348230073096098854449554486653121) (454866567701624806078679030645020546486126262722060386983366303393062997642696661012850320501567681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (454866567701624806078679030645020546486126262722060386983366303393062997642696661012850320501567681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (454866567701624806078679030645020546486126262722060386983366303393062997642696661012850320501567681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (39236429520428379878235899276064348863234242140223310348230073096098854449554486653121 : Int) * 454866567701624806078679030645020546486126262722060386983366303393062997642696661012850320501567681 = (39236429520428379878235899276064348863234242140223310348230073096098854449554486653121 : Int) * 454866567701624806078679030645020546486126262722060386983366303393062997642696661012850320501567681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082E2LogP3 * (q11EdgeS005G006082E2LogY ^ 2)) = q11EdgeS005G006082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082E2LogY ^ 2) 3 q11EdgeS005G006082E2LogP3 q11EdgeS005G006082E2LogP4 q11EdgeS005G006082E2LogP3_exact hBridge19
theorem q11EdgeS005G006082E2LogP5_exact : (q11EdgeS005G006082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G006082E2LogP5 := by
  have hBridge1 : q11EdgeS005G006082E2LogP5 = N3.frac (98200081930029825747858384090635870214934326177314595369952156919119265223991403423291127118912691620948849) (2100656402898894430617745084962015915108499422439694051055714788280926345554219210879392500011392642722036283482141453855601) := by simp only [q11EdgeS005G006082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082E2LogP4 = N3.frac (39236429520428379878235899276064348863234242140223310348230073096098854449554486653121) (454866567701624806078679030645020546486126262722060386983366303393062997642696661012850320501567681) := by simp only [q11EdgeS005G006082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082E2LogY = N3.frac (-50027774663) (2148995480889) := by simp only [q11EdgeS005G006082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-50027774663 : Int) * (-50027774663 : Int) * (4618181576881344364230321 : Int) = (2502778237731904763569 : Int) * 2148995480889 * 2148995480889 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogY) = N3.frac (2502778237731904763569) (4618181576881344364230321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082E2LogY ^ 2) = (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogY) := pow_two q11EdgeS005G006082E2LogY
  have hBridge10 : (q11EdgeS005G006082E2LogY ^ 2) = N3.frac (2502778237731904763569) (4618181576881344364230321) := hBridge9.trans hBridge8
  have hInt11 : (454866567701624806078679030645020546486126262722060386983366303393062997642696661012850320501567681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2100656402898894430617745084962015915108499422439694051055714788280926345554219210879392500011392642722036283482141453855601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (39236429520428379878235899276064348863234242140223310348230073096098854449554486653121 : Int) * (2502778237731904763569 : Int) * (2100656402898894430617745084962015915108499422439694051055714788280926345554219210879392500011392642722036283482141453855601 : Int) = (98200081930029825747858384090635870214934326177314595369952156919119265223991403423291127118912691620948849 : Int) * 454866567701624806078679030645020546486126262722060386983366303393062997642696661012850320501567681 * 4618181576881344364230321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082E2LogP4 * (q11EdgeS005G006082E2LogY ^ 2)) = N3.frac (98200081930029825747858384090635870214934326177314595369952156919119265223991403423291127118912691620948849) (2100656402898894430617745084962015915108499422439694051055714788280926345554219210879392500011392642722036283482141453855601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2100656402898894430617745084962015915108499422439694051055714788280926345554219210879392500011392642722036283482141453855601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2100656402898894430617745084962015915108499422439694051055714788280926345554219210879392500011392642722036283482141453855601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (98200081930029825747858384090635870214934326177314595369952156919119265223991403423291127118912691620948849 : Int) * 2100656402898894430617745084962015915108499422439694051055714788280926345554219210879392500011392642722036283482141453855601 = (98200081930029825747858384090635870214934326177314595369952156919119265223991403423291127118912691620948849 : Int) * 2100656402898894430617745084962015915108499422439694051055714788280926345554219210879392500011392642722036283482141453855601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082E2LogP4 * (q11EdgeS005G006082E2LogY ^ 2)) = q11EdgeS005G006082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082E2LogY ^ 2) 4 q11EdgeS005G006082E2LogP4 q11EdgeS005G006082E2LogP5 q11EdgeS005G006082E2LogP4_exact hBridge19
theorem q11EdgeS005G006082E2LogP6_exact : (q11EdgeS005G006082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G006082E2LogP6 := by
  have hBridge1 : q11EdgeS005G006082E2LogP6 = N3.frac (245773027997968712390097121875135050681445381597374449608046988563958401706766188032378763817427585313826350276583187694787682081) (9701212699225508932127159801664151492147135620290350919710489562007730013427555637853447996388666679218721855029995049136664486461466312976239877921) := by simp only [q11EdgeS005G006082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082E2LogP5 = N3.frac (98200081930029825747858384090635870214934326177314595369952156919119265223991403423291127118912691620948849) (2100656402898894430617745084962015915108499422439694051055714788280926345554219210879392500011392642722036283482141453855601) := by simp only [q11EdgeS005G006082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082E2LogY = N3.frac (-50027774663) (2148995480889) := by simp only [q11EdgeS005G006082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-50027774663 : Int) * (-50027774663 : Int) * (4618181576881344364230321 : Int) = (2502778237731904763569 : Int) * 2148995480889 * 2148995480889 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogY) = N3.frac (2502778237731904763569) (4618181576881344364230321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082E2LogY ^ 2) = (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogY) := pow_two q11EdgeS005G006082E2LogY
  have hBridge10 : (q11EdgeS005G006082E2LogY ^ 2) = N3.frac (2502778237731904763569) (4618181576881344364230321) := hBridge9.trans hBridge8
  have hInt11 : (2100656402898894430617745084962015915108499422439694051055714788280926345554219210879392500011392642722036283482141453855601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9701212699225508932127159801664151492147135620290350919710489562007730013427555637853447996388666679218721855029995049136664486461466312976239877921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (98200081930029825747858384090635870214934326177314595369952156919119265223991403423291127118912691620948849 : Int) * (2502778237731904763569 : Int) * (9701212699225508932127159801664151492147135620290350919710489562007730013427555637853447996388666679218721855029995049136664486461466312976239877921 : Int) = (245773027997968712390097121875135050681445381597374449608046988563958401706766188032378763817427585313826350276583187694787682081 : Int) * 2100656402898894430617745084962015915108499422439694051055714788280926345554219210879392500011392642722036283482141453855601 * 4618181576881344364230321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082E2LogP5 * (q11EdgeS005G006082E2LogY ^ 2)) = N3.frac (245773027997968712390097121875135050681445381597374449608046988563958401706766188032378763817427585313826350276583187694787682081) (9701212699225508932127159801664151492147135620290350919710489562007730013427555637853447996388666679218721855029995049136664486461466312976239877921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9701212699225508932127159801664151492147135620290350919710489562007730013427555637853447996388666679218721855029995049136664486461466312976239877921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9701212699225508932127159801664151492147135620290350919710489562007730013427555637853447996388666679218721855029995049136664486461466312976239877921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (245773027997968712390097121875135050681445381597374449608046988563958401706766188032378763817427585313826350276583187694787682081 : Int) * 9701212699225508932127159801664151492147135620290350919710489562007730013427555637853447996388666679218721855029995049136664486461466312976239877921 = (245773027997968712390097121875135050681445381597374449608046988563958401706766188032378763817427585313826350276583187694787682081 : Int) * 9701212699225508932127159801664151492147135620290350919710489562007730013427555637853447996388666679218721855029995049136664486461466312976239877921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082E2LogP5 * (q11EdgeS005G006082E2LogY ^ 2)) = q11EdgeS005G006082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082E2LogY ^ 2) 5 q11EdgeS005G006082E2LogP5 q11EdgeS005G006082E2LogP6 q11EdgeS005G006082E2LogP5_exact hBridge19
def q11EdgeS005G006082E2LogPositive : QI := ⟨((355460866169 : Rat) / 549755813888), ((177730433085 : Rat) / 274877906944)⟩
theorem q11EdgeS005G006082E2LogPositive_exact : logPos q11EdgeS005G006082E2LogArgument q11EdgeS005G006082E2LogK = q11EdgeS005G006082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G006082E2LogArgument q11EdgeS005G006082E2LogK q11EdgeS005G006082E2LogDown q11EdgeS005G006082E2LogUp q11EdgeS005G006082E2LogY q11EdgeS005G006082E2LogH0 q11EdgeS005G006082E2LogP6 q11EdgeS005G006082E2LogPositive
    q11EdgeS005G006082E2LogDown_exact q11EdgeS005G006082E2LogUp_exact q11EdgeS005G006082E2LogY_exact q11EdgeS005G006082E2LogH0_exact q11EdgeS005G006082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082E2LogDown = N3.frac (1049483853113) (1099511627776) := by simp only [q11EdgeS005G006082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082E2LogUp = N3.frac (524741926557) (549755813888) := by simp only [q11EdgeS005G006082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082E2LogY = N3.frac (-50027774663) (2148995480889) := by simp only [q11EdgeS005G006082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G006082E2LogH0 = N3.frac (269632953725322793848435941250868735582875375658439717750165063440845613897517559573303522339135374973845186661437025107663044) (269584238372024785262610619236792042438924092546427403218816731162718881012791465396188704168128722482661323046874819911468795) := by simp only [q11EdgeS005G006082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082E2LogP6 = N3.frac (245773027997968712390097121875135050681445381597374449608046988563958401706766188032378763817427585313826350276583187694787682081) (9701212699225508932127159801664151492147135620290350919710489562007730013427555637853447996388666679218721855029995049136664486461466312976239877921) := by simp only [q11EdgeS005G006082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1049483853113 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G006082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2148995480889 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-50027774663 : Int) * 1 < (0 : Int) * 2148995480889 := by decide +kernel
  have hBridge16 : q11EdgeS005G006082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G006082E2LogY) = N3.frac (50027774663) (2148995480889) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-50027774663) (2148995480889))
  have hInt18 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (269584238372024785262610619236792042438924092546427403218816731162718881012791465396188704168128722482661323046874819911468795 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (579335309980384209890050867838327989402724176673577697939148567678586093810803766539357547221577542678879995885639732304232155517342358755 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-50027774663 : Int) * (269632953725322793848435941250868735582875375658439717750165063440845613897517559573303522339135374973845186661437025107663044 : Int) * (579335309980384209890050867838327989402724176673577697939148567678586093810803766539357547221577542678879995885639732304232155517342358755 : Int) = (-13489136650689555127587155843888767456731819255051897453774579124873723802236909645418907046086451205443536516945544763851240079764654172 : Int) * 2148995480889 * 269584238372024785262610619236792042438924092546427403218816731162718881012791465396188704168128722482661323046874819911468795 := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogH0) = N3.frac (-13489136650689555127587155843888767456731819255051897453774579124873723802236909645418907046086451205443536516945544763851240079764654172) (579335309980384209890050867838327989402724176673577697939148567678586093810803766539357547221577542678879995885639732304232155517342358755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (579335309980384209890050867838327989402724176673577697939148567678586093810803766539357547221577542678879995885639732304232155517342358755 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (579335309980384209890050867838327989402724176673577697939148567678586093810803766539357547221577542678879995885639732304232155517342358755 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-13489136650689555127587155843888767456731819255051897453774579124873723802236909645418907046086451205443536516945544763851240079764654172 : Int) * (579335309980384209890050867838327989402724176673577697939148567678586093810803766539357547221577542678879995885639732304232155517342358755 : Int) = (-26978273301379110255174311687777534913463638510103794907549158249747447604473819290837814092172902410887073033891089527702480159529308344 : Int) * 1 * 579335309980384209890050867838327989402724176673577697939148567678586093810803766539357547221577542678879995885639732304232155517342358755 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogH0)) = N3.frac (-26978273301379110255174311687777534913463638510103794907549158249747447604473819290837814092172902410887073033891089527702480159529308344) (579335309980384209890050867838327989402724176673577697939148567678586093810803766539357547221577542678879995885639732304232155517342358755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (9701212699225508932127159801664151492147135620290350919710489562007730013427555637853447996388666679218721855029995049136664486461466312976239877921 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20847862249778596285452370639675003098338880619469763980509806944964416744541028355132673608706016285657167875662118354138735482364707029222448397283858048551769 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (50027774663 : Int) * (245773027997968712390097121875135050681445381597374449608046988563958401706766188032378763817427585313826350276583187694787682081 : Int) * (20847862249778596285452370639675003098338880619469763980509806944964416744541028355132673608706016285657167875662118354138735482364707029222448397283858048551769 : Int) = (12295477662925568765176034965854104338184434145695495957425023415393448883891733457311332144124764910400312789948611439569072578776350913703 : Int) * 2148995480889 * 9701212699225508932127159801664151492147135620290350919710489562007730013427555637853447996388666679218721855029995049136664486461466312976239877921 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G006082E2LogY) * q11EdgeS005G006082E2LogP6) = N3.frac (12295477662925568765176034965854104338184434145695495957425023415393448883891733457311332144124764910400312789948611439569072578776350913703) (20847862249778596285452370639675003098338880619469763980509806944964416744541028355132673608706016285657167875662118354138735482364707029222448397283858048551769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2148995480889 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-50027774663 : Int) * (-50027774663 : Int) * (4618181576881344364230321 : Int) = (2502778237731904763569 : Int) * 2148995480889 * 2148995480889 := by decide +kernel
  have hBridge37 : (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogY) = N3.frac (2502778237731904763569) (4618181576881344364230321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G006082E2LogY ^ 2) = (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogY) := pow_two q11EdgeS005G006082E2LogY
  have hBridge39 : (q11EdgeS005G006082E2LogY ^ 2) = N3.frac (2502778237731904763569) (4618181576881344364230321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4618181576881344364230321 - (2502778237731904763569 : Int) * 1) * (4618181576881344364230321 : Int) = (4615678798643612459466752 : Int) * 1 * 4618181576881344364230321 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G006082E2LogY ^ 2)) = N3.frac (4615678798643612459466752) (4618181576881344364230321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20847862249778596285452370639675003098338880619469763980509806944964416744541028355132673608706016285657167875662118354138735482364707029222448397283858048551769 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4618181576881344364230321 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (20836563955185074939188815113134617988638186857824887752265260535701597076612484350359579007733693891504775636720818502192408669822949792191807347053477733859328 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4615678798643612459466752 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (12295477662925568765176034965854104338184434145695495957425023415393448883891733457311332144124764910400312789948611439569072578776350913703 : Int) * 4618181576881344364230321 * (20836563955185074939188815113134617988638186857824887752265260535701597076612484350359579007733693891504775636720818502192408669822949792191807347053477733859328 : Int) = (12295477662925568765176034965854104338184434145695495957425023415393448883891733457311332144124764910400312789948611439569072578776350913703 : Int) * 20847862249778596285452370639675003098338880619469763980509806944964416744541028355132673608706016285657167875662118354138735482364707029222448397283858048551769 * (4615678798643612459466752 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G006082E2LogY) * q11EdgeS005G006082E2LogP6) / ((1 : Rat) - (q11EdgeS005G006082E2LogY ^ 2))) = N3.frac (12295477662925568765176034965854104338184434145695495957425023415393448883891733457311332144124764910400312789948611439569072578776350913703) (20836563955185074939188815113134617988638186857824887752265260535701597076612484350359579007733693891504775636720818502192408669822949792191807347053477733859328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (20836563955185074939188815113134617988638186857824887752265260535701597076612484350359579007733693891504775636720818502192408669822949792191807347053477733859328 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (10418281977592537469594407556567308994319093428912443876132630267850798538306242175179789503866846945752387818360409251096204334911474896095903673526738866929664 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (12295477662925568765176034965854104338184434145695495957425023415393448883891733457311332144124764910400312789948611439569072578776350913703 : Int) * (10418281977592537469594407556567308994319093428912443876132630267850798538306242175179789503866846945752387818360409251096204334911474896095903673526738866929664 : Int) = (12295477662925568765176034965854104338184434145695495957425023415393448883891733457311332144124764910400312789948611439569072578776350913703 : Int) * 1 * 20836563955185074939188815113134617988638186857824887752265260535701597076612484350359579007733693891504775636720818502192408669822949792191807347053477733859328 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G006082E2LogY) * q11EdgeS005G006082E2LogP6) / ((1 : Rat) - (q11EdgeS005G006082E2LogY ^ 2)))) = N3.frac (12295477662925568765176034965854104338184434145695495957425023415393448883891733457311332144124764910400312789948611439569072578776350913703) (10418281977592537469594407556567308994319093428912443876132630267850798538306242175179789503866846945752387818360409251096204334911474896095903673526738866929664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G006082E2LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G006082E2LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G006082E2LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G006082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((524741926557 : Int) * 1099511627776 - (1049483853113 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G006082E2LogUp - q11EdgeS005G006082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1049483853113 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1049483853113 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1049483853113 : Int) = (1 : Int) * 1099511627776 * (1049483853113 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G006082E2LogUp - q11EdgeS005G006082E2LogDown) / q11EdgeS005G006082E2LogDown) = N3.frac (1) (1049483853113) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (579335309980384209890050867838327989402724176673577697939148567678586093810803766539357547221577542678879995885639732304232155517342358755 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (10418281977592537469594407556567308994319093428912443876132630267850798538306242175179789503866846945752387818360409251096204334911474896095903673526738866929664 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (4011038561373126925793846909278413962812850970131290892311062653122557437247903237444218958988736074114669310068757561672038668940917834996922914307794463767920640 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-26978273301379110255174311687777534913463638510103794907549158249747447604473819290837814092172902410887073033891089527702480159529308344 : Int) * 10418281977592537469594407556567308994319093428912443876132630267850798538306242175179789503866846945752387818360409251096204334911474896095903673526738866929664 - (12295477662925568765176034965854104338184434145695495957425023415393448883891733457311332144124764910400312789948611439569072578776350913703 : Int) * 579335309980384209890050867838327989402724176673577697939148567678586093810803766539357547221577542678879995885639732304232155517342358755) * (4011038561373126925793846909278413962812850970131290892311062653122557437247903237444218958988736074114669310068757561672038668940917834996922914307794463767920640 : Int) = (-186784566151782864299602649671299127469000184713646759418129506941572926915269893874744481411932131192674762603182906540820773783405558221403366378736417538043687 : Int) * 579335309980384209890050867838327989402724176673577697939148567678586093810803766539357547221577542678879995885639732304232155517342358755 * 10418281977592537469594407556567308994319093428912443876132630267850798538306242175179789503866846945752387818360409251096204334911474896095903673526738866929664 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082E2LogY) * q11EdgeS005G006082E2LogP6) / ((1 : Rat) - (q11EdgeS005G006082E2LogY ^ 2))))) = N3.frac (-186784566151782864299602649671299127469000184713646759418129506941572926915269893874744481411932131192674762603182906540820773783405558221403366378736417538043687) (4011038561373126925793846909278413962812850970131290892311062653122557437247903237444218958988736074114669310068757561672038668940917834996922914307794463767920640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G006082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4011038561373126925793846909278413962812850970131290892311062653122557437247903237444218958988736074114669310068757561672038668940917834996922914307794463767920640 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (382522445809662525729546252181855579644475075734261597853761925995116943096914600128576179407952887927500658995509868781284205335704596996013919287471243264000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-186784566151782864299602649671299127469000184713646759418129506941572926915269893874744481411932131192674762603182906540820773783405558221403366378736417538043687 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4011038561373126925793846909278413962812850970131290892311062653122557437247903237444218958988736074114669310068757561672038668940917834996922914307794463767920640) * (382522445809662525729546252181855579644475075734261597853761925995116943096914600128576179407952887927500658995509868781284205335704596996013919287471243264000000000000000000000 : Int) = (247331190469858095209890908975524802369879051933229133651832729118575855123131233357879451421625627099325630258694682560054138265529001052449238315622207597472956320682823032713 : Int) * 4011038561373126925793846909278413962812850970131290892311062653122557437247903237444218958988736074114669310068757561672038668940917834996922914307794463767920640 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082E2LogY) * q11EdgeS005G006082E2LogP6) / ((1 : Rat) - (q11EdgeS005G006082E2LogY ^ 2))))) + ((q11EdgeS005G006082E2LogK : Rat) * L2.lo)) = N3.frac (247331190469858095209890908975524802369879051933229133651832729118575855123131233357879451421625627099325630258694682560054138265529001052449238315622207597472956320682823032713) (382522445809662525729546252181855579644475075734261597853761925995116943096914600128576179407952887927500658995509868781284205335704596996013919287471243264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (579335309980384209890050867838327989402724176673577697939148567678586093810803766539357547221577542678879995885639732304232155517342358755 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (10418281977592537469594407556567308994319093428912443876132630267850798538306242175179789503866846945752387818360409251096204334911474896095903673526738866929664 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (4011038561373126925793846909278413962812850970131290892311062653122557437247903237444218958988736074114669310068757561672038668940917834996922914307794463767920640 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-26978273301379110255174311687777534913463638510103794907549158249747447604473819290837814092172902410887073033891089527702480159529308344 : Int) * 10418281977592537469594407556567308994319093428912443876132630267850798538306242175179789503866846945752387818360409251096204334911474896095903673526738866929664 + (12295477662925568765176034965854104338184434145695495957425023415393448883891733457311332144124764910400312789948611439569072578776350913703 : Int) * 579335309980384209890050867838327989402724176673577697939148567678586093810803766539357547221577542678879995885639732304232155517342358755) * (4011038561373126925793846909278413962812850970131290892311062653122557437247903237444218958988736074114669310068757561672038668940917834996922914307794463767920640 : Int) = (-186784566151782864290135131870846439519814637789939099077727492649387395028052625844891525771335496430545036852206837559812532935145127412935180493078627334492377 : Int) * 579335309980384209890050867838327989402724176673577697939148567678586093810803766539357547221577542678879995885639732304232155517342358755 * 10418281977592537469594407556567308994319093428912443876132630267850798538306242175179789503866846945752387818360409251096204334911474896095903673526738866929664 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082E2LogY) * q11EdgeS005G006082E2LogP6) / ((1 : Rat) - (q11EdgeS005G006082E2LogY ^ 2))))) = N3.frac (-186784566151782864290135131870846439519814637789939099077727492649387395028052625844891525771335496430545036852206837559812532935145127412935180493078627334492377) (4011038561373126925793846909278413962812850970131290892311062653122557437247903237444218958988736074114669310068757561672038668940917834996922914307794463767920640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4011038561373126925793846909278413962812850970131290892311062653122557437247903237444218958988736074114669310068757561672038668940917834996922914307794463767920640 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1049483853113 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (4011038561373126925793846909278413962812850970131290892311062653122557437247903237444218958988736074114669310068757561672038668940917834996922914307794463767920640 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-186784566151782864290135131870846439519814637789939099077727492649387395028052625844891525771335496430545036852206837559812532935145127412935180493078627334492377 : Int) * 1049483853113 + (1 : Int) * 4011038561373126925793846909278413962812850970131290892311062653122557437247903237444218958988736074114669310068757561672038668940917834996922914307794463767920640) * (4011038561373126925793846909278413962812850970131290892311062653122557437247903237444218958988736074114669310068757561672038668940917834996922914307794463767920640 : Int) = (-186784566147960948831907257183369854713708469065756875852708803707363290534589939259387080041399891035855831791598068824215829386291564281535134835445514845819097 : Int) * 4011038561373126925793846909278413962812850970131290892311062653122557437247903237444218958988736074114669310068757561672038668940917834996922914307794463767920640 * 1049483853113 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082E2LogY) * q11EdgeS005G006082E2LogP6) / ((1 : Rat) - (q11EdgeS005G006082E2LogY ^ 2))))) + ((q11EdgeS005G006082E2LogUp - q11EdgeS005G006082E2LogDown) / q11EdgeS005G006082E2LogDown)) = N3.frac (-186784566147960948831907257183369854713708469065756875852708803707363290534589939259387080041399891035855831791598068824215829386291564281535134835445514845819097) (4011038561373126925793846909278413962812850970131290892311062653122557437247903237444218958988736074114669310068757561672038668940917834996922914307794463767920640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G006082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4011038561373126925793846909278413962812850970131290892311062653122557437247903237444218958988736074114669310068757561672038668940917834996922914307794463767920640 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (382522445809662525729546252181855579644475075734261597853761925995116943096914600128576179407952887927500658995509868781284205335704596996013919287471243264000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-186784566147960948831907257183369854713708469065756875852708803707363290534589939259387080041399891035855831791598068824215829386291564281535134835445514845819097 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4011038561373126925793846909278413962812850970131290892311062653122557437247903237444218958988736074114669310068757561672038668940917834996922914307794463767920640) * (382522445809662525729546252181855579644475075734261597853761925995116943096914600128576179407952887927500658995509868781284205335704596996013919287471243264000000000000000000000 : Int) = (247331190470222581472375119089937338960558751121191503334929953755067719067470128895110892805729415798882281352232354010737695175775158841826476609482816702318147600504962244727 : Int) * 4011038561373126925793846909278413962812850970131290892311062653122557437247903237444218958988736074114669310068757561672038668940917834996922914307794463767920640 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082E2LogY) * q11EdgeS005G006082E2LogP6) / ((1 : Rat) - (q11EdgeS005G006082E2LogY ^ 2))))) + ((q11EdgeS005G006082E2LogUp - q11EdgeS005G006082E2LogDown) / q11EdgeS005G006082E2LogDown)) + ((q11EdgeS005G006082E2LogK : Rat) * L2.hi)) = N3.frac (247331190470222581472375119089937338960558751121191503334929953755067719067470128895110892805729415798882281352232354010737695175775158841826476609482816702318147600504962244727) (382522445809662525729546252181855579644475075734261597853761925995116943096914600128576179407952887927500658995509868781284205335704596996013919287471243264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (382522445809662525729546252181855579644475075734261597853761925995116943096914600128576179407952887927500658995509868781284205335704596996013919287471243264000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (710921732338 : Int) * 382522445809662525729546252181855579644475075734261597853761925995116943096914600128576179407952887927500658995509868781284205335704596996013919287471243264000000000000000000000 ≤ (247331190469858095209890908975524802369879051933229133651832729118575855123131233357879451421625627099325630258694682560054138265529001052449238315622207597472956320682823032713 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (247331190469858095209890908975524802369879051933229133651832729118575855123131233357879451421625627099325630258694682560054138265529001052449238315622207597472956320682823032713 : Int) * 1099511627776 < ((710921732338 : Int)+1) * 382522445809662525729546252181855579644475075734261597853761925995116943096914600128576179407952887927500658995509868781284205335704596996013919287471243264000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082E2LogY) * q11EdgeS005G006082E2LogP6) / ((1 : Rat) - (q11EdgeS005G006082E2LogY ^ 2))))) + ((q11EdgeS005G006082E2LogK : Rat) * L2.lo))) = N3.frac (710921732338) 1099511627776 := root129_rdn_cert (710921732338 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (382522445809662525729546252181855579644475075734261597853761925995116943096914600128576179407952887927500658995509868781284205335704596996013919287471243264000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((710921732340 : Int)-1) * 382522445809662525729546252181855579644475075734261597853761925995116943096914600128576179407952887927500658995509868781284205335704596996013919287471243264000000000000000000000 < (247331190470222581472375119089937338960558751121191503334929953755067719067470128895110892805729415798882281352232354010737695175775158841826476609482816702318147600504962244727 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (247331190470222581472375119089937338960558751121191503334929953755067719067470128895110892805729415798882281352232354010737695175775158841826476609482816702318147600504962244727 : Int) * 1099511627776 ≤ (710921732340 : Int) * 382522445809662525729546252181855579644475075734261597853761925995116943096914600128576179407952887927500658995509868781284205335704596996013919287471243264000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082E2LogY) * q11EdgeS005G006082E2LogP6) / ((1 : Rat) - (q11EdgeS005G006082E2LogY ^ 2))))) + ((q11EdgeS005G006082E2LogUp - q11EdgeS005G006082E2LogDown) / q11EdgeS005G006082E2LogDown)) + ((q11EdgeS005G006082E2LogK : Rat) * L2.hi))) = N3.frac (710921732340) 1099511627776 := root129_rup_cert (710921732340 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G006082E2LogPositive.lo = N3.frac (355460866169) (549755813888) := by simp only [q11EdgeS005G006082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G006082E2LogPositive.hi = N3.frac (177730433085) (274877906944) := by simp only [q11EdgeS005G006082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (710921732338 : Int) * 549755813888 = (355460866169 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082E2LogY) * q11EdgeS005G006082E2LogP6) / ((1 : Rat) - (q11EdgeS005G006082E2LogY ^ 2))))) + ((q11EdgeS005G006082E2LogK : Rat) * L2.lo))) = q11EdgeS005G006082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (710921732340 : Int) * 274877906944 = (177730433085 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G006082E2LogY * q11EdgeS005G006082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082E2LogY) * q11EdgeS005G006082E2LogP6) / ((1 : Rat) - (q11EdgeS005G006082E2LogY ^ 2))))) + ((q11EdgeS005G006082E2LogUp - q11EdgeS005G006082E2LogDown) / q11EdgeS005G006082E2LogDown)) + ((q11EdgeS005G006082E2LogK : Rat) * L2.hi))) = q11EdgeS005G006082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G006082E2LogValue : QI := ⟨((355460866169 : Rat) / 549755813888), ((177730433085 : Rat) / 274877906944)⟩
theorem q11EdgeS005G006082E2LogValue_exact : logI q11EdgeS005G006082E2LogArgument = q11EdgeS005G006082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G006082E2LogArgument q11EdgeS005G006082E2LogK q11EdgeS005G006082E2LogPositive q11EdgeS005G006082E2LogValue q11EdgeS005G006082E2LogK_exact q11EdgeS005G006082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082E2LogArgument = N3.frac (165634039764952427784336123755545235306345441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (86764818790134910858443924638745036025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 86764818790134910858443924638745036025000000 < (165634039764952427784336123755545235306345441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G006082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082E2LogPositive.lo = N3.frac (355460866169) (549755813888) := by simp only [q11EdgeS005G006082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G006082E2LogPositive.hi = N3.frac (177730433085) (274877906944) := by simp only [q11EdgeS005G006082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G006082E2LogValue.lo = N3.frac (355460866169) (549755813888) := by simp only [q11EdgeS005G006082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G006082E2LogValue.hi = N3.frac (177730433085) (274877906944) := by simp only [q11EdgeS005G006082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (355460866169 : Int) * 549755813888 = (355460866169 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G006082E2LogPositive.lo = q11EdgeS005G006082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (177730433085 : Int) * 274877906944 = (177730433085 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G006082E2LogPositive.hi = q11EdgeS005G006082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G006082E2AtanMagnitude : Rat := ((7245604446444861902479 : Rat) / 10636505815850000000000)
def q11EdgeS005G006082E2AtanReduced : Rat := ((7245604446444861902479 : Rat) / 10636505815850000000000)
def q11EdgeS005G006082E2AtanRatio : Rat := ((-2927099661770552390084 : Rat) / 64282836602734585707437)
def q11EdgeS005G006082E2AtanDown : Rat := ((-1564560369 : Rat) / 34359738368)
def q11EdgeS005G006082E2AtanUp : Rat := ((-50065931807 : Rat) / 1099511627776)
def q11EdgeS005G006082E2AtanIndex : Nat := 3
theorem q11EdgeS005G006082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G006082E2AtanArgument = q11EdgeS005G006082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G006082E2AtanArgument = N3.frac (-7245604446444861902479) (10636505815850000000000) := by simp only [q11EdgeS005G006082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-7245604446444861902479 : Int) * 1 < (0 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G006082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G006082E2AtanArgument) = N3.frac (7245604446444861902479) (10636505815850000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-7245604446444861902479) (10636505815850000000000))
  have hBridge8 : q11EdgeS005G006082E2AtanMagnitude = N3.frac (7245604446444861902479) (10636505815850000000000) := by simp only [q11EdgeS005G006082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7245604446444861902479 : Int) * 10636505815850000000000 = (7245604446444861902479 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G006082E2AtanArgument) = q11EdgeS005G006082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G006082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G006082E2AtanMagnitude = q11EdgeS005G006082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G006082E2AtanMagnitude = N3.frac (7245604446444861902479) (10636505815850000000000) := by simp only [q11EdgeS005G006082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (7245604446444861902479 : Int) * 1 ≤ (1 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G006082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G006082E2AtanReduced = N3.frac (7245604446444861902479) (10636505815850000000000) := by simp only [q11EdgeS005G006082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7245604446444861902479 : Int) * 10636505815850000000000 = (7245604446444861902479 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082E2AtanMagnitude = q11EdgeS005G006082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G006082E2AtanIndex_exact : atIdx q11EdgeS005G006082E2AtanReduced = q11EdgeS005G006082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G006082E2AtanReduced = N3.frac (7245604446444861902479) (10636505815850000000000) := by simp only [q11EdgeS005G006082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 10636505815850000000000 ≤ (7245604446444861902479 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 10636505815850000000000 ≤ (7245604446444861902479 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 10636505815850000000000 ≤ (7245604446444861902479 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G006082E2AtanIndex]
theorem q11EdgeS005G006082E2AtanRatio_exact : (q11EdgeS005G006082E2AtanReduced - (q11EdgeS005G006082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G006082E2AtanReduced * ((q11EdgeS005G006082E2AtanIndex : Rat) / 4)) = q11EdgeS005G006082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G006082E2AtanReduced = N3.frac (7245604446444861902479) (10636505815850000000000) := by simp only [q11EdgeS005G006082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G006082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G006082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G006082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G006082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((7245604446444861902479 : Int) * 4 - (3 : Int) * 10636505815850000000000) * (10636505815850000000000 : Int) = (-731774915442638097521 : Int) * 10636505815850000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G006082E2AtanReduced - ((q11EdgeS005G006082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-731774915442638097521) (10636505815850000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (42546023263400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7245604446444861902479 : Int) * (3 : Int) * (42546023263400000000000 : Int) = (21736813339334585707437 : Int) * 10636505815850000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082E2AtanReduced * ((q11EdgeS005G006082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (21736813339334585707437) (42546023263400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (42546023263400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (42546023263400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 42546023263400000000000 + (21736813339334585707437 : Int) * 1) * (42546023263400000000000 : Int) = (64282836602734585707437 : Int) * 1 * 42546023263400000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G006082E2AtanReduced * ((q11EdgeS005G006082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (64282836602734585707437) (42546023263400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (42546023263400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (64282836602734585707437 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (64282836602734585707437 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-731774915442638097521 : Int) * 42546023263400000000000 * (64282836602734585707437 : Int) = (-2927099661770552390084 : Int) * 10636505815850000000000 * (64282836602734585707437 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G006082E2AtanReduced - ((q11EdgeS005G006082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082E2AtanReduced * ((q11EdgeS005G006082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2927099661770552390084) (64282836602734585707437) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G006082E2AtanRatio = N3.frac (-2927099661770552390084) (64282836602734585707437) := by simp only [q11EdgeS005G006082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (64282836602734585707437 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (64282836602734585707437 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-2927099661770552390084 : Int) * 64282836602734585707437 = (-2927099661770552390084 : Int) * 64282836602734585707437 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G006082E2AtanReduced - ((q11EdgeS005G006082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082E2AtanReduced * ((q11EdgeS005G006082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G006082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G006082E2AtanDown_exact : rdn q11EdgeS005G006082E2AtanRatio = q11EdgeS005G006082E2AtanDown := by
  have hBridge1 : q11EdgeS005G006082E2AtanRatio = N3.frac (-2927099661770552390084) (64282836602734585707437) := by simp only [q11EdgeS005G006082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (64282836602734585707437 : Nat) := by decide +kernel
  have hInt3 : (-50065931808 : Int) * 64282836602734585707437 ≤ (-2927099661770552390084 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2927099661770552390084 : Int) * 1099511627776 < ((-50065931808 : Int)+1) * 64282836602734585707437 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G006082E2AtanRatio) = N3.frac (-50065931808) 1099511627776 := root129_rdn_cert (-50065931808 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082E2AtanDown = N3.frac (-1564560369) (34359738368) := by simp only [q11EdgeS005G006082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-50065931808 : Int) * 34359738368 = (-1564560369 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G006082E2AtanRatio) = q11EdgeS005G006082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G006082E2AtanUp_exact : rup q11EdgeS005G006082E2AtanRatio = q11EdgeS005G006082E2AtanUp := by
  have hBridge1 : q11EdgeS005G006082E2AtanRatio = N3.frac (-2927099661770552390084) (64282836602734585707437) := by simp only [q11EdgeS005G006082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (64282836602734585707437 : Nat) := by decide +kernel
  have hInt3 : ((-50065931807 : Int)-1) * 64282836602734585707437 < (-2927099661770552390084 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2927099661770552390084 : Int) * 1099511627776 ≤ (-50065931807 : Int) * 64282836602734585707437 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G006082E2AtanRatio) = N3.frac (-50065931807) 1099511627776 := root129_rup_cert (-50065931807 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082E2AtanUp = N3.frac (-50065931807) (1099511627776) := by simp only [q11EdgeS005G006082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-50065931807 : Int) * 1099511627776 = (-50065931807 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G006082E2AtanRatio) = q11EdgeS005G006082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G006082E2AtanH0 : Rat := ((882387453988242291745872016845195195711079668262268905753038407933295118076865981531067170617600916949763773 : Rat) / (385 * 2 ^ 350))
def q11EdgeS005G006082E2AtanH1 : Rat := ((746998443558661312813440454965051964523240817068184261000265133754582397368306945828841 : Rat) / (1155 * 2 ^ 280))
def q11EdgeS005G006082E2AtanH2 : Rat := ((126516503806390047822023816366801707463155001876760126935324420093 : Rat) / (385 * 2 ^ 210))
def q11EdgeS005G006082E2AtanH3 : Rat := ((15307079480539492828063055740273916543416391 : Rat) / (77 * 2 ^ 140))
def q11EdgeS005G006082E2AtanH4 : Rat := ((12964477185557315592215 : Rat) / (99 * 2 ^ 70))
def q11EdgeS005G006082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082E2AtanP1 : Rat := ((2447849148245416161 : Rat) / (1 * 2 ^ 70))
def q11EdgeS005G006082E2AtanP2 : Rat := ((5991965452565809385278790748079977921 : Rat) / (1 * 2 ^ 140))
def q11EdgeS005G006082E2AtanP3 : Rat := ((14667427529379176075898420214350747329894767610336581281 : Rat) / (1 * 2 ^ 210))
def q11EdgeS005G006082E2AtanP4 : Rat := ((35903649984742184882335883362134489139616939341804170882844546283847482241 : Rat) / (1 * 2 ^ 280))
def q11EdgeS005G006082E2AtanP5 : Rat := ((87886719034052706209027507926403393909105397104544002742252876869218314874345646069101896801 : Rat) / (1 * 2 ^ 350))
def q11EdgeS005G006082E2AtanP6 : Rat := ((215133430329590121069085138615690189023407027215103133542911073053442133023611974695111733054855503778719600961 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS005G006082E2AtanH6_exact : hsum (-q11EdgeS005G006082E2AtanDown ^ 2) 6 0 = q11EdgeS005G006082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G006082E2AtanDown = N3.frac (-1564560369) (34359738368) := by simp only [q11EdgeS005G006082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1564560369 : Int) * (-1564560369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2447849148245416161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanDown) = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E2AtanDown ^ 2) = (q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanDown) := pow_two q11EdgeS005G006082E2AtanDown
  have hBridge8 : (q11EdgeS005G006082E2AtanDown ^ 2) = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082E2AtanDown ^ 2)) = N3.frac (-2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G006082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G006082E2AtanH5_exact : hsum (-q11EdgeS005G006082E2AtanDown ^ 2) 5 1 = q11EdgeS005G006082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G006082E2AtanDown = N3.frac (-1564560369) (34359738368) := by simp only [q11EdgeS005G006082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1564560369 : Int) * (-1564560369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2447849148245416161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanDown) = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E2AtanDown ^ 2) = (q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanDown) := pow_two q11EdgeS005G006082E2AtanDown
  have hBridge8 : (q11EdgeS005G006082E2AtanDown ^ 2) = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082E2AtanDown ^ 2)) = N3.frac (-2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2447849148245416161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082E2AtanDown ^ 2)) * q11EdgeS005G006082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082E2AtanDown ^ 2)) * q11EdgeS005G006082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082E2AtanDown ^ 2)) * q11EdgeS005G006082E2AtanH6)) = q11EdgeS005G006082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082E2AtanDown ^ 2) 5 0 q11EdgeS005G006082E2AtanH6 q11EdgeS005G006082E2AtanH5 q11EdgeS005G006082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4b574ab6a92e923a : q11EdgeS005G006082E2AtanH4 = N3.frac (12964477185557315592215) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS005G006082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082E2AtanH4_exact : hsum (-q11EdgeS005G006082E2AtanDown ^ 2) 4 2 = q11EdgeS005G006082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G006082E2AtanDown = N3.frac (-1564560369) (34359738368) := by simp only [q11EdgeS005G006082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1564560369 : Int) * (-1564560369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2447849148245416161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanDown) = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E2AtanDown ^ 2) = (q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanDown) := pow_two q11EdgeS005G006082E2AtanDown
  have hBridge8 : (q11EdgeS005G006082E2AtanDown ^ 2) = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082E2AtanDown ^ 2)) = N3.frac (-2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082E2AtanH4 = N3.frac (12964477185557315592215) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_4b574ab6a92e923a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2447849148245416161 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-2447849148245416161 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082E2AtanDown ^ 2)) * q11EdgeS005G006082E2AtanH5) = N3.frac (-2447849148245416161) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-2447849148245416161 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12964477185557315592215 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082E2AtanDown ^ 2)) * q11EdgeS005G006082E2AtanH5)) = N3.frac (12964477185557315592215) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12964477185557315592215 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12964477185557315592215 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082E2AtanDown ^ 2)) * q11EdgeS005G006082E2AtanH5)) = q11EdgeS005G006082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082E2AtanDown ^ 2) 4 1 q11EdgeS005G006082E2AtanH5 q11EdgeS005G006082E2AtanH4 q11EdgeS005G006082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_72cb4c633dd083ef : q11EdgeS005G006082E2AtanH3 = N3.frac (15307079480539492828063055740273916543416391) (((77 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS005G006082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082E2AtanH3_exact : hsum (-q11EdgeS005G006082E2AtanDown ^ 2) 3 3 = q11EdgeS005G006082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G006082E2AtanDown = N3.frac (-1564560369) (34359738368) := by simp only [q11EdgeS005G006082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1564560369 : Int) * (-1564560369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2447849148245416161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanDown) = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E2AtanDown ^ 2) = (q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanDown) := pow_two q11EdgeS005G006082E2AtanDown
  have hBridge8 : (q11EdgeS005G006082E2AtanDown ^ 2) = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082E2AtanDown ^ 2)) = N3.frac (-2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082E2AtanH3 = N3.frac (15307079480539492828063055740273916543416391) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_72cb4c633dd083ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082E2AtanH4 = N3.frac (12964477185557315592215) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_4b574ab6a92e923a
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2447849148245416161 : Int) * (12964477185557315592215 : Int) * (((11 * 2 ^ 140 : Nat) : Int) : Int) = (-3526120492901511677535796024547427420735 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082E2AtanDown ^ 2)) * q11EdgeS005G006082E2AtanH4) = N3.frac (-3526120492901511677535796024547427420735) (((11 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 140 : Nat) : Int) + (-3526120492901511677535796024547427420735 : Int) * 7) * (((77 * 2 ^ 140 : Nat) : Int) : Int) = (15307079480539492828063055740273916543416391 : Int) * 7 * ((11 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082E2AtanDown ^ 2)) * q11EdgeS005G006082E2AtanH4)) = N3.frac (15307079480539492828063055740273916543416391) (((77 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15307079480539492828063055740273916543416391 : Int) * ((77 * 2 ^ 140 : Nat) : Int) = (15307079480539492828063055740273916543416391 : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082E2AtanDown ^ 2)) * q11EdgeS005G006082E2AtanH4)) = q11EdgeS005G006082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082E2AtanDown ^ 2) 3 2 q11EdgeS005G006082E2AtanH4 q11EdgeS005G006082E2AtanH3 q11EdgeS005G006082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c6307d47e3c59f09 : q11EdgeS005G006082E2AtanH2 = N3.frac (126516503806390047822023816366801707463155001876760126935324420093) (((385 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS005G006082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082E2AtanH2_exact : hsum (-q11EdgeS005G006082E2AtanDown ^ 2) 2 4 = q11EdgeS005G006082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G006082E2AtanDown = N3.frac (-1564560369) (34359738368) := by simp only [q11EdgeS005G006082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1564560369 : Int) * (-1564560369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2447849148245416161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanDown) = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E2AtanDown ^ 2) = (q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanDown) := pow_two q11EdgeS005G006082E2AtanDown
  have hBridge8 : (q11EdgeS005G006082E2AtanDown ^ 2) = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082E2AtanDown ^ 2)) = N3.frac (-2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082E2AtanH2 = N3.frac (126516503806390047822023816366801707463155001876760126935324420093) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_c6307d47e3c59f09
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082E2AtanH3 = N3.frac (15307079480539492828063055740273916543416391) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_72cb4c633dd083ef
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2447849148245416161 : Int) * (15307079480539492828063055740273916543416391 : Int) * (((77 * 2 ^ 210 : Nat) : Int) : Int) = (-37469421468563484781762138022856284103131955405104508503694951 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082E2AtanDown ^ 2)) * q11EdgeS005G006082E2AtanH3) = N3.frac (-37469421468563484781762138022856284103131955405104508503694951) (((77 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 210 : Nat) : Int) + (-37469421468563484781762138022856284103131955405104508503694951 : Int) * 5) * (((385 * 2 ^ 210 : Nat) : Int) : Int) = (126516503806390047822023816366801707463155001876760126935324420093 : Int) * 5 * ((77 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082E2AtanDown ^ 2)) * q11EdgeS005G006082E2AtanH3)) = N3.frac (126516503806390047822023816366801707463155001876760126935324420093) (((385 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (126516503806390047822023816366801707463155001876760126935324420093 : Int) * ((385 * 2 ^ 210 : Nat) : Int) = (126516503806390047822023816366801707463155001876760126935324420093 : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082E2AtanDown ^ 2)) * q11EdgeS005G006082E2AtanH3)) = q11EdgeS005G006082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082E2AtanDown ^ 2) 2 3 q11EdgeS005G006082E2AtanH3 q11EdgeS005G006082E2AtanH2 q11EdgeS005G006082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ed07b04df40248f9 : q11EdgeS005G006082E2AtanH1 = N3.frac (746998443558661312813440454965051964523240817068184261000265133754582397368306945828841) (((1155 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS005G006082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082E2AtanH1_exact : hsum (-q11EdgeS005G006082E2AtanDown ^ 2) 1 5 = q11EdgeS005G006082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G006082E2AtanDown = N3.frac (-1564560369) (34359738368) := by simp only [q11EdgeS005G006082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1564560369 : Int) * (-1564560369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2447849148245416161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanDown) = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E2AtanDown ^ 2) = (q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanDown) := pow_two q11EdgeS005G006082E2AtanDown
  have hBridge8 : (q11EdgeS005G006082E2AtanDown ^ 2) = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082E2AtanDown ^ 2)) = N3.frac (-2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082E2AtanH1 = N3.frac (746998443558661312813440454965051964523240817068184261000265133754582397368306945828841) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_ed07b04df40248f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082E2AtanH2 = N3.frac (126516503806390047822023816366801707463155001876760126935324420093) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_c6307d47e3c59f09
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2447849148245416161 : Int) * (126516503806390047822023816366801707463155001876760126935324420093 : Int) * (((385 * 2 ^ 280 : Nat) : Int) : Int) = (-309693316081459830184126387334271511361938655629818227227547998298584145232775322973 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082E2AtanDown ^ 2)) * q11EdgeS005G006082E2AtanH2) = N3.frac (-309693316081459830184126387334271511361938655629818227227547998298584145232775322973) (((385 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 280 : Nat) : Int) + (-309693316081459830184126387334271511361938655629818227227547998298584145232775322973 : Int) * 3) * (((1155 * 2 ^ 280 : Nat) : Int) : Int) = (746998443558661312813440454965051964523240817068184261000265133754582397368306945828841 : Int) * 3 * ((385 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082E2AtanDown ^ 2)) * q11EdgeS005G006082E2AtanH2)) = N3.frac (746998443558661312813440454965051964523240817068184261000265133754582397368306945828841) (((1155 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (746998443558661312813440454965051964523240817068184261000265133754582397368306945828841 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) = (746998443558661312813440454965051964523240817068184261000265133754582397368306945828841 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082E2AtanDown ^ 2)) * q11EdgeS005G006082E2AtanH2)) = q11EdgeS005G006082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082E2AtanDown ^ 2) 1 4 q11EdgeS005G006082E2AtanH2 q11EdgeS005G006082E2AtanH1 q11EdgeS005G006082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0caed3ee858fffba : q11EdgeS005G006082E2AtanH0 = N3.frac (882387453988242291745872016845195195711079668262268905753038407933295118076865981531067170617600916949763773) (((385 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS005G006082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082E2AtanH0_exact : hsum (-q11EdgeS005G006082E2AtanDown ^ 2) 0 6 = q11EdgeS005G006082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G006082E2AtanDown = N3.frac (-1564560369) (34359738368) := by simp only [q11EdgeS005G006082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1564560369 : Int) * (-1564560369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2447849148245416161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanDown) = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E2AtanDown ^ 2) = (q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanDown) := pow_two q11EdgeS005G006082E2AtanDown
  have hBridge8 : (q11EdgeS005G006082E2AtanDown ^ 2) = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082E2AtanDown ^ 2)) = N3.frac (-2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082E2AtanH0 = N3.frac (882387453988242291745872016845195195711079668262268905753038407933295118076865981531067170617600916949763773) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_0caed3ee858fffba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082E2AtanH1 = N3.frac (746998443558661312813440454965051964523240817068184261000265133754582397368306945828841) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_ed07b04df40248f9
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2447849148245416161 : Int) * (746998443558661312813440454965051964523240817068184261000265133754582397368306945828841 : Int) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (-609513167935240224294027846108276495597852567519326885933295230670189217200669575889972329797472373766467 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082E2AtanDown ^ 2)) * q11EdgeS005G006082E2AtanH1) = N3.frac (-609513167935240224294027846108276495597852567519326885933295230670189217200669575889972329797472373766467) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 350 : Nat) : Int) + (-609513167935240224294027846108276495597852567519326885933295230670189217200669575889972329797472373766467 : Int) * 1) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (882387453988242291745872016845195195711079668262268905753038407933295118076865981531067170617600916949763773 : Int) * 1 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082E2AtanDown ^ 2)) * q11EdgeS005G006082E2AtanH1)) = N3.frac (882387453988242291745872016845195195711079668262268905753038407933295118076865981531067170617600916949763773) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (882387453988242291745872016845195195711079668262268905753038407933295118076865981531067170617600916949763773 : Int) * ((385 * 2 ^ 350 : Nat) : Int) = (882387453988242291745872016845195195711079668262268905753038407933295118076865981531067170617600916949763773 : Int) * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082E2AtanDown ^ 2)) * q11EdgeS005G006082E2AtanH1)) = q11EdgeS005G006082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082E2AtanDown ^ 2) 0 5 q11EdgeS005G006082E2AtanH1 q11EdgeS005G006082E2AtanH0 q11EdgeS005G006082E2AtanH1_exact hBridge33
theorem q11EdgeS005G006082E2AtanP0_exact : (q11EdgeS005G006082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G006082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G006082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9f56dca2a7614293 : q11EdgeS005G006082E2AtanP1 = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS005G006082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082E2AtanP1_exact : (q11EdgeS005G006082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G006082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G006082E2AtanP1 = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_9f56dca2a7614293
  have hBridge2 : q11EdgeS005G006082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082E2AtanDown = N3.frac (-1564560369) (34359738368) := by simp only [q11EdgeS005G006082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1564560369 : Int) * (-1564560369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2447849148245416161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanDown) = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082E2AtanDown ^ 2) = (q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanDown) := pow_two q11EdgeS005G006082E2AtanDown
  have hBridge10 : (q11EdgeS005G006082E2AtanDown ^ 2) = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2447849148245416161 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2447849148245416161 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082E2AtanP0 * (q11EdgeS005G006082E2AtanDown ^ 2)) = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2447849148245416161 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (2447849148245416161 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082E2AtanP0 * (q11EdgeS005G006082E2AtanDown ^ 2)) = q11EdgeS005G006082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082E2AtanDown ^ 2) 0 q11EdgeS005G006082E2AtanP0 q11EdgeS005G006082E2AtanP1 q11EdgeS005G006082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_aaf2d947a6509498 : q11EdgeS005G006082E2AtanP2 = N3.frac (5991965452565809385278790748079977921) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS005G006082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082E2AtanP2_exact : (q11EdgeS005G006082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G006082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G006082E2AtanP2 = N3.frac (5991965452565809385278790748079977921) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_aaf2d947a6509498
  have hBridge2 : q11EdgeS005G006082E2AtanP1 = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_9f56dca2a7614293
  have hBridge3 : q11EdgeS005G006082E2AtanDown = N3.frac (-1564560369) (34359738368) := by simp only [q11EdgeS005G006082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1564560369 : Int) * (-1564560369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2447849148245416161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanDown) = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082E2AtanDown ^ 2) = (q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanDown) := pow_two q11EdgeS005G006082E2AtanDown
  have hBridge10 : (q11EdgeS005G006082E2AtanDown ^ 2) = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2447849148245416161 : Int) * (2447849148245416161 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (5991965452565809385278790748079977921 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082E2AtanP1 * (q11EdgeS005G006082E2AtanDown ^ 2)) = N3.frac (5991965452565809385278790748079977921) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5991965452565809385278790748079977921 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (5991965452565809385278790748079977921 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082E2AtanP1 * (q11EdgeS005G006082E2AtanDown ^ 2)) = q11EdgeS005G006082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082E2AtanDown ^ 2) 1 q11EdgeS005G006082E2AtanP1 q11EdgeS005G006082E2AtanP2 q11EdgeS005G006082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_59e59101e7233101 : q11EdgeS005G006082E2AtanP3 = N3.frac (14667427529379176075898420214350747329894767610336581281) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS005G006082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082E2AtanP3_exact : (q11EdgeS005G006082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G006082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G006082E2AtanP3 = N3.frac (14667427529379176075898420214350747329894767610336581281) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_59e59101e7233101
  have hBridge2 : q11EdgeS005G006082E2AtanP2 = N3.frac (5991965452565809385278790748079977921) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_aaf2d947a6509498
  have hBridge3 : q11EdgeS005G006082E2AtanDown = N3.frac (-1564560369) (34359738368) := by simp only [q11EdgeS005G006082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1564560369 : Int) * (-1564560369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2447849148245416161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanDown) = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082E2AtanDown ^ 2) = (q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanDown) := pow_two q11EdgeS005G006082E2AtanDown
  have hBridge10 : (q11EdgeS005G006082E2AtanDown ^ 2) = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5991965452565809385278790748079977921 : Int) * (2447849148245416161 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (14667427529379176075898420214350747329894767610336581281 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082E2AtanP2 * (q11EdgeS005G006082E2AtanDown ^ 2)) = N3.frac (14667427529379176075898420214350747329894767610336581281) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14667427529379176075898420214350747329894767610336581281 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (14667427529379176075898420214350747329894767610336581281 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082E2AtanP2 * (q11EdgeS005G006082E2AtanDown ^ 2)) = q11EdgeS005G006082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082E2AtanDown ^ 2) 2 q11EdgeS005G006082E2AtanP2 q11EdgeS005G006082E2AtanP3 q11EdgeS005G006082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e0291ccbaf303064 : q11EdgeS005G006082E2AtanP4 = N3.frac (35903649984742184882335883362134489139616939341804170882844546283847482241) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS005G006082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082E2AtanP4_exact : (q11EdgeS005G006082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G006082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G006082E2AtanP4 = N3.frac (35903649984742184882335883362134489139616939341804170882844546283847482241) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_e0291ccbaf303064
  have hBridge2 : q11EdgeS005G006082E2AtanP3 = N3.frac (14667427529379176075898420214350747329894767610336581281) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_59e59101e7233101
  have hBridge3 : q11EdgeS005G006082E2AtanDown = N3.frac (-1564560369) (34359738368) := by simp only [q11EdgeS005G006082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1564560369 : Int) * (-1564560369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2447849148245416161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanDown) = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082E2AtanDown ^ 2) = (q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanDown) := pow_two q11EdgeS005G006082E2AtanDown
  have hBridge10 : (q11EdgeS005G006082E2AtanDown ^ 2) = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14667427529379176075898420214350747329894767610336581281 : Int) * (2447849148245416161 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (35903649984742184882335883362134489139616939341804170882844546283847482241 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082E2AtanP3 * (q11EdgeS005G006082E2AtanDown ^ 2)) = N3.frac (35903649984742184882335883362134489139616939341804170882844546283847482241) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35903649984742184882335883362134489139616939341804170882844546283847482241 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (35903649984742184882335883362134489139616939341804170882844546283847482241 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082E2AtanP3 * (q11EdgeS005G006082E2AtanDown ^ 2)) = q11EdgeS005G006082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082E2AtanDown ^ 2) 3 q11EdgeS005G006082E2AtanP3 q11EdgeS005G006082E2AtanP4 q11EdgeS005G006082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c62eb77a4fd8a5ca : q11EdgeS005G006082E2AtanP5 = N3.frac (87886719034052706209027507926403393909105397104544002742252876869218314874345646069101896801) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS005G006082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082E2AtanP5_exact : (q11EdgeS005G006082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G006082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G006082E2AtanP5 = N3.frac (87886719034052706209027507926403393909105397104544002742252876869218314874345646069101896801) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_c62eb77a4fd8a5ca
  have hBridge2 : q11EdgeS005G006082E2AtanP4 = N3.frac (35903649984742184882335883362134489139616939341804170882844546283847482241) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_e0291ccbaf303064
  have hBridge3 : q11EdgeS005G006082E2AtanDown = N3.frac (-1564560369) (34359738368) := by simp only [q11EdgeS005G006082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1564560369 : Int) * (-1564560369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2447849148245416161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanDown) = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082E2AtanDown ^ 2) = (q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanDown) := pow_two q11EdgeS005G006082E2AtanDown
  have hBridge10 : (q11EdgeS005G006082E2AtanDown ^ 2) = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35903649984742184882335883362134489139616939341804170882844546283847482241 : Int) * (2447849148245416161 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (87886719034052706209027507926403393909105397104544002742252876869218314874345646069101896801 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082E2AtanP4 * (q11EdgeS005G006082E2AtanDown ^ 2)) = N3.frac (87886719034052706209027507926403393909105397104544002742252876869218314874345646069101896801) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (87886719034052706209027507926403393909105397104544002742252876869218314874345646069101896801 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (87886719034052706209027507926403393909105397104544002742252876869218314874345646069101896801 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082E2AtanP4 * (q11EdgeS005G006082E2AtanDown ^ 2)) = q11EdgeS005G006082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082E2AtanDown ^ 2) 4 q11EdgeS005G006082E2AtanP4 q11EdgeS005G006082E2AtanP5 q11EdgeS005G006082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_027acb0c904cee2b : q11EdgeS005G006082E2AtanP6 = N3.frac (215133430329590121069085138615690189023407027215103133542911073053442133023611974695111733054855503778719600961) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS005G006082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082E2AtanP6_exact : (q11EdgeS005G006082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G006082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G006082E2AtanP6 = N3.frac (215133430329590121069085138615690189023407027215103133542911073053442133023611974695111733054855503778719600961) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_027acb0c904cee2b
  have hBridge2 : q11EdgeS005G006082E2AtanP5 = N3.frac (87886719034052706209027507926403393909105397104544002742252876869218314874345646069101896801) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_c62eb77a4fd8a5ca
  have hBridge3 : q11EdgeS005G006082E2AtanDown = N3.frac (-1564560369) (34359738368) := by simp only [q11EdgeS005G006082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1564560369 : Int) * (-1564560369 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2447849148245416161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanDown) = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082E2AtanDown ^ 2) = (q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanDown) := pow_two q11EdgeS005G006082E2AtanDown
  have hBridge10 : (q11EdgeS005G006082E2AtanDown ^ 2) = N3.frac (2447849148245416161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (87886719034052706209027507926403393909105397104544002742252876869218314874345646069101896801 : Int) * (2447849148245416161 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (215133430329590121069085138615690189023407027215103133542911073053442133023611974695111733054855503778719600961 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082E2AtanP5 * (q11EdgeS005G006082E2AtanDown ^ 2)) = N3.frac (215133430329590121069085138615690189023407027215103133542911073053442133023611974695111733054855503778719600961) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (215133430329590121069085138615690189023407027215103133542911073053442133023611974695111733054855503778719600961 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (215133430329590121069085138615690189023407027215103133542911073053442133023611974695111733054855503778719600961 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082E2AtanP5 * (q11EdgeS005G006082E2AtanDown ^ 2)) = q11EdgeS005G006082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082E2AtanDown ^ 2) 5 q11EdgeS005G006082E2AtanP5 q11EdgeS005G006082E2AtanP6 q11EdgeS005G006082E2AtanP5_exact hBridge19
def q11EdgeS005G006082E2AtanSeries : QI := ⟨((-21188230972765713740756458522455639796953438283030932312607025656005974647704272523664353016496564318230019132741529417689974165291824517809 : Rat) / (5005 * 2 ^ 455)), ((-21188230972342214585736959521684614966291384241040361813843873470305260482005693338743599635958648734265859747965415923658149616180101705039 : Rat) / (5005 * 2 ^ 455))⟩
def q11EdgeS005G006082E2AtanShifted : QI := ⟨((26555336647227237362859423656483029954996925503721188511555999019560973323258559391007739482284745615118108090184459997525106672450380136289896069191398943 : Rat) / (477313995361328125 * 2 ^ 455)), ((26555336647267625389620015255099035130494321290605109345491876722942648815338991621587481735976884556841345167850301956970361136690793914308975240103889377 : Rat) / (477313995361328125 * 2 ^ 455))⟩
def q11EdgeS005G006082E2AtanPositive : QI := ⟨((26555336647227237362859423656483029954996925503721188511555999019560973323258559391007739482284745615118108090184459997525106672450380136289896069191398943 : Rat) / (477313995361328125 * 2 ^ 455)), ((26555336647267625389620015255099035130494321290605109345491876722942648815338991621587481735976884556841345167850301956970361136690793914308975240103889377 : Rat) / (477313995361328125 * 2 ^ 455))⟩
def q11EdgeS005G006082E2AtanValue : QI := ⟨((-328752789599 : Rat) / 549755813888), ((-164376394799 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_cb33e714a59e35d0 : q11EdgeS005G006082E2AtanSeries.lo = N3.frac (-21188230972765713740756458522455639796953438283030932312607025656005974647704272523664353016496564318230019132741529417689974165291824517809) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G006082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef56fe4bfe2db6b5 : q11EdgeS005G006082E2AtanSeries.hi = N3.frac (-21188230972342214585736959521684614966291384241040361813843873470305260482005693338743599635958648734265859747965415923658149616180101705039) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G006082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082E2AtanSeries_exact : atser q11EdgeS005G006082E2AtanRatio = q11EdgeS005G006082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G006082E2AtanRatio q11EdgeS005G006082E2AtanDown q11EdgeS005G006082E2AtanUp q11EdgeS005G006082E2AtanH0 q11EdgeS005G006082E2AtanP6 q11EdgeS005G006082E2AtanSeries
    q11EdgeS005G006082E2AtanDown_exact q11EdgeS005G006082E2AtanUp_exact q11EdgeS005G006082E2AtanH0_exact q11EdgeS005G006082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082E2AtanDown = N3.frac (-1564560369) (34359738368) := by simp only [q11EdgeS005G006082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082E2AtanUp = N3.frac (-50065931807) (1099511627776) := by simp only [q11EdgeS005G006082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082E2AtanH0 = N3.frac (882387453988242291745872016845195195711079668262268905753038407933295118076865981531067170617600916949763773) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_0caed3ee858fffba
  have hBridge7 : q11EdgeS005G006082E2AtanP6 = N3.frac (215133430329590121069085138615690189023407027215103133542911073053442133023611974695111733054855503778719600961) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_027acb0c904cee2b
  have hInt8 : 0 < (34359738368 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-1564560369 : Int) * 1 < (0 : Int) * 34359738368 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-1564560369 : Int) * (882387453988242291745872016845195195711079668262268905753038407933295118076865981531067170617600916949763773 : Int) * (((385 * 2 ^ 385 : Nat) : Int) : Int) = (-1380548440612814881635327176902092811278754023164813027962199994387288737324240010427793637425259648517660763147712237 : Int) * 34359738368 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanH0) = N3.frac (-1380548440612814881635327176902092811278754023164813027962199994387288737324240010427793637425259648517660763147712237) (((385 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G006082E2AtanDown) = N3.frac (1564560369) (34359738368) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-1564560369) (34359738368))
  have hInt18 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1564560369 : Int) * (215133430329590121069085138615690189023407027215103133542911073053442133023611974695111733054855503778719600961 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (336589239140699311438602518964980391328141448136854800988953225790679380363569436841802675564534224233714433227074914609 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G006082E2AtanDown) * q11EdgeS005G006082E2AtanP6) = N3.frac (336589239140699311438602518964980391328141448136854800988953225790679380363569436841802675564534224233714433227074914609) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (336589239140699311438602518964980391328141448136854800988953225790679380363569436841802675564534224233714433227074914609 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (336589239140699311438602518964980391328141448136854800988953225790679380363569436841802675564534224233714433227074914609 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G006082E2AtanDown) * q11EdgeS005G006082E2AtanP6) / (13 : Rat)) = N3.frac (336589239140699311438602518964980391328141448136854800988953225790679380363569436841802675564534224233714433227074914609) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-1380548440612814881635327176902092811278754023164813027962199994387288737324240010427793637425259648517660763147712237 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (336589239140699311438602518964980391328141448136854800988953225790679380363569436841802675564534224233714433227074914609 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (-21188230972765713740756458522455639796953438283030932312607025656005974647704272523664353016496564318230019132741529417689974165291824517809 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanH0) - (((-q11EdgeS005G006082E2AtanDown) * q11EdgeS005G006082E2AtanP6) / (13 : Rat))) = N3.frac (-21188230972765713740756458522455639796953438283030932312607025656005974647704272523664353016496564318230019132741529417689974165291824517809) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-1380548440612814881635327176902092811278754023164813027962199994387288737324240010427793637425259648517660763147712237 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (336589239140699311438602518964980391328141448136854800988953225790679380363569436841802675564534224233714433227074914609 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (-21188230972765713481582744384117169989229498679996030989938110590627777886210288664841230136548097950041958948050176757729860580444140268879 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanH0) + (((-q11EdgeS005G006082E2AtanDown) * q11EdgeS005G006082E2AtanP6) / (13 : Rat))) = N3.frac (-21188230972765713481582744384117169989229498679996030989938110590627777886210288664841230136548097950041958948050176757729860580444140268879) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-50065931807 : Int) * 34359738368 - (-1564560369 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := by decide +kernel
  have hBridge44 : (q11EdgeS005G006082E2AtanUp - q11EdgeS005G006082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-21188230972765713481582744384117169989229498679996030989938110590627777886210288664841230136548097950041958948050176757729860580444140268879 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 455 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (-21188230972342214585736959521684614966291384241040361813843873470305260482005693338743599635958648734265859747965415923658149616180101705039 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanH0) + (((-q11EdgeS005G006082E2AtanDown) * q11EdgeS005G006082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G006082E2AtanUp - q11EdgeS005G006082E2AtanDown)) = N3.frac (-21188230972342214585736959521684614966291384241040361813843873470305260482005693338743599635958648734265859747965415923658149616180101705039) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G006082E2AtanSeries.lo = N3.frac (-21188230972765713740756458522455639796953438283030932312607025656005974647704272523664353016496564318230019132741529417689974165291824517809) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_cb33e714a59e35d0
  have hBridge53 : q11EdgeS005G006082E2AtanSeries.hi = N3.frac (-21188230972342214585736959521684614966291384241040361813843873470305260482005693338743599635958648734265859747965415923658149616180101705039) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ef56fe4bfe2db6b5
  have hInt54 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-21188230972765713740756458522455639796953438283030932312607025656005974647704272523664353016496564318230019132741529417689974165291824517809 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (-21188230972765713740756458522455639796953438283030932312607025656005974647704272523664353016496564318230019132741529417689974165291824517809 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanH0) - (((-q11EdgeS005G006082E2AtanDown) * q11EdgeS005G006082E2AtanP6) / (13 : Rat))) = q11EdgeS005G006082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-21188230972342214585736959521684614966291384241040361813843873470305260482005693338743599635958648734265859747965415923658149616180101705039 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (-21188230972342214585736959521684614966291384241040361813843873470305260482005693338743599635958648734265859747965415923658149616180101705039 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G006082E2AtanDown * q11EdgeS005G006082E2AtanH0) + (((-q11EdgeS005G006082E2AtanDown) * q11EdgeS005G006082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G006082E2AtanUp - q11EdgeS005G006082E2AtanDown)) = q11EdgeS005G006082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a636da3ade883289 : q11EdgeS005G006082E2AtanShifted.lo = N3.frac (26555336647227237362859423656483029954996925503721188511555999019560973323258559391007739482284745615118108090184459997525106672450380136289896069191398943) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G006082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4b3b44cef43ca6e4 : q11EdgeS005G006082E2AtanShifted.hi = N3.frac (26555336647267625389620015255099035130494321290605109345491876722942648815338991621587481735976884556841345167850301956970361136690793914308975240103889377) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G006082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082E2AtanShifted_exact : atanS q11EdgeS005G006082E2AtanReduced = q11EdgeS005G006082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G006082E2AtanReduced q11EdgeS005G006082E2AtanRatio q11EdgeS005G006082E2AtanIndex q11EdgeS005G006082E2AtanSeries q11EdgeS005G006082E2AtanShifted
    q11EdgeS005G006082E2AtanIndex_exact q11EdgeS005G006082E2AtanRatio_exact q11EdgeS005G006082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082E2AtanSeries.lo = N3.frac (-21188230972765713740756458522455639796953438283030932312607025656005974647704272523664353016496564318230019132741529417689974165291824517809) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_cb33e714a59e35d0
  have hBridge9 : q11EdgeS005G006082E2AtanSeries.hi = N3.frac (-21188230972342214585736959521684614966291384241040361813843873470305260482005693338743599635958648734265859747965415923658149616180101705039) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ef56fe4bfe2db6b5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (-21188230972765713740756458522455639796953438283030932312607025656005974647704272523664353016496564318230019132741529417689974165291824517809 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (26555336647227237362859423656483029954996925503721188511555999019560973323258559391007739482284745615118108090184459997525106672450380136289896069191398943 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G006082E2AtanSeries.lo) = N3.frac (26555336647227237362859423656483029954996925503721188511555999019560973323258559391007739482284745615118108090184459997525106672450380136289896069191398943) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (-21188230972342214585736959521684614966291384241040361813843873470305260482005693338743599635958648734265859747965415923658149616180101705039 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (26555336647267625389620015255099035130494321290605109345491876722942648815338991621587481735976884556841345167850301956970361136690793914308975240103889377 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G006082E2AtanSeries.hi) = N3.frac (26555336647267625389620015255099035130494321290605109345491876722942648815338991621587481735976884556841345167850301956970361136690793914308975240103889377) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G006082E2AtanShifted.lo = N3.frac (26555336647227237362859423656483029954996925503721188511555999019560973323258559391007739482284745615118108090184459997525106672450380136289896069191398943) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a636da3ade883289
  have hBridge21 : q11EdgeS005G006082E2AtanShifted.hi = N3.frac (26555336647267625389620015255099035130494321290605109345491876722942648815338991621587481735976884556841345167850301956970361136690793914308975240103889377) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_4b3b44cef43ca6e4
  have hInt22 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (26555336647227237362859423656483029954996925503721188511555999019560973323258559391007739482284745615118108090184459997525106672450380136289896069191398943 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (26555336647227237362859423656483029954996925503721188511555999019560973323258559391007739482284745615118108090184459997525106672450380136289896069191398943 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G006082E2AtanSeries.lo) = q11EdgeS005G006082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (26555336647267625389620015255099035130494321290605109345491876722942648815338991621587481735976884556841345167850301956970361136690793914308975240103889377 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (26555336647267625389620015255099035130494321290605109345491876722942648815338991621587481735976884556841345167850301956970361136690793914308975240103889377 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G006082E2AtanSeries.hi) = q11EdgeS005G006082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G006082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a2f263acaf2dc3c4 : q11EdgeS005G006082E2AtanPositive.lo = N3.frac (26555336647227237362859423656483029954996925503721188511555999019560973323258559391007739482284745615118108090184459997525106672450380136289896069191398943) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G006082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2063752782079ace : q11EdgeS005G006082E2AtanPositive.hi = N3.frac (26555336647267625389620015255099035130494321290605109345491876722942648815338991621587481735976884556841345167850301956970361136690793914308975240103889377) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G006082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082E2AtanPositive_exact : atanP q11EdgeS005G006082E2AtanMagnitude = q11EdgeS005G006082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G006082E2AtanMagnitude q11EdgeS005G006082E2AtanReduced q11EdgeS005G006082E2AtanShifted q11EdgeS005G006082E2AtanPositive
    q11EdgeS005G006082E2AtanReduced_exact q11EdgeS005G006082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082E2AtanMagnitude = N3.frac (7245604446444861902479) (10636505815850000000000) := by simp only [q11EdgeS005G006082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (7245604446444861902479 : Int) * 1 ≤ (1 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G006082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082E2AtanShifted.lo = N3.frac (26555336647227237362859423656483029954996925503721188511555999019560973323258559391007739482284745615118108090184459997525106672450380136289896069191398943) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a636da3ade883289
  have hBridge10 : q11EdgeS005G006082E2AtanShifted.hi = N3.frac (26555336647267625389620015255099035130494321290605109345491876722942648815338991621587481735976884556841345167850301956970361136690793914308975240103889377) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_4b3b44cef43ca6e4
  have hBridge11 : q11EdgeS005G006082E2AtanPositive.lo = N3.frac (26555336647227237362859423656483029954996925503721188511555999019560973323258559391007739482284745615118108090184459997525106672450380136289896069191398943) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a2f263acaf2dc3c4
  have hBridge12 : q11EdgeS005G006082E2AtanPositive.hi = N3.frac (26555336647267625389620015255099035130494321290605109345491876722942648815338991621587481735976884556841345167850301956970361136690793914308975240103889377) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_2063752782079ace
  have hInt13 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (26555336647227237362859423656483029954996925503721188511555999019560973323258559391007739482284745615118108090184459997525106672450380136289896069191398943 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (26555336647227237362859423656483029954996925503721188511555999019560973323258559391007739482284745615118108090184459997525106672450380136289896069191398943 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G006082E2AtanShifted.lo = q11EdgeS005G006082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (26555336647267625389620015255099035130494321290605109345491876722942648815338991621587481735976884556841345167850301956970361136690793914308975240103889377 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (26555336647267625389620015255099035130494321290605109345491876722942648815338991621587481735976884556841345167850301956970361136690793914308975240103889377 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G006082E2AtanShifted.hi = q11EdgeS005G006082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G006082E2AtanValue_exact : atanI q11EdgeS005G006082E2AtanArgument = q11EdgeS005G006082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G006082E2AtanArgument q11EdgeS005G006082E2AtanMagnitude q11EdgeS005G006082E2AtanPositive q11EdgeS005G006082E2AtanValue
    q11EdgeS005G006082E2AtanMagnitude_exact q11EdgeS005G006082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082E2AtanArgument = N3.frac (-7245604446444861902479) (10636505815850000000000) := by simp only [q11EdgeS005G006082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-7245604446444861902479 : Int) * 1 < (0 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G006082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082E2AtanPositive.lo = N3.frac (26555336647227237362859423656483029954996925503721188511555999019560973323258559391007739482284745615118108090184459997525106672450380136289896069191398943) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a2f263acaf2dc3c4
  have hBridge10 : q11EdgeS005G006082E2AtanPositive.hi = N3.frac (26555336647267625389620015255099035130494321290605109345491876722942648815338991621587481735976884556841345167850301956970361136690793914308975240103889377) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_2063752782079ace
  have hBridge11 : (-q11EdgeS005G006082E2AtanPositive.hi) = N3.frac (-26555336647267625389620015255099035130494321290605109345491876722942648815338991621587481735976884556841345167850301956970361136690793914308975240103889377) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (26555336647267625389620015255099035130494321290605109345491876722942648815338991621587481735976884556841345167850301956970361136690793914308975240103889377) (((477313995361328125 * 2 ^ 455 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-657505579198 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) ≤ (-26555336647267625389620015255099035130494321290605109345491876722942648815338991621587481735976884556841345167850301956970361136690793914308975240103889377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35995145224152196749391433367231288557321779363029570983278268865287825599164269339240733195942954783254299484065285019841572940338407546892155746095464448 rfl
  have hInt14 : (-26555336647267625389620015255099035130494321290605109345491876722942648815338991621587481735976884556841345167850301956970361136690793914308975240103889377 : Int) * 1099511627776 < ((-657505579198 : Int)+1) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8411932596886774041616448206004340036916196836189507284652132097835949266650630639367496892220944699553518150692554586571277171370776453107844253904535551 rfl
  have hBridge15 : (rdn (-q11EdgeS005G006082E2AtanPositive.hi)) = N3.frac (-657505579198) 1099511627776 := root129_rdn_cert (-657505579198 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G006082E2AtanPositive.lo) = N3.frac (-26555336647227237362859423656483029954996925503721188511555999019560973323258559391007739482284745615118108090184459997525106672450380136289896069191398943) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (26555336647227237362859423656483029954996925503721188511555999019560973323258559391007739482284745615118108090184459997525106672450380136289896069191398943) (((477313995361328125 * 2 ^ 455 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-657505579196 : Int)-1) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) < (-26555336647227237362859423656483029954996925503721188511555999019560973323258559391007739482284745615118108090184459997525106672450380136289896069191398943 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35995172449311942801417431071577852048747990045766767167798388009725889295736338888202936897053457048773709272520559348936859302164891541501024083464159231 rfl
  have hInt19 : (-26555336647227237362859423656483029954996925503721188511555999019560973323258559391007739482284745615118108090184459997525106672450380136289896069191398943 : Int) * 1099511627776 ≤ (-657505579196 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8411905371727027989590450501657776545489986153452311100132012953397885570078561090405293191110442434034108362237280257475990809544292458498975916535840768 rfl
  have hBridge20 : (rup (-q11EdgeS005G006082E2AtanPositive.lo)) = N3.frac (-657505579196) 1099511627776 := root129_rup_cert (-657505579196 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G006082E2AtanValue.lo = N3.frac (-328752789599) (549755813888) := by simp only [q11EdgeS005G006082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G006082E2AtanValue.hi = N3.frac (-164376394799) (274877906944) := by simp only [q11EdgeS005G006082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-657505579198 : Int) * 549755813888 = (-328752789599 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G006082E2AtanPositive.hi)) = q11EdgeS005G006082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-657505579196 : Int) * 274877906944 = (-164376394799 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G006082E2AtanPositive.lo)) = q11EdgeS005G006082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G006082E2 : EV := ⟨⟨((-86017450305 : Rat) / 549755813888), ((-86017450303 : Rat) / 549755813888)⟩, ⟨((355460866169 : Rat) / 1099511627776), ((177730433085 : Rat) / 549755813888)⟩, ⟨((-328752789599 : Rat) / 549755813888), ((-164376394799 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G006082E2AtU_exact : edge q11EdgeS005G006082E2U q11EdgeS005G006082Y = q11EdgeS005G006082E2 := by
  refine q11Edge082_exact q11EdgeS005G006082E2U q11EdgeS005G006082Y q11EdgeS005G006082E2LogArgument q11EdgeS005G006082E2AtanArgument q11EdgeS005G006082E2LogValue q11EdgeS005G006082E2AtanValue q11EdgeS005G006082E2
    q11EdgeS005G006082E2LogArgument_exact q11EdgeS005G006082E2AtanArgument_exact q11EdgeS005G006082E2LogValue_exact q11EdgeS005G006082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082E2U = N3.frac (-7245604446444861902479) (9314763485464078645000) := by simp only [q11EdgeS005G006082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (9314763485464078645000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-7245604446444861902479 : Int) * 1 < (0 : Int) * 9314763485464078645000 := by decide +kernel
  have hBridge19 : q11EdgeS005G006082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1862952697092815729 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1862952697092815729 ≤ (2127301163170000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G006082E2LogValue.lo = N3.frac (355460866169) (549755813888) := by simp only [q11EdgeS005G006082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G006082E2LogValue.hi = N3.frac (177730433085) (274877906944) := by simp only [q11EdgeS005G006082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (355460866169 : Int) * (1099511627776 : Int) = (355460866169 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082E2LogValue.lo) = N3.frac (355460866169) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (177730433085 : Int) * (549755813888 : Int) = (177730433085 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082E2LogValue.hi) = N3.frac (177730433085) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G006082E2AtanValue.lo = N3.frac (-328752789599) (549755813888) := by simp only [q11EdgeS005G006082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G006082E2AtanValue.hi = N3.frac (-164376394799) (274877906944) := by simp only [q11EdgeS005G006082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((177730433085 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-372025380803 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082E2LogValue.hi) - (1 : Rat)) = N3.frac (-372025380803) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5120845381125528212870015221760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-7245604446444861902479 : Int) * (-372025380803 : Int) * (5120845381125528212870015221760000 : Int) = (2695548753336559768812497024710637 : Int) * 9314763485464078645000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082E2LogValue.hi) - (1 : Rat))) = N3.frac (2695548753336559768812497024710637) (5120845381125528212870015221760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (8001320908008637832609398784 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2127301163170000000 : Int) * (-328752789599 : Int) * (8001320908008637832609398784 : Int) = (-5463720247729179514600234375 : Int) * 1862952697092815729 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G006082Y * q11EdgeS005G006082E2AtanValue.lo) = N3.frac (-5463720247729179514600234375) (8001320908008637832609398784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5120845381125528212870015221760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (8001320908008637832609398784 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (5120845381125528212870015221760000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((2695548753336559768812497024710637 : Int) * 8001320908008637832609398784 + (-5463720247729179514600234375 : Int) * 5120845381125528212870015221760000) * (5120845381125528212870015221760000 : Int) = (-801232205210115120531652975289363 : Int) * 5120845381125528212870015221760000 * 8001320908008637832609398784 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082E2AtanValue.lo)) = N3.frac (-801232205210115120531652975289363) (5120845381125528212870015221760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((355460866169 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-744050761607 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082E2LogValue.lo) - (1 : Rat)) = N3.frac (-744050761607) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (10241690762251056425740030443520000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-7245604446444861902479 : Int) * (-744050761607 : Int) * (10241690762251056425740030443520000 : Int) = (5391097506680365142071438911323753 : Int) * 9314763485464078645000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082E2LogValue.lo) - (1 : Rat))) = N3.frac (5391097506680365142071438911323753) (10241690762251056425740030443520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (4000660454004318916304699392 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2127301163170000000 : Int) * (-164376394799 : Int) * (4000660454004318916304699392 : Int) = (-2731860123856279987131484375 : Int) * 1862952697092815729 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G006082Y * q11EdgeS005G006082E2AtanValue.hi) = N3.frac (-2731860123856279987131484375) (4000660454004318916304699392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10241690762251056425740030443520000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (4000660454004318916304699392 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (10241690762251056425740030443520000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((5391097506680365142071438911323753 : Int) * 4000660454004318916304699392 + (-2731860123856279987131484375 : Int) * 10241690762251056425740030443520000) * (10241690762251056425740030443520000 : Int) = (-1602464410391711624985161088676247 : Int) * 10241690762251056425740030443520000 * 4000660454004318916304699392 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082E2AtanValue.hi)) = N3.frac (-1602464410391711624985161088676247) (10241690762251056425740030443520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5120845381125528212870015221760000 : Nat) := by decide +kernel
  have hInt79 : (-172034900610 : Int) * 5120845381125528212870015221760000 ≤ (-801232205210115120531652975289363 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-801232205210115120531652975289363 : Int) * 1099511627776 < ((-172034900610 : Int)+1) * 5120845381125528212870015221760000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082E2AtanValue.lo))) = N3.frac (-172034900610) 1099511627776 := root129_rdn_cert (-172034900610 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10241690762251056425740030443520000 : Nat) := by decide +kernel
  have hInt83 : ((-172034900606 : Int)-1) * 10241690762251056425740030443520000 < (-1602464410391711624985161088676247 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-1602464410391711624985161088676247 : Int) * 1099511627776 ≤ (-172034900606 : Int) * 10241690762251056425740030443520000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082E2AtanValue.hi))) = N3.frac (-172034900606) 1099511627776 := root129_rup_cert (-172034900606 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G006082E2.g.lo = N3.frac (-86017450305) (549755813888) := by simp only [q11EdgeS005G006082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-172034900610 : Int) * 549755813888 = (-86017450305 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082E2AtanValue.lo))) = q11EdgeS005G006082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G006082E2.g.hi = N3.frac (-86017450303) (549755813888) := by simp only [q11EdgeS005G006082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-172034900606 : Int) * 549755813888 = (-86017450303 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082E2AtanValue.hi))) = q11EdgeS005G006082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G006082E2.l.lo = N3.frac (355460866169) (1099511627776) := by simp only [q11EdgeS005G006082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (355460866169 : Int) * 1099511627776 = (355460866169 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082E2LogValue.lo) = q11EdgeS005G006082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G006082E2.l.hi = N3.frac (177730433085) (549755813888) := by simp only [q11EdgeS005G006082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (177730433085 : Int) * 549755813888 = (177730433085 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082E2LogValue.hi) = q11EdgeS005G006082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G006082E2.a.lo = N3.frac (-328752789599) (549755813888) := by simp only [q11EdgeS005G006082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-328752789599 : Int) * 549755813888 = (-328752789599 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G006082E2AtanValue.lo = q11EdgeS005G006082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G006082E2.a.hi = N3.frac (-164376394799) (274877906944) := by simp only [q11EdgeS005G006082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-164376394799 : Int) * 274877906944 = (-164376394799 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G006082E2AtanValue.hi = q11EdgeS005G006082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G006082E2_exact : edge (q11EdgeS005G006082X - 2) q11EdgeS005G006082Y = q11EdgeS005G006082E2 := by
  rw [q11EdgeS005G006082E2U_exact]
  exact q11EdgeS005G006082E2AtU_exact

end Li2Lean.P0.Q11Data
end
